import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s38209 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1026915279751708679) (lf 7010510428015306260502) (lf 57349)) (node (lf 3422871587) (lf 94565113888808) (lf 3422871587) (lf 3422871587)) (node (lf 182524098150412) (lf 8855355989767643299894) (lf 182524098150412) (lf 182524098150412)) (node (lf 8523800663) (lf 1130488178260787212) (lf 8523800663) (lf 8523800663))) (node (node (lf 81000833945388945089052676) (lf 112155286781963) (lf 855775193363628070) (lf 81000833945388945089052676)) (node (lf 3288703019) (lf 125352782102568) (lf 3288703019) (lf 3288703019)) (node (lf 134155184283796) (lf 119855223881786) (lf 134155184283796) (lf 134155184283796)) (node (lf 3178773) (lf 1103469879971020826) (lf 3178773) (lf 3178773))) (node (node (lf 46732801122323) (lf 1080987064931844192) (lf 46732801122323) (lf 46732801122323)) (node (lf 1080969475564863632) (lf 981879283881033772) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1008928926708973774) (lf 9150539935839179931724) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3227975) (lf 1103492970520854566) (lf 3227975) (lf 3227975))) (node (node (lf 88521223397517) (lf 8486322014807327686684) (lf 88521223397517) (lf 88521223397517)) (node (lf 96114251522628260181950494) (lf 1026937269984591924) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 69826572574827) (lf 1080983765792981082) (lf 69826572574827) (lf 69826572574827)) (node (lf 3375481) (lf 138003608223812) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1597573) (lf 116557292929076) (lf 6051252716781923729434) (lf 1597573)) (node (lf 55528894308389) (lf 100059450884136) (lf 55528894308389) (lf 55528894308389)) (node (lf 1958095) (lf 1008906380545622070) (lf 1958095) (lf 1958095)) (node (lf 25233924184) (lf 1130514566540247052) (lf 25233924184) (lf 25233924184))) (node (node (lf 253963) (lf 7114014731) (lf 104465953390654) (lf 253963)) (node (lf 1062946280693907620) (lf 1026915279751774252) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 53332287348821) (lf 136347495776314) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211553) (lf 1130493677161185312) (lf 3211553) (lf 3211553))) (node (node (lf 10256777031044682629126) (lf 131950456062064) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11437512784544503578662) (lf 1116987274044571692) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 7181475939) (lf 963886876946251860) (lf 7181475939) (lf 7181475939)) (node (lf 3490133) (lf 1103492970789290026) (lf 3490133) (lf 3490133))) (node (node (lf 2080595991) (lf 7822284264148849655836) (lf 2080595991) (lf 2080595991)) (node (lf 106115691389089) (lf 1035947767908483124) (lf 106115691389089) (lf 106115691389089)) (node (lf 131957436235950) (lf 1117018059967381604) (lf 131957436235950) (lf 131957436235950)) (node (lf 3539327) (lf 134706147213400) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1409392645) (lf 9060565044) (lf 855771896036704288) (lf 1409392645)) (node (lf 88859811120682653817520134) (lf 918839882200645672) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1974417) (lf 1035933474257109050) (lf 1974417) (lf 1974417)) (node (lf 3187075) (lf 138001058529300) (lf 3187075) (lf 3187075))) (node (node (lf 1433735) (lf 1008911878976176192) (lf 1433735) (lf 1433735)) (node (lf 11879702695) (lf 981879282807029804) (lf 11879702695) (lf 11879702695)) (node (lf 122610245001371) (lf 8412670166292385923136) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244331) (lf 1103473179177041956) (lf 3244331) (lf 3244331))) (node (node (lf 101165808402580) (lf 7527046286976412385308) (lf 101165808402580) (lf 101165808402580)) (node (lf 16711622839) (lf 116553870164020) (lf 16711622839) (lf 16711622839)) (node (lf 1892455) (lf 1080980467258097748) (lf 1892455) (lf 1892455)) (node (lf 3490145) (lf 1130514568956166192) (lf 3490145) (lf 3490145))) (node (node (lf 8191210140627843104918) (lf 9150539909450900865052) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 55531042086981) (lf 126450951569460) (lf 55531042086981) (lf 55531042086981)) (node (lf 974947) (lf 137998775795720) (lf 974947) (lf 974947)) (node (lf 1116978478555529244) (lf 104459510726664) (lf 1116978478555529244) (lf 1116978478555529244)))) (node (node (node (lf 9740061023700435124228) (lf 963870384875814966) (lf 909817289648930852) (lf 9740061023700435124228)) (node (lf 1400875) (lf 1117009263874179112) (lf 1400875) (lf 1400875)) (node (lf 14430134467) (lf 1080980466318344250) (lf 14430134467) (lf 14430134467)) (node (lf 3211529) (lf 1130494776001740822) (lf 3211529) (lf 3211529))) (node (node (lf 11879587985) (lf 981902375571374166) (lf 11879587985) (lf 11879587985)) (node (lf 62126769446953) (lf 864785694911365164) (lf 62126769446953) (lf 62126769446953)) (node (lf 53332690034775) (lf 8486511185782886891584) (lf 53332690034775) (lf 53332690034775)) (node (lf 3359031) (lf 1103503965503078436) (lf 3359031) (lf 3359031))) (node (node (lf 85232590957989897477251082) (lf 981870486713958428) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 434221) (lf 1035933474257109044) (lf 434221) (lf 434221)) (node (lf 2040037) (lf 1026938371241181270) (lf 2040037) (lf 2040037)) (node (lf 3457387) (lf 138003608961118) (lf 3457387) (lf 3457387))) (node (node (lf 15100813471) (lf 9150611967044938924060) (lf 15100813471) (lf 15100813471)) (node (lf 58829979639883) (lf 1026920777309962294) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056419) (lf 138001460477960) (lf 2056419) (lf 2056419)) (node (lf 105562176487464) (lf 909804095509397516) (lf 105562176487464) (lf 105562176487464))))) (node (node (node (node (lf 548869) (lf 1080958477629521964) (lf 7010555464011580047382) (lf 548869)) (node (lf 11208532131) (lf 105557411659816) (lf 11208532131) (lf 11208532131)) (node (lf 14832738445) (lf 954863185017077814) (lf 14832738445) (lf 14832738445)) (node (lf 7986667575) (lf 1130493675819008012) (lf 7986667575) (lf 7986667575))) (node (node (lf 112711552868493) (lf 119852807700491) (lf 999890383050162214) (lf 112711552868493)) (node (lf 3288703013) (lf 136347495776296) (lf 3288703013) (lf 3288703013)) (node (lf 65426915254343) (lf 1080987063388209210) (lf 65426915254343) (lf 65426915254343)) (node (lf 3162391) (lf 1130496975293464602) (lf 3162391) (lf 3162391))) (node (node (lf 10182981046450943836164) (lf 1117018060974129252) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3691405347) (lf 1008900882987483180) (lf 3691405347) (lf 3691405347)) (node (lf 1008928926440472734) (lf 8486484170782192386124) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3162443) (lf 1103503965637296166) (lf 3162443) (lf 3162443))) (node (node (lf 121506840682637) (lf 918820090991296540) (lf 121506840682637) (lf 121506840682637)) (node (lf 105565935550638) (lf 1117009263874179124) (lf 105565935550638) (lf 105565935550638)) (node (lf 62129856897103) (lf 9150612004428334268512) (lf 62129856897103) (lf 62129856897103)) (node (lf 3473785) (lf 16442392646) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1597575) (lf 117657073008692) (lf 747682205236772890) (lf 1597575)) (node (lf 125905692565637) (lf 100064014286888) (lf 125905692565637) (lf 125905692565637)) (node (lf 1695949) (lf 1026920779055136822) (lf 1695949) (lf 1695949)) (node (lf 2056429) (lf 1103464382010146836) (lf 2056429) (lf 2056429))) (node (node (lf 647199) (lf 131950724382778) (lf 999903577189679166) (lf 647199)) (node (lf 1433647) (lf 1116987273641361452) (lf 1433647) (lf 1433647)) (node (lf 12691900407449987498068) (lf 136347898544186) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 3227941) (lf 1130500274231050272) (lf 3227941) (lf 3227941))) (node (node (lf 12282159251) (lf 85765799608348) (lf 12282159251) (lf 12282159251)) (node (lf 105015777091735) (lf 954863182198259764) (lf 105015777091735) (lf 105015777091735)) (node (lf 6913024035) (lf 1008922873220038740) (lf 6913024035) (lf 6913024035)) (node (lf 3277145) (lf 1130525563669954602) (lf 3277145) (lf 3277145))) (node (node (lf 6375596055) (lf 8412580074508629049372) (lf 6375596055) (lf 6375596055)) (node (lf 106115624272048) (lf 119855223881780) (lf 106115624272048) (lf 106115624272048)) (node (lf 131407076245678) (lf 1117018060370149476) (lf 131407076245678) (lf 131407076245678)) (node (lf 85770967089180) (lf 999881586956746760) (lf 85770967089180) (lf 85770967089180)))) (node (node (node (lf 4630814725) (lf 131948911951883) (lf 828753601907441700) (lf 4630814725)) (node (lf 127005875298467) (lf 1026926274868150312) (lf 127005875298467) (lf 127005875298467)) (node (lf 5839167571) (lf 105561572507706) (lf 5839167571) (lf 5839167571)) (node (lf 3252619) (lf 137998641971220) (lf 3252619) (lf 3252619))) (node (node (lf 1695919) (lf 1116998270033264704) (lf 1695919) (lf 1695919)) (node (lf 12819226795) (lf 94565114003500) (lf 12819226795) (lf 12819226795)) (node (lf 9224371956933029609626) (lf 954868682575216704) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3391789) (lf 1103478676735262756) (lf 3391789) (lf 3391789))) (node (node (lf 12349341846) (lf 8264916049926136627228) (lf 12349341846) (lf 12349341846)) (node (lf 4228341787) (lf 125351036928052) (lf 4228341787) (lf 4228341787)) (node (lf 13208400242012121219110) (lf 981902373625217110) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3424613) (lf 1130525564072607792) (lf 3424613) (lf 3424613))) (node (node (lf 53328528777233) (lf 963856089278496796) (lf 53328528777233) (lf 53328528777233)) (node (lf 11953868503918561476612) (lf 131948912394292) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 811059) (lf 137999446966280) (lf 811059) (lf 811059)) (node (lf 94560953106439) (lf 122052099489800) (lf 94560953106439) (lf 94560953106439)))) (node (node (node (lf 1188972292932182022) (lf 1035927979182309430) (lf 8781415882289246978086) (lf 1188972292932182022)) (node (lf 58827831894059) (lf 1117010363385823272) (lf 58827831894059) (lf 58827831894059)) (node (lf 48933972369477) (lf 1008923970718318650) (lf 48933972369477) (lf 48933972369477)) (node (lf 3326217) (lf 134702523662358) (lf 3326217) (lf 3326217))) (node (node (lf 1543675923) (lf 1035945568885194763) (lf 1543675923) (lf 1543675923)) (node (lf 91882494649641645491159056) (lf 8265096202707324796972) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 69825498701855) (lf 1026926276613275712) (lf 69825498701855) (lf 69825498701855)) (node (lf 3244351) (lf 1103475378334548006) (lf 3244351) (lf 3244351))) (node (node (lf 8043492070650799079562) (lf 85769020932124) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738356244535) (lf 105561572507700) (lf 35738356244535) (lf 35738356244535)) (node (lf 1630363545429098570) (lf 1117010363788755030) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3285391) (lf 138001460527166) (lf 3285391) (lf 3285391))) (node (node (lf 15100813469) (lf 85770363551772) (lf 15100813469) (lf 15100813469)) (node (lf 99740291233317385788735498) (lf 1116992771199549494) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1859763) (lf 16844898312) (lf 1859763) (lf 1859763)) (node (lf 126450682626059) (lf 6051252713483388846100) (lf 126450682626059) (lf 126450682626059))))) (node (node (node (node (lf 286739) (lf 9060171828) (lf 855766397270605846) (lf 286739)) (node (lf 12013854883) (lf 119852807651368) (lf 12013854883) (lf 12013854883)) (node (lf 5302214727) (lf 963870384271835190) (lf 5302214727) (lf 5302214727)) (node (lf 16577781975) (lf 1103478675124649996) (lf 16577781975) (lf 16577781975))) (node (node (lf 112711552966797) (lf 125351036928011) (lf 101166478983210) (lf 112711552966797)) (node (lf 97318390292621) (lf 819749693805723692) (lf 97318390292621) (lf 97318390292621)) (node (lf 103367511432038939215151174) (lf 1080989262411497530) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3293463) (lf 1130507970409906202) (lf 3293463) (lf 3293463))) (node (node (lf 117108525670547) (lf 1117019160485757030) (lf 117108525670547) (lf 117108525670547)) (node (lf 100067571941522) (lf 1035922479409578028) (lf 100067571941522) (lf 100067571941522)) (node (lf 193520556818520) (lf 1117004865827848268) (lf 193520556818520) (lf 193520556818520)) (node (lf 3293515) (lf 1103478677137915946) (lf 3293515) (lf 3293515))) (node (node (lf 990879889489084556) (lf 1008892084880883740) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 105015575691422) (lf 1026938369496236084) (lf 105015575691422) (lf 105015575691422)) (node (lf 61030076833871) (lf 1080987063388291168) (lf 61030076833871) (lf 61030076833871)) (node (lf 3219847) (lf 138004682096710) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597587) (lf 123154362794036) (lf 855768596159643674) (lf 1597587)) (node (lf 125355399856260) (lf 119852807700520) (lf 125355399856260) (lf 125355399856260)) (node (lf 1843405) (lf 100064014712886) (lf 1843405) (lf 1843405)) (node (lf 1941725) (lf 1103472078591655956) (lf 1941725) (lf 1941725))) (node (node (lf 1187975) (lf 9060728890) (lf 122052099637318) (lf 1187975)) (node (lf 7449485359) (lf 8412535047308448284716) (lf 7449485359) (lf 7449485359)) (node (lf 1794139) (lf 8265060184905422045248) (lf 1794139) (lf 1794139)) (node (lf 3309863) (lf 134700912377888) (lf 3309863) (lf 3309863))) (node (node (lf 14429905047) (lf 1026906483658653724) (lf 14429905047) (lf 14429905047)) (node (lf 7010591510958326464662) (lf 1026920777309929524) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1876069) (lf 1026937271729553492) (lf 1876069) (lf 1876069)) (node (lf 3440987) (lf 138001058758704) (lf 3440987) (lf 3440987))) (node (node (lf 12819112095) (lf 9150449837458353291292) (lf 12819112095) (lf 12819112095)) (node (lf 1597507) (lf 1080987063388209204) (lf 1597507) (lf 1597507)) (node (lf 202317723713584) (lf 1117024657037197418) (lf 202317723713584) (lf 202317723713584)) (node (lf 85765799510023) (lf 101166075904008) (lf 85765799510023) (lf 85765799510023)))) (node (node (node (lf 90169886736517) (lf 136348770959412) (lf 6494019616045590200356) (lf 90169886736517)) (node (lf 1035927981531652230) (lf 112157300195368) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6107619411) (lf 112157300195386) (lf 6107619411) (lf 6107619411)) (node (lf 3318163) (lf 1130525562193559572) (lf 3318163) (lf 3318163))) (node (node (lf 2214731789) (lf 963886877550231636) (lf 2214731789) (lf 2214731789)) (node (lf 16040583343) (lf 7527136367765052981292) (lf 16040583343) (lf 16040583343)) (node (lf 14832853197) (lf 8855401031261475225664) (lf 14832853197) (lf 14832853197)) (node (lf 3244337) (lf 1103486373316771876) (lf 3244337) (lf 3244337))) (node (node (lf 50029859676187) (lf 8855211860285916020764) (lf 50029859676187) (lf 50029859676187)) (node (lf 34638576050203) (lf 136347495383092) (lf 34638576050203) (lf 34638576050203)) (node (lf 1108016365720846502) (lf 8486511197877514797142) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3359079) (lf 138001461477438) (lf 3359079) (lf 3359079))) (node (node (lf 10625756967207516225564) (lf 981870487788011548) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12027736546106338197510) (lf 131949851967540) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2056437) (lf 137999849668616) (lf 2056437) (lf 2056437)) (node (lf 9060122664) (lf 6051198665889813790732) (lf 9060122664) (lf 9060122664)))) (node (node (node (lf 352267) (lf 1080963975456096310) (lf 792724799788285990) (lf 352267)) (node (lf 90068884532267570048622602) (lf 1080983764853276712) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1531272257522516036) (lf 1117010363385823290) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3260685) (lf 137998776172566) (lf 3260685) (lf 3260685))) (node (node (lf 10403094675) (lf 117656804900950) (lf 10403094675) (lf 10403094675)) (node (lf 106114751766673) (lf 9150539918246993887276) (lf 106114751766673) (lf 106114751766673)) (node (lf 105785658228184424395685918) (lf 1080969471202246720) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3440961) (lf 134702523793446) (lf 3440961) (lf 3440961))) (node (node (lf 1286173) (lf 819740897981153308) (lf 1286173) (lf 1286173)) (node (lf 35738356211759) (lf 1035940071326974004) (lf 35738356211759) (lf 35738356211759)) (node (lf 16175177957) (lf 8855446081551400173658) (lf 16175177957) (lf 16175177957)) (node (lf 3408241) (lf 134702925807678) (lf 3408241) (lf 3408241))) (node (node (lf 12953329809) (lf 94561892663336) (lf 12953329809) (lf 12953329809)) (node (lf 927853687049044106) (lf 8043645207327418089526) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007269) (lf 16845045768) (lf 2007269) (lf 2007269)) (node (lf 9060728872) (lf 999880487445659668) (lf 9060728872) (lf 9060728872))))) (node (node (node (node (lf 1106053) (lf 105562176487476) (lf 999881586957123606) (lf 1106053)) (node (lf 55528088969251) (lf 7113965608) (lf 55528088969251) (lf 55528088969251)) (node (lf 7449731143) (lf 981884782781349942) (lf 7449731143) (lf 7449731143)) (node (lf 2039929) (lf 1130507969470382092) (lf 2039929) (lf 2039929))) (node (node (lf 7527046286980775231620) (lf 126450682773515) (lf 8191210149419573297200) (lf 7527046286980775231620)) (node (lf 130304007577765) (lf 954857684640104492) (lf 130304007577765) (lf 130304007577765)) (node (lf 1108007568553951382) (lf 1080990361923141690) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3244315) (lf 137999044771866) (lf 3244315) (lf 3244315))) (node (node (lf 117108525670533) (lf 131950724382826) (lf 117108525670533) (lf 117108525670533)) (node (lf 1499191) (lf 1080958476085968940) (lf 1499191) (lf 1499191)) (node (lf 15101321377) (lf 8265105231896812109908) (lf 15101321377) (lf 15101321377)) (node (lf 3375445) (lf 134701583466538) (lf 3375445) (lf 3375445))) (node (node (lf 2214846491) (lf 1080949679992553500) (lf 2214846491) (lf 2214846491)) (node (lf 35738356162593) (lf 1117010363385823284) (lf 35738356162593) (lf 35738356162593)) (node (lf 110620845065368920025317422) (lf 1117015861346893920) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3408255) (lf 1103512764146368586) (lf 3408255) (lf 3408255)))) (node (node (node (lf 872488965) (lf 125351036878859) (lf 738678304382681120) (lf 872488965)) (node (lf 30239724216359) (lf 7114014760) (lf 30239724216359) (lf 30239724216359)) (node (lf 15101173905) (lf 963875879145439290) (lf 15101173905) (lf 15101173905)) (node (lf 1720444884563640382) (lf 1130496974890811412) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1302667) (lf 954868683447631936) (lf 1302667) (lf 1302667)) (node (lf 4228243495) (lf 819749698637578284) (lf 4228243495) (lf 4228243495)) (node (lf 1558297154224275482) (lf 8855355995265201438784) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3457321) (lf 1130514567882424352) (lf 3457321) (lf 3457321))) (node (node (lf 10805764245) (lf 774704901304713244) (lf 10805764245) (lf 10805764245)) (node (lf 9076653869361651826838) (lf 1116992771199516724) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1603336999258325028) (lf 1080980466318524500) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3318163) (lf 138000521003056) (lf 3318163) (lf 3318163))) (node (node (lf 14966579355) (lf 8265096193911231774748) (lf 14966579355) (lf 14966579355)) (node (lf 14161633475) (lf 125351439925300) (lf 14161633475) (lf 14161633475)) (node (lf 16175194289) (lf 137998104625160) (lf 16175194289) (lf 16175194289)) (node (lf 864776894657298439) (lf 93464394285064) (lf 864776894657298439) (lf 864776894657298439)))) (node (node (node (lf 319495) (lf 100064886734902) (lf 7010555471708161441828) (lf 319495)) (node (lf 26940786663433) (lf 1008922871206674472) (lf 26940786663433) (lf 26940786663433)) (node (lf 14698586323) (lf 1008922871206674490) (lf 14698586323) (lf 14698586323)) (node (lf 3514795) (lf 1130491477466808342) (lf 3514795) (lf 3514795))) (node (node (lf 3288604689) (lf 1080980467862077524) (lf 3288604689) (lf 3288604689)) (node (lf 35737416605737) (lf 8265006130714777223212) (lf 35737416605737) (lf 35737416605737)) (node (lf 14832804045) (lf 981890278997311552) (lf 14832804045) (lf 14832804045)) (node (lf 3391797) (lf 137999715713060) (lf 3391797) (lf 3391797))) (node (node (lf 50031738740763) (lf 864776894657495068) (lf 50031738740763) (lf 50031738740763)) (node (lf 483357) (lf 963875879145439284) (lf 483357) (lf 483357)) (node (lf 16712081639) (lf 1008923972731666518) (lf 16712081639) (lf 16712081639)) (node (lf 3539303) (lf 134703731900490) (lf 3539303) (lf 3539303))) (node (node (lf 10805829789) (lf 1008892085552283676) (lf 10805829789) (lf 10805829789)) (node (lf 1663051) (lf 954863182198292534) (lf 1663051) (lf 1663051)) (node (lf 2056439) (lf 138000520839176) (lf 2056439) (lf 2056439)) (node (lf 3892641799) (lf 828753600296828940) (lf 3892641799) (lf 3892641799)))) (node (node (node (lf 1400971) (lf 105557411708935) (lf 909828290939273254) (lf 1400971)) (node (lf 94569476931722) (lf 1080987063388209192) (lf 94569476931722) (lf 94569476931722)) (node (lf 134155184283858) (lf 1035947767908483130) (lf 134155184283858) (lf 134155184283858)) (node (lf 3244303) (lf 134700241453078) (lf 3244303) (lf 3244303))) (node (node (lf 14161240211) (lf 119856096428122) (lf 14161240211) (lf 14161240211)) (node (lf 864788446912544912) (lf 8412679162496524402732) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123710025195679) (lf 1116998269160849472) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227973) (lf 134701315031078) (lf 3227973) (lf 3227973))) (node (node (lf 15944730714125) (lf 7896026204447548293148) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823216705591) (lf 112158642372660) (lf 69823216705591) (lf 69823216705591)) (node (lf 15906676909) (lf 8855473103149164445786) (lf 15906676909) (lf 15906676909)) (node (lf 3506545) (lf 16442245188) (lf 3506545) (lf 3506545))) (node (node (lf 1335331) (lf 981879282806915112) (lf 1335331) (lf 1335331)) (node (lf 1679437) (lf 864791191127326774) (lf 1679437) (lf 1679437)) (node (lf 8121147495) (lf 138004682096648) (lf 8121147495) (lf 8121147495)) (node (lf 819749699241558060) (lf 6125057705276382412822) (lf 819749699241558060) (lf 819749699241558060)))))) (node (node (node (node (node (lf 90117) (lf 1026915282100977708) (lf 747680006213517334) (lf 90117)) (node (lf 6644097059) (lf 1116987273641295912) (lf 6644097059) (lf 6644097059)) (node (lf 14832738507) (lf 918834387998048310) (lf 14832738507) (lf 14832738507)) (node (lf 8523800631) (lf 1103469879031496716) (lf 8523800631) (lf 8523800631))) (node (node (lf 81000834017446539126980612) (lf 116557292929082) (lf 855775194571587622) (lf 81000834017446539126980612)) (node (lf 26941055131661) (lf 126450951569448) (lf 26941055131661) (lf 26941055131661)) (node (lf 1761367) (lf 1026943867054456890) (lf 1761367) (lf 1761367)) (node (lf 3195157) (lf 1130491477735243802) (lf 3195157) (lf 3195157))) (node (node (lf 46732801187861) (lf 1117015861950873696) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466419) (lf 9150566939844758159404) (lf 1466419) (lf 1466419)) (node (lf 8265145767599913156766) (lf 8265105227498765598796) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3260743) (lf 1130514568285077542) (lf 3260743) (lf 3260743))) (node (node (lf 86322065875085) (lf 819740901202378780) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691372719) (lf 1035944469373550644) (lf 106115691372719) (lf 106115691372719)) (node (lf 62129856929871) (lf 1117012562812010586) (lf 62129856929871) (lf 62129856929871)) (node (lf 3408249) (lf 134706147213380) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1138823) (lf 116553870114827) (lf 7010483408616565243930) (lf 1138823)) (node (lf 55528894341157) (lf 864791188308672552) (lf 55528894341157) (lf 55528894341157)) (node (lf 14966972619) (lf 1026920777712959542) (lf 14966972619) (lf 14966972619)) (node (lf 16712130745) (lf 134699570364428) (lf 16712130745) (lf 16712130745))) (node (node (lf 385035) (lf 9329000506) (lf 122058139484230) (lf 385035)) (node (lf 1062946280693907596) (lf 1035922479140732972) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 66526426882133) (lf 8456585274) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244321) (lf 1130494776672829472) (lf 3244321) (lf 3244321))) (node (node (lf 10256777044238822162438) (lf 136348502573176) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 11437512784544503578646) (lf 100059450884148) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6778806339) (lf 8855419056655101018196) (lf 6778806339) (lf 6778806339)) (node (lf 3359063) (lf 1130514568553513002) (lf 3359063) (lf 3359063))) (node (node (lf 4228112411) (lf 7896071240443822080028) (lf 4228112411) (lf 4228112411)) (node (lf 106115691323553) (lf 119853881704500) (lf 106115691323553) (lf 106115691323553)) (node (lf 1080995317645164718) (lf 125352782151780) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 117656804573195) (lf 138004682096728) (lf 117656804573195) (lf 117656804573195)))) (node (node (node (lf 2483134469) (lf 7113965579) (lf 8191210140623480274976) (lf 2483134469)) (node (lf 88859811120685952419553286) (lf 954868679756480552) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 16175079569) (lf 105560230330426) (lf 16175079569) (lf 16175079569)) (node (lf 3195139) (lf 1130507970007253012) (lf 3195139) (lf 3195139))) (node (node (lf 1695879) (lf 1026926277217255488) (lf 1695879) (lf 1695879)) (node (lf 12819243183) (lf 1008900880973905964) (lf 12819243183) (lf 12819243183)) (node (lf 120410684874907) (lf 8486457142587358347328) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260715) (lf 1130494776941264932) (lf 3260715) (lf 3260715))) (node (node (lf 10738647188) (lf 7822194192156302082076) (lf 10738647188) (lf 10738647188)) (node (lf 16711688377) (lf 117653516009524) (lf 16711688377) (lf 16711688377)) (node (lf 61029808365639) (lf 1117009264277127252) (lf 61029808365639) (lf 61029808365639)) (node (lf 3514795) (lf 134701986283568) (lf 3514795) (lf 3514795))) (node (node (lf 1318945) (lf 8043744272225569259548) (lf 1318945) (lf 1318945)) (node (lf 46734412128261) (lf 1080990361923141684) (lf 46734412128261) (lf 46734412128261)) (node (lf 974931) (lf 134700509380616) (lf 974931) (lf 974931)) (node (lf 85770362912775) (lf 999903577189629960) (lf 85770362912775) (lf 85770362912775)))) (node (node (node (lf 1188959098322862084) (lf 1008906381418037302) (lf 90165859614756) (lf 1188959098322862084)) (node (lf 58827026571307) (lf 116556688949288) (lf 58827026571307) (lf 58827026571307)) (node (lf 14698569923) (lf 1117009263874179130) (lf 14698569923) (lf 14698569923)) (node (lf 3227913) (lf 1130496975025029142) (lf 3227913) (lf 3227913))) (node (node (lf 1319057) (lf 1008923973335646294) (lf 1319057) (lf 1319057)) (node (lf 91880723694654925561987088) (lf 8855355984270085161004) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 69825498701915) (lf 1008911878103760960) (lf 69825498701915) (lf 69825498701915)) (node (lf 3408183) (lf 1130525563267301412) (lf 3408183) (lf 3408183))) (node (node (lf 85232590957989897410068490) (lf 1008892084880834588) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 434205) (lf 105560230330420) (lf 434205) (lf 434205)) (node (lf 2040049) (lf 1035945570495938646) (lf 2040049) (lf 2040049)) (node (lf 3506539) (lf 134706147819630) (lf 3506539) (lf 3506539))) (node (node (lf 123708011454623) (lf 1026906485403975708) (lf 123708011454623) (lf 123708011454623)) (node (lf 99739700883462732043010058) (lf 1035927976698921014) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056403) (lf 16442228744) (lf 2056403) (lf 2056403)) (node (lf 117656804573224) (lf 999876089399148556) (lf 117656804573224) (lf 117656804573224))))) (node (node (node (node (lf 286727) (lf 1116987274648551468) (lf 792716003695263766) (lf 286727)) (node (lf 11476967587) (lf 112155286732840) (lf 11476967587) (lf 11476967587)) (node (lf 15906480269) (lf 8265105215404137693238) (lf 15906480269) (lf 15906480269)) (node (lf 16712130791) (lf 1130494775330652172) (lf 16712130791) (lf 16712130791))) (node (node (lf 95118293049477) (lf 119856096297018) (lf 999890383050309670) (lf 95118293049477)) (node (lf 26941055082509) (lf 8456585256) (lf 26941055082509) (lf 26941055082509)) (node (lf 48934106488855) (lf 1117015860944044090) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211543) (lf 1130500273828397082) (lf 3211543) (lf 3211543))) (node (node (lf 10182981059645553156100) (lf 125353386295396) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 3691405331) (lf 8855464070661142249516) (lf 3691405331) (lf 3691405331)) (node (lf 1004422578034032798) (lf 981896876067078220) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3195211) (lf 1130525563401519142) (lf 3195211) (lf 3195211))) (node (node (lf 121506572181645) (lf 954848888547131420) (lf 121506572181645) (lf 121506572181645)) (node (lf 105565935550622) (lf 116556688949300) (lf 105565935550622) (lf 105565935550622)) (node (lf 69826572574799) (lf 1026943868799320160) (lf 69826572574799) (lf 69826572574799)) (node (lf 3506553) (lf 134705073340486) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1204363) (lf 119855827861556) (lf 7010555466210603302938) (lf 1204363)) (node (lf 94569074278532) (lf 105557411708968) (lf 94569074278532) (lf 94569074278532)) (node (lf 16174932173) (lf 1035927976967716918) (lf 16174932173) (lf 16174932173)) (node (lf 2056413) (lf 1130485979774369812) (lf 2056413) (lf 2056413))) (node (node (lf 647215) (lf 136348502523962) (lf 104459510792254) (lf 647215)) (node (lf 3288719403) (lf 94566456131628) (lf 3288719403) (lf 3288719403)) (node (lf 1549291054346977364) (lf 7822338327135587500096) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 3162407) (lf 134702523744288) (lf 3162407) (lf 3162407))) (node (node (lf 14429642899) (lf 864776894657396764) (lf 14429642899) (lf 14429642899)) (node (lf 101717107859607) (lf 963870381587218484) (lf 101717107859607) (lf 101717107859607)) (node (lf 15504023779) (lf 1026937270387376212) (lf 15504023779) (lf 15504023779)) (node (lf 3342681) (lf 1103512761998884906) (lf 3342681) (lf 3342681))) (node (node (lf 6375858207) (lf 8486367050803601473564) (lf 6375858207) (lf 6375858207)) (node (lf 106115624272032) (lf 1026943867054456884) (lf 106115624272032) (lf 106115624272032)) (node (lf 1974385) (lf 1117019159479009382) (lf 1974385) (lf 1974385)) (node (lf 85765396856843) (lf 855768595756695560) (lf 85765396856843) (lf 85765396856843)))) (node (node (node (lf 10000375941) (lf 131950724382772) (lf 747687702794911780) (lf 10000375941)) (node (lf 819750800901554310) (lf 105560230330408) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6107603027) (lf 954875276826345530) (lf 6107603027) (lf 6107603027)) (node (lf 3260675) (lf 1130514567077117972) (lf 3260675) (lf 3260675))) (node (node (lf 7600842271574581133446) (lf 105562176995392) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040452267) (lf 1080958476085575724) (lf 16040452267) (lf 16040452267)) (node (lf 9224362949183415074970) (lf 8265105220901695832128) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3522861) (lf 1130500274499485732) (lf 3522861) (lf 3522861))) (node (node (lf 12349341844) (lf 8412490002516081475612) (lf 12349341844) (lf 12349341844)) (node (lf 3959840811) (lf 126450682773556) (lf 3959840811) (lf 3959840811)) (node (lf 13208400238163494748198) (lf 9150566962934502342742) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3457381) (lf 1103512762401538096) (lf 3457381) (lf 3457381))) (node (node (lf 53330676293661) (lf 9150548916650155622428) (lf 53330676293661) (lf 53330676293661)) (node (lf 11953940561512599404548) (lf 136347495776308) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 679987) (lf 134701180551176) (lf 679987) (lf 679987)) (node (lf 94567060045864) (lf 111056580591624) (lf 94567060045864) (lf 94567060045864)))) (node (node (node (lf 1138699) (lf 100064618692662) (lf 828759099599880230) (lf 1138699)) (node (lf 58827831861283) (lf 117656200593448) (lf 58827831861283) (lf 58827831861283)) (node (lf 48933972369429) (lf 1035945568885194810) (lf 48933972369429) (lf 48933972369429)) (node (lf 3178765) (lf 138001058545686) (lf 3178765) (lf 3178765))) (node (node (lf 1812111379) (lf 117657073172566) (lf 1812111379) (lf 1812111379)) (node (lf 106114751783085) (lf 8412670155297269645356) (lf 106114751783085) (lf 106114751783085)) (node (lf 69825364451415) (lf 1035933474525855808) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277119) (lf 1130496976098770982) (lf 3277119) (lf 3277119))) (node (node (lf 981871590655615114) (lf 1080949679992504348) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 35738356244527) (lf 954875276826345524) (lf 35738356244527) (lf 35738356244527)) (node (lf 1630363545429098538) (lf 8412724223781565628506) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3309935) (lf 134702925660222) (lf 3309935) (lf 3309935))) (node (node (lf 106113677893777) (lf 1080949680932519964) (lf 106113677893777) (lf 106113677893777)) (node (lf 120410282221763) (lf 100064014319670) (lf 120410282221763) (lf 120410282221763)) (node (lf 1728691) (lf 134703730999304) (lf 1728691) (lf 1728691)) (node (lf 131950724382760) (lf 6494001592850987663380) (lf 131950724382760) (lf 131950724382760))))) (node (node (node (node (lf 548883) (lf 3892740107) (lf 855766398478565398) (lf 548883)) (node (lf 15235080355) (lf 123151745187880) (lf 15235080355) (lf 15235080355)) (node (lf 6375989323) (lf 8265123229802647207990) (lf 6375989323) (lf 6375989323)) (node (lf 16577781943) (lf 1130500272888872972) (lf 16577781943) (lf 16577781943))) (node (node (lf 6346382602072256233604) (lf 125353654517818) (lf 909820589123387434) (lf 6346382602072256233604)) (node (lf 95119232770189) (lf 94561892728876) (lf 95119232770189) (lf 95119232770189)) (node (lf 103367511432038939215151126) (lf 1117018059967332410) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326231) (lf 137999044608026) (lf 3326231) (lf 3326231))) (node (node (lf 10537312389) (lf 1117019160754192486) (lf 10537312389) (lf 10537312389)) (node (lf 3557187605) (lf 8855473077860397006892) (lf 3557187605) (lf 3557187605)) (node (lf 1585320401457315872) (lf 112158642618444) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3375437) (lf 1130500274902138922) (lf 3375437) (lf 3375437))) (node (node (lf 990878240020267148) (lf 1026906483658801180) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1581121) (lf 1035945568885194804) (lf 1581121) (lf 1581121)) (node (lf 69826438324303) (lf 123153758896224) (lf 69826438324303) (lf 69826438324303)) (node (lf 3416479) (lf 134703731114058) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597603) (lf 123154631229492) (lf 855768597501820954) (lf 1597603)) (node (lf 125355869642884) (lf 123151745237032) (lf 125355869642884) (lf 125355869642884)) (node (lf 1974477) (lf 1116992771602710582) (lf 1974477) (lf 1974477)) (node (lf 137455329968348) (lf 1130493676355878932) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 1302673) (lf 8456192011) (lf 1302673) (lf 1302673)) (node (lf 3154468903) (lf 8486322023603420708908) (lf 3154468903) (lf 3154468903)) (node (lf 52232909905995) (lf 8412634137495366893632) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326247) (lf 137999447261216) (lf 3326247) (lf 3326247))) (node (node (lf 118209782145171) (lf 85769020833820) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651925158) (lf 1035927976698888244) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 195719848542276) (lf 1035944469642133588) (lf 195719848542276) (lf 195719848542276)) (node (lf 3473755) (lf 1103486374122078256) (lf 3473755) (lf 3473755))) (node (node (lf 14966595743) (lf 864776898818342940) (lf 14966595743) (lf 14966595743)) (node (lf 4765294659) (lf 1117015860944044084) (lf 4765294659) (lf 4765294659)) (node (lf 202317723713584) (lf 136347898544234) (lf 202317723713584) (lf 202317723713584)) (node (lf 85770967138332) (lf 90165859352584) (lf 85770967138332) (lf 85770967138332)))) (node (node (node (lf 1105927) (lf 8456142855) (lf 828755800930730020) (lf 1105927)) (node (lf 8486322024707295297670) (lf 1080976068271767592) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6107586627) (lf 1117004865827602490) (lf 6107586627) (lf 6107586627)) (node (lf 3416479) (lf 1130534358286712852) (lf 3416479) (lf 3416479))) (node (node (lf 3288473613) (lf 1008922873824018516) (lf 3288473613) (lf 3288473613)) (node (lf 8781505959783715651750) (lf 7822284272944942678060) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14832853149) (lf 9150548936441364922432) (lf 14832853149) (lf 14832853149)) (node (lf 3260721) (lf 1130507971080994852) (lf 3260721) (lf 3260721))) (node (node (lf 32437539397651) (lf 774704906270769180) (lf 32437539397651) (lf 32437539397651)) (node (lf 532539) (lf 8456192052) (lf 532539) (lf 532539)) (node (lf 16175128805) (lf 1008923971389489238) (lf 16175128805) (lf 16175128805)) (node (lf 3408231) (lf 16443179076) (lf 3408231) (lf 3408231))) (node (node (lf 87046201075363972919820304) (lf 981870489130188828) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12027736550504384708614) (lf 136347898544180) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 2007267) (lf 134701583253512) (lf 2007267) (lf 2007267)) (node (lf 3489988619) (lf 6051225687487578062860) (lf 3489988619) (lf 3489988619)))) (node (node (node (lf 614411) (lf 1116992772206690358) (lf 855785095410728998) (lf 614411)) (node (lf 90068884532267569981440010) (lf 119855223881768) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1531272257522515988) (lf 117656200593466) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3293453) (lf 134700241305622) (lf 3293453) (lf 3293453))) (node (node (lf 14161191059) (lf 117657073336406) (lf 14161191059) (lf 14161191059)) (node (lf 132504104607917) (lf 954857687458938924) (lf 132504104607917) (lf 132504104607917)) (node (lf 105785658223678075989245982) (lf 1116998268758081600) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3547567) (lf 138001058676774) (lf 3547567) (lf 3547567))) (node (node (lf 18143888236565) (lf 7084369465202851627036) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823350956087) (lf 112157300195380) (lf 69823350956087) (lf 69823350956087)) (node (lf 16175177933) (lf 9150593986731289870426) (lf 16175177933) (lf 16175177933)) (node (lf 3441009) (lf 138001460691006) (lf 3441009) (lf 3441009))) (node (node (lf 15101075617) (lf 918828887084204072) (lf 15101075617) (lf 15101075617)) (node (lf 981897982156300426) (lf 8265006136212335362102) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2007253) (lf 134705073340424) (lf 2007253) (lf 2007253)) (node (lf 94567060111404) (lf 6125012669280108625942) (lf 94567060111404) (lf 94567060111404))))) (node (node (node (node (lf 1138821) (lf 105557411659787) (lf 999881586957139990) (lf 1138821)) (node (lf 29140078370853) (lf 131948911951912) (lf 29140078370853) (lf 29140078370853)) (node (lf 7449862223) (lf 8412724203990356328502) (lf 7449862223) (lf 7449862223)) (node (lf 206716307161176) (lf 134699570216972) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 253969) (lf 126453166161978) (lf 96762929397808) (lf 253969)) (node (lf 130304007577741) (lf 963864884029063212) (lf 130304007577741) (lf 130304007577741)) (node (lf 135254360342678) (lf 1117019159478976570) (lf 135254360342678) (lf 135254360342678)) (node (lf 3277083) (lf 1130525562596212762) (lf 3277083) (lf 3277083))) (node (node (lf 954848892909928580) (lf 136348770959466) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638307680295) (lf 1116987273641803820) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709958095008) (lf 8412679184486756958292) (lf 123709958095008) (lf 123709958095008)) (node (lf 3391829) (lf 138000118349866) (lf 3391829) (lf 3391829))) (node (node (lf 2214846487) (lf 1116978477548388380) (lf 2214846487) (lf 2214846487)) (node (lf 4362477601) (lf 117656200593460) (lf 4362477601) (lf 4362477601)) (node (lf 110621361578709332567638062) (lf 1035953265735155812) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3441023) (lf 1130534361910591562) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1409359877) (lf 126452897726516) (lf 828753601639006240) (lf 1409359877)) (node (lf 56628540153895) (lf 131948912001064) (lf 56628540153895) (lf 56628540153895)) (node (lf 16174915729) (lf 981890277923356730) (lf 16174915729) (lf 16174915729)) (node (lf 1720444884563509310) (lf 1103478675661520916) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1433739) (lf 963875882433953856) (lf 1433739) (lf 1433739)) (node (lf 7449468967) (lf 864785690750566444) (lf 7449468967) (lf 7449468967)) (node (lf 1558297154224209946) (lf 918839885556187200) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3522857) (lf 134700912541728) (lf 3522857) (lf 3522857))) (node (node (lf 12416376981) (lf 6715389547731715719196) (lf 12416376981) (lf 12416376981)) (node (lf 9076653868811560468630) (lf 100064014286900) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 195719848296484) (lf 1117009263874359380) (lf 195719848296484) (lf 195719848296484)) (node (lf 3375457) (lf 134701986136112) (lf 3375457) (lf 3375457))) (node (node (lf 12819095703) (lf 8412670146501176623132) (lf 12819095703) (lf 12819095703)) (node (lf 124258908455107) (lf 1080989262411497524) (lf 124258908455107) (lf 124258908455107)) (node (lf 16175194289) (lf 134700106678280) (lf 16175194289) (lf 16175194289)) (node (lf 954848891969896476) (lf 101166881308680) (lf 954848891969896476) (lf 954848891969896476)))) (node (node (node (lf 581639) (lf 864791193073483830) (lf 792723700276658212) (lf 581639)) (node (lf 26940786647049) (lf 1026937269984591912) (lf 26940786647049) (lf 26940786647049)) (node (lf 14295916739) (lf 1026937269984591930) (lf 14295916739) (lf 14295916739)) (node (lf 3547567) (lf 1103472078725873686) (lf 3547567) (lf 3547567))) (node (node (lf 10805715085) (lf 1080980466318344203) (lf 10805715085) (lf 10805715085)) (node (lf 62125695672361) (lf 8412580083304722071596) (lf 62125695672361) (lf 62125695672361)) (node (lf 14832803997) (lf 8855419045659984740416) (lf 14832803997) (lf 14832803997)) (node (lf 3473717) (lf 1103492970386636836) (lf 3473717) (lf 3473717))) (node (node (lf 50031738707987) (lf 918820090991247388) (lf 50031738707987) (lf 50031738707987)) (node (lf 532533) (lf 981890277923356724) (lf 532533) (lf 532533)) (node (lf 1974503) (lf 1026938369899003990) (lf 1974503) (lf 1974503)) (node (lf 3359083) (lf 138002266783818) (lf 3359083) (lf 3359083))) (node (node (lf 106113677910173) (lf 9150593952646429409308) (lf 106113677910173) (lf 106113677910173)) (node (lf 50032947060803) (lf 963870381587251254) (lf 50032947060803) (lf 50032947060803)) (node (lf 2023651) (lf 16443179016) (lf 2023651) (lf 2023651)) (node (lf 9060171816) (lf 101164465717260) (lf 9060171816) (lf 9060171816)))) (node (node (node (lf 1663115) (lf 105562176487482) (lf 101166210547750) (lf 1663115)) (node (lf 95668988559498) (lf 1117015860944044072) (lf 95668988559498) (lf 95668988559498)) (node (lf 1098999269653364884) (lf 119853881704506) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3260687) (lf 1103503964563554326) (lf 3260687) (lf 3260687))) (node (node (lf 7748434236364146507923) (lf 1117012563415990362) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1080961229026328720) (lf 8486466138791496826924) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 123710025162959) (lf 7896161338824648720460) (lf 123710025162959) (lf 123710025162959)) (node (lf 3342661) (lf 137999849914406) (lf 3342661) (lf 3342661))) (node (node (lf 18143888187405) (lf 8043600157037493141532) (lf 18143888187405) (lf 18143888187405)) (node (lf 96111964126363120197550110) (lf 963886874261880884) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15906480301) (lf 1035947769519194202) (lf 15906480301) (lf 15906480301)) (node (lf 3359091) (lf 134703730999364) (lf 3359091) (lf 3359091))) (node (node (lf 2617548835) (lf 1008900880973791272) (lf 2617548835) (lf 2617548835)) (node (lf 42336231399437) (lf 9150449851752004452406) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147479) (lf 1130484879725854732) (lf 8121147479) (lf 8121147479)) (node (lf 94561892663307) (lf 8191093041535610290198) (lf 94561892663307) (lf 94561892663307)))))) (node (node (node (node (node (lf 155653) (lf 1026915279751708683) (lf 747680007421476886) (lf 155653)) (node (lf 3422904355) (lf 94566456066088) (lf 3422904355) (lf 3422904355)) (node (lf 15906480331) (lf 8412670160794827784246) (lf 15906480331) (lf 15906480331)) (node (lf 7986798679) (lf 1130491476795719692) (lf 7986798679) (lf 7986798679))) (node (node (lf 95118293082253) (lf 116557561364538) (lf 8781505954281794551846) (lf 95118293082253)) (node (lf 3020251173) (lf 126452293746728) (lf 3020251173) (lf 3020251173)) (node (lf 52232775721031) (lf 1035951066443415610) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227925) (lf 1130493676758532122) (lf 3227925) (lf 3227925))) (node (node (lf 46732801122309) (lf 123154363039840) (lf 46732801122309) (lf 46732801122309)) (node (lf 3691421747) (lf 8412724198492798189612) (lf 3691421747) (lf 3691421747)) (node (lf 1008928926708973726) (lf 8412679180088710447180) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3293511) (lf 134701315194918) (lf 3293511) (lf 3293511))) (node (node (lf 121506572230797) (lf 819740902544556060) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115691372703) (lf 116555346772020) (lf 106115691372703) (lf 106115691372703)) (node (lf 62129856929839) (lf 1026943867457142880) (lf 62129856929839) (lf 62129856929839)) (node (lf 3424633) (lf 138004682096708) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1204359) (lf 116557561364532) (lf 738675005847797786) (lf 1204359)) (node (lf 88255274414894044026257412) (lf 981884780365135912) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 16040714443) (lf 8855464076158700388406) (lf 16040714443) (lf 16040714443)) (node (lf 136905708437688) (lf 1130525561656688652) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 253959) (lf 131948912001031) (lf 122058139484248) (lf 253959)) (node (lf 1062944631225090188) (lf 94565113954348) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 66526963769431) (lf 1117024657037197370) (lf 66526963769431) (lf 66526963769431)) (node (lf 3277089) (lf 1130496975696117792) (lf 3277089) (lf 3277089))) (node (node (lf 10256777044239291965446) (lf 774704900767809564) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 11437512780695877238806) (lf 864791188308672564) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 7181492323) (lf 8412724220483030745172) (lf 7181492323) (lf 7181492323)) (node (lf 3178841) (lf 138000118513706) (lf 3178841) (lf 3178841))) (node (node (lf 6375596059) (lf 8043645193033766928412) (lf 6375596059) (lf 6375596059)) (node (lf 106115288670369) (lf 1080983764853276724) (lf 106115288670369) (lf 106115288670369)) (node (lf 131957436039342) (lf 9150666049822886068324) (lf 131957436039342) (lf 131957436039342)) (node (lf 136348502523915) (lf 1130534363252768862) (lf 136348502523915) (lf 136348502523915)))) (node (node (node (lf 4630618117) (lf 9329000500) (lf 999887084515426336) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 981890277923356712) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1080987069697327248) (lf 1080969471201902650) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 3219847) (lf 134700107071508) (lf 3219847) (lf 3219847))) (node (node (lf 1433759) (lf 1035933476472012864) (lf 1433759) (lf 1433759)) (node (lf 16040468655) (lf 1026915279751823404) (lf 16040468655) (lf 16040468655)) (node (lf 9224371956933029675210) (lf 954868681233039424) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3309867) (lf 1103475378200330276) (lf 3309867) (lf 3309867))) (node (node (lf 101165808402580) (lf 7895981168451274506268) (lf 101165808402580) (lf 101165808402580)) (node (lf 136352328261814) (lf 119852807700532) (lf 136352328261814) (lf 136352328261814)) (node (lf 61029808136231) (lf 8412697199984778100822) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375461) (lf 138000521166896) (lf 3375461) (lf 3375461))) (node (node (lf 35736342749213) (lf 8265105201110486532124) (lf 35736342749213) (lf 35736342749213)) (node (lf 55531042021381) (lf 1117019159478976564) (lf 55531042021381) (lf 55531042021381)) (node (lf 974899) (lf 137999044263944) (lf 974899) (lf 974899)) (node (lf 85770967695388) (lf 4698177544) (lf 85770967695388) (lf 85770967695388)))) (node (node (node (lf 9740061023700435124228) (lf 1026920779659116598) (lf 999889283538681892) (lf 9740061023700435124228)) (node (lf 58827831877675) (lf 1008923970718318632) (lf 58827831877675) (lf 58827831877675)) (node (lf 14698569875) (lf 116556688949306) (lf 14698569875) (lf 14698569875)) (node (lf 3260681) (lf 1103478675795738646) (lf 3260681) (lf 3260681))) (node (node (lf 1450129) (lf 1026938371845161046) (lf 1450129) (lf 1450129)) (node (lf 91882494582086001678942224) (lf 918828890439909420) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 69825498701911) (lf 1026926275271098432) (lf 69825498701911) (lf 69825498701911)) (node (lf 3424567) (lf 1103512761596231716) (lf 3424567) (lf 3424567))) (node (node (lf 120407060603027) (lf 1026906483658752028) (lf 120407060603027) (lf 120407060603027)) (node (lf 368669) (lf 1080969471201902644) (lf 368669) (lf 368669)) (node (lf 136355549855972) (lf 9150666042126304673878) (lf 136355549855972) (lf 136355549855972)) (node (lf 3539307) (lf 138004682702958) (lf 3539307) (lf 3539307))) (node (node (lf 10805813393) (lf 1035913684658733084) (lf 10805813393) (lf 10805813393)) (node (lf 99740291179273090748661770) (lf 100062672142390) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056371) (lf 16844881928) (lf 2056371) (lf 2056371)) (node (lf 123154362794024) (lf 8191029990041315360788) (lf 123154362794024) (lf 123154362794024))))) (node (node (node (node (lf 548871) (lf 100064618266676) (lf 8191147084731138834454) (lf 548871)) (node (lf 15235063971) (lf 116553870114856) (lf 15235063971) (lf 15235063971)) (node (lf 1062970472097464460) (lf 8486466144289054965814) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16712130775) (lf 1103475376589717516) (lf 16712130775) (lf 16712130775))) (node (node (lf 112710479093893) (lf 123154362794042) (lf 8781650069469870669862) (lf 112710479093893)) (node (lf 11068262641749675245580) (lf 131949851967528) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 47834326425623) (lf 123153758814266) (lf 47834326425623) (lf 47834326425623)) (node (lf 3227927) (lf 134702523695130) (lf 3227927) (lf 3227927))) (node (node (lf 10537312403) (lf 1080990363466727526) (lf 10537312403) (lf 10537312403)) (node (lf 12282388643) (lf 9150611975841031946284) (lf 12282388643) (lf 12282388643)) (node (lf 1843297) (lf 8855446073854818779212) (lf 1843297) (lf 1843297)) (node (lf 3244363) (lf 1103512761730449446) (lf 3244363) (lf 3244363))) (node (node (lf 720662262378037388) (lf 963856087936090140) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 105565935485086) (lf 981902372551442484) (lf 105565935485086) (lf 105565935485086)) (node (lf 69826572574767) (lf 8855473106447699329120) (lf 69826572574767) (lf 69826572574767)) (node (lf 3539321) (lf 138003608223814) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1335435) (lf 119852807651339) (lf 855785094605422618) (lf 1335435)) (node (lf 125355869642914) (lf 112155286781992) (lf 125355869642914) (lf 125355869642914)) (node (lf 1843407) (lf 8855473083357955145782) (lf 1843407) (lf 1843407)) (node (lf 2007277) (lf 1130488178797658132) (lf 2007277) (lf 2007277))) (node (node (lf 81605370723245044590002182) (lf 136347495383051) (lf 999903577189695550) (lf 81605370723245044590002182)) (node (lf 3288719399) (lf 819749694074175532) (lf 3288719399) (lf 3288719399)) (node (lf 1549304248486510676) (lf 7896125303430559924288) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 3227943) (lf 138001058627616) (lf 3227943) (lf 3227943))) (node (node (lf 12282224791) (lf 963856087935942684) (lf 12282224791) (lf 12282224791)) (node (lf 105015642841255) (lf 981884780365135924) (lf 105015642841255) (lf 105015642841255)) (node (lf 15369789635) (lf 8855464092651374805076) (lf 15369789635) (lf 15369789635)) (node (lf 3359067) (lf 1130534359763107882) (lf 3359067) (lf 3359067))) (node (node (lf 10805829787) (lf 864776897476165660) (lf 10805829787) (lf 10805829787)) (node (lf 106115624206496) (lf 1035951066443415604) (lf 106115624206496) (lf 106115624206496)) (node (lf 24696987758) (lf 9150666050922397696102) (lf 24696987758) (lf 24696987758)) (node (lf 85771235524636) (lf 84666958954504) (lf 85771235524636) (lf 85771235524636)))) (node (node (node (lf 11074117765) (lf 136348502523956) (lf 7453232293481722200100) (lf 11074117765)) (node (lf 1035923583015338118) (lf 1080969471201902632) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5704933443) (lf 1008918473160097850) (lf 5704933443) (lf 5704933443)) (node (lf 3285391) (lf 137998642118676) (lf 3285391) (lf 3285391))) (node (node (lf 1187857) (lf 105561572507659) (lf 1187857) (lf 1187857)) (node (lf 12819226791) (lf 1116987273641410604) (lf 12819226791) (lf 12819226791)) (node (lf 15101305051) (lf 8412679173491640680512) (lf 15101305051) (lf 15101305051)) (node (lf 3178801) (lf 134702523777060) (lf 3178801) (lf 3178801))) (node (node (lf 1269787) (lf 8486276978811053899804) (lf 1269787) (lf 1269787)) (node (lf 3959775259) (lf 7114014772) (lf 3959775259) (lf 3959775259)) (node (lf 15504007335) (lf 981902374967394390) (lf 15504007335) (lf 15504007335)) (node (lf 3506533) (lf 1130534360165761072) (lf 3506533) (lf 3506533))) (node (node (lf 10625612834976808796176) (lf 963856090620674076) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 11953940565910645915652) (lf 8456585268) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1666396739890462770) (lf 137999715434504) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 94560953106443) (lf 122052099637256) (lf 94560953106443) (lf 94560953106443)))) (node (node (node (lf 106507) (lf 100064887128118) (lf 792724798446108710) (lf 106507)) (node (lf 90067113590792198824411146) (lf 1035947767908483112) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 46734814781461) (lf 117654858416186) (lf 46734814781461) (lf 46734814781461)) (node (lf 3195149) (lf 1103486372377247766) (lf 3195149) (lf 3195149))) (node (node (lf 1812127763) (lf 1080981567373705302) (lf 1812127763) (lf 1812127763)) (node (lf 132503030849709) (lf 8486457131592242069548) (lf 132503030849709) (lf 132503030849709)) (node (lf 69825364451407) (lf 8855473088855513284672) (lf 69825364451407) (lf 69825364451407)) (node (lf 3309887) (lf 1103478676869480486) (lf 3309887) (lf 3309887))) (node (node (lf 981870491076804746) (lf 1116978477548339228) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 35738356244511) (lf 963882476215304244) (lf 35738356244511) (lf 35738356244511)) (node (lf 1630363545428901930) (lf 8486511200076538052698) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3342703) (lf 138001460543550) (lf 3342703) (lf 3342703))) (node (node (lf 123705863938193) (lf 1116978477951549468) (lf 123705863938193) (lf 123705863938193)) (node (lf 120410416439491) (lf 7527136373262611120182) (lf 120410416439491) (lf 120410416439491)) (node (lf 9224480056518695862450) (lf 138002265882632) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 136348502523944) (lf 828753600833699860) (lf 136348502523944) (lf 136348502523944))))) (node (node (node (node (lf 548899) (lf 9328607284) (lf 8191210135125922136086) (lf 548899)) (node (lf 1351717) (lf 125351036878888) (lf 1351717) (lf 1351717)) (node (lf 7449731147) (lf 981884781439172662) (lf 7449731147) (lf 7449731147)) (node (lf 16577650871) (lf 134702523580428) (lf 16577650871) (lf 16577650871))) (node (node (lf 7526974222789667537028) (lf 126450682773511) (lf 7453340386469849055280) (lf 7526974222789667537028)) (node (lf 130303739125901) (lf 864785690750517292) (lf 130303739125901) (lf 130303739125901)) (node (lf 135254830145746) (lf 125352782102586) (lf 135254830145746) (lf 135254830145746)) (node (lf 3162395) (lf 137999044624410) (lf 3162395) (lf 3162395))) (node (node (lf 14295474325) (lf 126452897923174) (lf 14295474325) (lf 14295474325)) (node (lf 3557072917) (lf 9150620983040286703660) (lf 3557072917) (lf 3557072917)) (node (lf 193520556818464) (lf 9150666036628746534988) (lf 193520556818464) (lf 193520556818464)) (node (lf 3391821) (lf 138001058709546) (lf 3391821) (lf 3391821))) (node (node (lf 990879889489035404) (lf 1035913683047759900) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4362592305) (lf 117654858416180) (lf 4362592305) (lf 4362592305)) (node (lf 69826438324271) (lf 9150666047623862812768) (lf 69826438324271) (lf 69826438324271)) (node (lf 3359103) (lf 138002265997386) (lf 3359103) (lf 3359103)))) (node (node (node (lf 7158066364012550996100) (lf 125351036878855) (lf 909811793030365210) (lf 7158066364012550996100)) (node (lf 1368103) (lf 125351036928040) (lf 1368103) (lf 1368103)) (node (lf 1679505) (lf 918839882200645690) (lf 1679505) (lf 1679505)) (node (lf 69826438225983) (lf 1103473178103300116) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1433745) (lf 9329164346) (lf 1433745) (lf 1433745)) (node (lf 4228243499) (lf 819749697295401004) (lf 4228243499) (lf 4228243499)) (node (lf 52232909840411) (lf 8486421113790339317824) (lf 52232909840411) (lf 52232909840411)) (node (lf 3408169) (lf 134700912394272) (lf 3408169) (lf 3408169))) (node (node (lf 118209782210711) (lf 1116978477548240924) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651925142) (lf 100062672109620) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 195719848542244) (lf 8855473099850629562452) (lf 195719848542244) (lf 195719848542244)) (node (lf 3490139) (lf 1130507971886301232) (lf 3490139) (lf 3490139))) (node (node (lf 10671579287) (lf 8486421093999130017820) (lf 10671579287) (lf 10671579287)) (node (lf 5033730115) (lf 123153758814260) (lf 5033730115) (lf 5033730115)) (node (lf 24696987696) (lf 1117024657439916144) (lf 24696987696) (lf 24696987696)) (node (lf 85765799510027) (lf 101166210138120) (lf 85765799510027) (lf 85765799510027)))) (node (node (node (lf 73735) (lf 9060728884) (lf 7010528450110397169700) (lf 73735)) (node (lf 26940786663461) (lf 1117004865827602472) (lf 26940786663461) (lf 26940786663461)) (node (lf 6107586579) (lf 112158642372666) (lf 6107586579) (lf 6107586579)) (node (lf 3449251) (lf 1130488178931875862) (lf 3449251) (lf 3449251))) (node (node (lf 2214731785) (lf 1026937272333533268) (lf 2214731785) (lf 2214731785)) (node (lf 1450033) (lf 7896071249239915102252) (lf 1450033) (lf 1450033)) (node (lf 15101305045) (lf 963875881829974080) (lf 15101305045) (lf 15101305045)) (node (lf 3309873) (lf 134701180813348) (lf 3309873) (lf 3309873))) (node (node (lf 50029725442067) (lf 819740897712701468) (lf 50029725442067) (lf 50029725442067)) (node (lf 483381) (lf 918839882200645684) (lf 483381) (lf 483381)) (node (lf 16711999717) (lf 8855446079352376918102) (lf 16711999717) (lf 16711999717)) (node (lf 3424615) (lf 16443179078) (lf 3424615) (lf 3424615))) (node (node (lf 10625756967207516225552) (lf 8412724189696705167388) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12027736550504854511622) (lf 864791188308705334) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 2007251) (lf 138000118136840) (lf 2007251) (lf 2007251)) (node (lf 9328558120) (lf 6051252709085342334988) (lf 9328558120) (lf 9328558120)))) (node (node (node (lf 1155211) (lf 1116992772475125814) (lf 101166210383910) (lf 1155211)) (node (lf 783720904639398026) (lf 1026943867054456872) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1531270608053633044) (lf 1008926169741606970) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3162383) (lf 137998776188950) (lf 3162383) (lf 3162383))) (node (node (lf 10403111059) (lf 1035947770123173978) (lf 10403111059) (lf 10403111059)) (node (lf 132503030833297) (lf 8043744281021662281772) (lf 132503030833297) (lf 132503030833297)) (node (lf 123710025195735) (lf 105561572851776) (lf 123710025195735) (lf 123710025195735)) (node (lf 3178821) (lf 1103486373450989606) (lf 3178821) (lf 3178821))) (node (node (lf 18143888236557) (lf 7527091322972686172188) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823350956079) (lf 1080976068271767604) (lf 69823350956079) (lf 69823350956079)) (node (lf 16175177901) (lf 1026940570264436826) (lf 16175177901) (lf 16175177901)) (node (lf 3457393) (lf 1130525565012131902) (lf 3457393) (lf 3457393))) (node (node (lf 123708011454609) (lf 954857684640038952) (lf 123708011454609) (lf 123708011454609)) (node (lf 981896882577490058) (lf 8412580088802280210486) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2023543) (lf 138003608223752) (lf 2023543) (lf 2023543)) (node (lf 94561490010123) (lf 7010456384819777716246) (lf 94561490010123) (lf 94561490010123))))) (node (node (node (node (lf 1204357) (lf 112155286732811) (lf 999881586957287446) (lf 1204357)) (node (lf 55528357437477) (lf 136347495333928) (lf 55528357437477) (lf 55528357437477)) (node (lf 1695947) (lf 1008906379203444790) (lf 1695947) (lf 1695947)) (node (lf 25233924214) (lf 137998105100300) (lf 25233924214) (lf 25233924214))) (node (node (lf 385041) (lf 7114014727) (lf 999895880608301104) (lf 385041)) (node (lf 130303739076749) (lf 981879282806980652) (lf 130303739076749) (lf 130303739076749)) (node (lf 135254830145686) (lf 126452293746746) (lf 135254830145686) (lf 135254830145686)) (node (lf 3293467) (lf 1130534358689366042) (lf 3293467) (lf 3293467))) (node (node (lf 1237015) (lf 8456585223) (lf 1237015) (lf 1237015)) (node (lf 34638307581975) (lf 94566456573996) (lf 34638307581975) (lf 34638307581975)) (node (lf 1859683) (lf 8855401042256591503444) (lf 1859683) (lf 1859683)) (node (lf 3424597) (lf 134701583482922) (lf 3424597) (lf 3424597))) (node (node (lf 4228128799) (lf 85770363158556) (lf 4228128799) (lf 4228128799)) (node (lf 1441187619047604256) (lf 1008926169741606964) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 110621361578709332299202606) (lf 8855473108646722584676) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3473791) (lf 134705073340504) (lf 3473791) (lf 3473791)))) (node (node (node (lf 2483101701) (lf 126450682724363) (lf 765699902146953248) (lf 2483101701)) (node (lf 88858040197222780681601030) (lf 136347495383080) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1974497) (lf 1008911876090232890) (lf 1974497) (lf 1974497)) (node (lf 1720444884026638398) (lf 1130500273425743892) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1695883) (lf 981890281211904064) (lf 1695883) (lf 1695883)) (node (lf 7449600047) (lf 918828887084318764) (lf 7449600047) (lf 7449600047)) (node (lf 1558295504352788506) (lf 7896161332227578953792) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162411) (lf 1130525562998865952) (lf 3162411) (lf 3162411))) (node (node (lf 12416458903) (lf 774704901707366428) (lf 12416458903) (lf 12416458903)) (node (lf 12953526455) (lf 105557411708980) (lf 12953526455) (lf 12953526455)) (node (lf 15369789605) (lf 116556689129556) (lf 15369789605) (lf 15369789605)) (node (lf 3408225) (lf 138000521019440) (lf 3408225) (lf 3408225))) (node (node (lf 14966579351) (lf 954848890023739420) (lf 14966579351) (lf 14966579351)) (node (lf 55530505150531) (lf 1117018059967332404) (lf 55530505150531) (lf 55530505150531)) (node (lf 1974509) (lf 137998641561608) (lf 1974509) (lf 1974509)) (node (lf 963856091224653852) (lf 96762929217544) (lf 963856091224653852) (lf 963856091224653852)))) (node (node (node (lf 1237127) (lf 864791188308672523) (lf 909828290805055524) (lf 1237127)) (node (lf 1333091880732508196) (lf 116555346772008) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 14295916691) (lf 1035944469373550650) (lf 14295916691) (lf 14295916691)) (node (lf 3383707) (lf 1130493676490096662) (lf 3383707) (lf 3383707))) (node (node (lf 11879456909) (lf 1117009264881107028) (lf 11879456909) (lf 11879456909)) (node (lf 62126769446957) (lf 864785693569187884) (lf 62126769446957) (lf 62126769446957)) (node (lf 14832738461) (lf 981890280339488832) (lf 14832738461) (lf 14832738461)) (node (lf 3506485) (lf 1130514568150859812) (lf 3506485) (lf 3506485))) (node (node (lf 85231410240267290920763402) (lf 954848888547082268) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 532525) (lf 1008911876090232884) (lf 532525) (lf 532525)) (node (lf 2040039) (lf 8855464093750886432854) (lf 2040039) (lf 2040039)) (node (lf 3391851) (lf 16443179096) (lf 3391851) (lf 3391851))) (node (node (lf 123705863954589) (lf 1008892086894460956) (lf 123705863954589) (lf 123705863954589)) (node (lf 58829040083011) (lf 981884780365168694) (lf 58829040083011) (lf 58829040083011)) (node (lf 2023635) (lf 16845832200) (lf 2023635) (lf 2023635)) (node (lf 3892641803) (lf 855760900920426508) (lf 3892641803) (lf 3892641803)))) (node (node (node (lf 1155085) (lf 105557411708939) (lf 999900283486847014) (lf 1155085)) (node (lf 1417261) (lf 125351439925288) (lf 1417261) (lf 1417261)) (node (lf 134154714497172) (lf 1080983764853276730) (lf 134154714497172) (lf 134154714497172)) (node (lf 3293455) (lf 1130525562327777302) (lf 3293455) (lf 3293455))) (node (node (lf 1220629) (lf 119855828156506) (lf 1220629) (lf 1220629)) (node (lf 8855301943827497320592) (lf 963864886713696300) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 123710025162911) (lf 8265096220299510841420) (lf 123710025162911) (lf 123710025162911)) (node (lf 3162439) (lf 134701315047462) (lf 3162439) (lf 3162439))) (node (node (lf 1946329101) (lf 8264961085922410414108) (lf 1946329101) (lf 1946329101)) (node (lf 96114251527134608856825886) (lf 981901273039798324) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1957999) (lf 1080983764853407834) (lf 1957999) (lf 1957999)) (node (lf 3391859) (lf 16442392644) (lf 3391859) (lf 3391859))) (node (node (lf 2885984291) (lf 1026915279751708712) (lf 2885984291) (lf 2885984291)) (node (lf 182524098199564) (lf 864791192469504054) (lf 182524098199564) (lf 182524098199564)) (node (lf 8121147447) (lf 1130485979237498892) (lf 8121147447) (lf 8121147447)) (node (lf 94567328596012) (lf 6494001593950499291158) (lf 94567328596012) (lf 94567328596012)))))) (node (node (node (node (node (lf 286725) (lf 94567328989228) (lf 8191102048734865047574) (lf 286725)) (node (lf 87650737709102135901454371) (lf 3892740136) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 13758980237) (lf 954863183674900534) (lf 13758980237) (lf 13758980237)) (node (lf 7986798647) (lf 1103472078054785036) (lf 7986798647) (lf 7986798647))) (node (node (lf 112710479126669) (lf 117656804573242) (lf 91265371258918) (lf 112710479126669)) (node (lf 24741897609229) (lf 131948912394280) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232775720983) (lf 123152416636986) (lf 52232775720983) (lf 52232775720983)) (node (lf 3277077) (lf 1130494776270176282) (lf 3277077) (lf 3277077))) (node (node (lf 10182836931262867980292) (lf 1080989263955099748) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3959873587) (lf 9150593961442522431532) (lf 3959873587) (lf 3959873587)) (node (lf 1008928926708908190) (lf 9150548943038434689100) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3342663) (lf 137999850078246) (lf 3342663) (lf 3342663))) (node (node (lf 88521223348365) (lf 864776894657544220) (lf 88521223348365) (lf 88521223348365)) (node (lf 864796144030826654) (lf 1080980466318344244) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 69826572574823) (lf 8855464099248444571744) (lf 69826572574823) (lf 69826572574823)) (node (lf 3449251) (lf 138002265882694) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1335431) (lf 117656804573236) (lf 828753601236353050) (lf 1335431)) (node (lf 125905692565667) (lf 1116992771199516712) (lf 125905692565667) (lf 125905692565667)) (node (lf 16040845519) (lf 9150611981338590085174) (lf 16040845519) (lf 16040845519)) (node (lf 2056411) (lf 1130534357749841932) (lf 2056411) (lf 2056411))) (node (node (lf 385055) (lf 131948912001035) (lf 130854232637528) (lf 385055)) (node (lf 1062946280693858444) (lf 1080958476085526572) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 66526963769429) (lf 131949851967546) (lf 66526963769429) (lf 66526963769429)) (node (lf 3359011) (lf 1103478676466827296) (lf 3359011) (lf 3359011))) (node (node (lf 84023517546408279781031942) (lf 85765396955164) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015777091751) (lf 918834384642424884) (lf 105015777091751) (lf 105015777091751)) (node (lf 6913024067) (lf 8855446078252865290324) (lf 6913024067) (lf 6913024067)) (node (lf 3227993) (lf 1103503965905731626) (lf 3227993) (lf 3227993))) (node (node (lf 4228112407) (lf 8265006121918684200988) (lf 4228112407) (lf 4228112407)) (node (lf 869299194036617376) (lf 1117012562409111604) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1080995317645164718) (lf 1080989263351119972) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 85765396856839) (lf 82467935666184) (lf 85765396856839) (lf 85765396856839)))) (node (node (node (lf 4630683653) (lf 131950455947316) (lf 6494001601647080685604) (lf 4630683653)) (node (lf 100617059360931) (lf 1008911876090232872) (lf 100617059360931) (lf 100617059360931)) (node (lf 1728595) (lf 1116998268757737530) (lf 1728595) (lf 1728595)) (node (lf 3227907) (lf 134700107087892) (lf 3227907) (lf 3227907))) (node (node (lf 1695903) (lf 1080969472745799744) (lf 1695903) (lf 1695903)) (node (lf 11745452199) (lf 1035922479140782124) (lf 11745452199) (lf 11745452199)) (node (lf 9224371956933029675162) (lf 8855392024062220468288) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326251) (lf 1130496975964553252) (lf 3326251) (lf 3326251))) (node (node (lf 12349259924) (lf 8043555121041219354652) (lf 12349259924) (lf 12349259924)) (node (lf 4228341803) (lf 123151745237044) (lf 4228341803) (lf 4228341803)) (node (lf 13208400242012121219142) (lf 8486484176279750525014) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3391845) (lf 1103503966308384816) (lf 3391845) (lf 3391845))) (node (node (lf 53328528793629) (lf 8412679153700431380508) (lf 53328528793629) (lf 53328528793629)) (node (lf 11953940565911115702338) (lf 126452293746740) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 811091) (lf 134700912082952) (lf 811091) (lf 811091)) (node (lf 85770362912779) (lf 111055641018376) (lf 85770362912779) (lf 85770362912779)))) (node (node (node (lf 1188972292462395396) (lf 1035927978913873974) (lf 828755801064947750) (lf 1188972292462395396)) (node (lf 32438747488291) (lf 1026938369496236072) (lf 32438747488291) (lf 32438747488291)) (node (lf 1744981) (lf 981902372551442490) (lf 1744981) (lf 1744981)) (node (lf 3293449) (lf 1130500273559961622) (lf 3293449) (lf 3293449))) (node (node (lf 1204243) (lf 1035945571099918422) (lf 1204243) (lf 1204243)) (node (lf 91882494649641645491191824) (lf 7896161321232462676012) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 69825498701903) (lf 8855464081656258527296) (lf 69825498701903) (lf 69825498701903)) (node (lf 3522871) (lf 1130534359360454692) (lf 3522871) (lf 3522871))) (node (node (lf 711654513434574986) (lf 1035913683047710748) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1564735) (lf 1116998268757737524) (lf 1564735) (lf 1564735)) (node (lf 61030076604459) (lf 1080981566769725526) (lf 61030076604459) (lf 61030076604459)) (node (lf 3244399) (lf 134702925643838) (lf 3244399) (lf 3244399))) (node (node (lf 12953329821) (lf 1080949679992946716) (lf 12953329821) (lf 12953329821)) (node (lf 99740291233317385855918090) (lf 1080963973643714614) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1859795) (lf 16442245128) (lf 1859795) (lf 1859795)) (node (lf 125353386082344) (lf 6051225691885624573972) (lf 125353386082344) (lf 125353386082344))))) (node (node (node (node (lf 286731) (lf 100064886702132) (lf 999900282413105174) (lf 286731)) (node (lf 11476983971) (lf 117653515960360) (lf 11476983971) (lf 11476983971)) (node (lf 1695823) (lf 9150548930943806783542) (lf 1695823) (lf 1695823)) (node (lf 16712130743) (lf 1130496974353940492) (lf 16712130743) (lf 16712130743))) (node (node (lf 112711552835717) (lf 123154631229498) (lf 855785095679164458) (lf 112711552835717)) (node (lf 97318390292645) (lf 136347898544168) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232641372183) (lf 125351439925306) (lf 52232641372183) (lf 52232641372183)) (node (lf 3277079) (lf 138001058578458) (lf 3277079) (lf 3277079))) (node (node (lf 14295408787) (lf 1080990363735162982) (lf 14295408787) (lf 14295408787)) (node (lf 12282388627) (lf 1026915281496997932) (lf 12282388627) (lf 12282388627)) (node (lf 53332690018337) (lf 9150593979034708475980) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260747) (lf 1130534359494672422) (lf 3260747) (lf 3260747))) (node (node (lf 990879889489084564) (lf 981870486714007580) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 864796144030826654) (lf 1008923970718318644) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 69826438324327) (lf 1035951068054077536) (lf 69826438324327) (lf 69826438324327)) (node (lf 3187075) (lf 134706147213382) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335443) (lf 119856096297012) (lf 101165405241370) (lf 1335443)) (node (lf 1026915284114751620) (lf 116553870164008) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1974479) (lf 1035927978309894198) (lf 1974479) (lf 1974479)) (node (lf 2007261) (lf 1130491477332590612) (lf 2007261) (lf 2007261))) (node (node (lf 1187979) (lf 136348770959418) (lf 999903577189843006) (lf 1187979)) (node (lf 4228259887) (lf 7896026213243641315372) (lf 4228259887) (lf 4228259887)) (node (lf 1549304248956297302) (lf 8043699256020504772672) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 3260711) (lf 1130507970812559392) (lf 3260711) (lf 3260711))) (node (node (lf 14429708439) (lf 1008892084880736284) (lf 14429708439) (lf 14429708439)) (node (lf 105015642742935) (lf 1008906378532012084) (lf 105015642742935) (lf 105015642742935)) (node (lf 15369789603) (lf 9150611997831264501844) (lf 15369789603) (lf 15369789603)) (node (lf 3391835) (lf 134702523875376) (lf 3391835) (lf 3391835))) (node (node (lf 10805829783) (lf 8855301932278463594524) (lf 10805829783) (lf 10805829783)) (node (lf 106115221553312) (lf 123152416636980) (lf 106115221553312) (lf 106115221553312)) (node (lf 202317723713584) (lf 1117019159881777254) (lf 202317723713584) (lf 202317723713584)) (node (lf 819740903148535836) (lf 87965493886984) (lf 819740903148535836) (lf 819740903148535836)))) (node (node (node (lf 11074183301) (lf 136347495333899) (lf 747687704002871332) (lf 11074183301)) (node (lf 1035927981061849222) (lf 105561572507688) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5704933395) (lf 1035940071326974010) (lf 5704933395) (lf 5704933395)) (node (lf 3293443) (lf 1103503964429336596) (lf 3293443) (lf 3293443))) (node (node (lf 1140957193) (lf 112157300195339) (lf 1140957193) (lf 1140957193)) (node (lf 16040452263) (lf 94566456180780) (lf 16040452263) (lf 16040452263)) (node (lf 14832853205) (lf 963875880487796800) (lf 14832853205) (lf 14832853205)) (node (lf 3211569) (lf 138001058660388) (lf 3211569) (lf 3211569))) (node (node (lf 32437673631771) (lf 774704904928591900) (lf 32437673631771) (lf 32437673631771)) (node (lf 34638576115755) (lf 131948912001076) (lf 34638576115755) (lf 34638576115755)) (node (lf 16040911015) (lf 8412724221582542372950) (lf 16040911015) (lf 16040911015)) (node (lf 3539301) (lf 134702926594110) (lf 3539301) (lf 3539301))) (node (node (lf 10625756950164884652048) (lf 8265123215508996046876) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12027664488512300269574) (lf 1117024657037197364) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 2023669) (lf 134701314785288) (lf 2023669) (lf 2023669)) (node (lf 94567328481320) (lf 130849266401288) (lf 94567328481320) (lf 94567328481320)))) (node (node (node (lf 221195) (lf 1080963975187660854) (lf 792724798580326438) (lf 221195)) (node (lf 90068884478223274941366282) (lf 119853881704488) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933972254741) (lf 1080981565829988410) (lf 48933972254741) (lf 48933972254741)) (node (lf 3244301) (lf 1130507970141470742) (lf 3244301) (lf 3244301))) (node (node (lf 10134659219) (lf 1117010364392734806) (lf 10134659219) (lf 10134659219)) (node (lf 132504104607919) (lf 8855392013067104190508) (lf 132504104607919) (lf 132504104607919)) (node (lf 69825364451359) (lf 1035933475868033088) (lf 69825364451359) (lf 69825364451359)) (node (lf 3350935) (lf 1130500274633703462) (lf 3350935) (lf 3350935))) (node (node (lf 981871590588432522) (lf 85770363109404) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 69823350956091) (lf 1008918473160097844) (lf 69823350956091) (lf 69823350956091)) (node (lf 1630361895557480490) (lf 1008926170412744794) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3375473) (lf 1130514569895690302) (lf 3375473) (lf 3375473))) (node (node (lf 123708011454621) (lf 94561490010152) (lf 123708011454621) (lf 123708011454621)) (node (lf 8043708269824413548682) (lf 7896071254737473241142) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2040053) (lf 16442392584) (lf 2040053) (lf 2040053)) (node (lf 136348770959400) (lf 999880487445512212) (lf 136348770959400) (lf 136348770959400))))) (node (node (node (node (lf 77978150488493595035746308) (lf 105557411659783) (lf 8781505945485701529622) (lf 77978150488493595035746308)) (node (lf 29139809902627) (lf 126450682724392) (lf 29139809902627) (lf 29139809902627)) (node (lf 6375989319) (lf 8855419040162426601526) (lf 6375989319) (lf 6375989319)) (node (lf 1117028512710705334) (lf 138001058463756) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 7527046280383705464964) (lf 126452897726522) (lf 855780692129726512) (lf 7527046280383705464964)) (node (lf 97318390243469) (lf 918828887084269612) (lf 97318390243469) (lf 97318390243469)) (node (lf 122060220809366) (lf 126450951569466) (lf 122060220809366) (lf 122060220809366)) (node (lf 3195163) (lf 1130514567479771162) (lf 3195163) (lf 3195163))) (node (node (lf 14295408773) (lf 126452293746699) (lf 14295408773) (lf 14295408773)) (node (lf 1387137825643986964) (lf 1035922480751755308) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 193520556769312) (lf 1117004866230616140) (lf 193520556769312) (lf 193520556769312)) (node (lf 3490125) (lf 1130507971483648042) (lf 3490125) (lf 3490125))) (node (node (lf 1302559) (lf 85769020981276) (lf 1302559) (lf 1302559)) (node (lf 4362592289) (lf 1080981565829988404) (lf 4362592289) (lf 4362592289)) (node (lf 69826438291535) (lf 1080987064327864416) (lf 69826438291535) (lf 69826438291535)) (node (lf 3383707) (lf 1130525565817438282) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1089541) (lf 125353386082356) (lf 999883785980543002) (lf 1089541)) (node (lf 30239321546787) (lf 126450682773544) (lf 30239321546787) (lf 30239321546787)) (node (lf 16175079629) (lf 954868679756480570) (lf 16175079629) (lf 16175079629)) (node (lf 1720444884563640414) (lf 1130494775867523092) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1695889) (lf 954868683179196480) (lf 1695889) (lf 1695889)) (node (lf 7449468971) (lf 8855256905078282829868) (lf 7449468971) (lf 7449468971)) (node (lf 1558297154224275530) (lf 918839884214009920) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3424553) (lf 137999447277600) (lf 3424553) (lf 3424553))) (node (node (lf 7896026205551422750854) (lf 85770363011100) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076626847213796245654) (lf 1080963973643681844) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1603336999258325028) (lf 1035944470984310868) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3277151) (lf 134701986119728) (lf 3277151) (lf 3277151))) (node (node (lf 12819095707) (lf 7896161312436369653788) (lf 12819095707) (lf 12819095707)) (node (lf 5033746499) (lf 1035953265466703924) (lf 5033746499) (lf 5033746499)) (node (lf 1974511) (lf 134699569741832) (lf 1974511) (lf 1974511)) (node (lf 85771235573788) (lf 91265370996744) (lf 85771235573788) (lf 85771235573788)))) (node (node (node (lf 188423) (lf 8456142859) (lf 828759099465662500) (lf 188423)) (node (lf 22542605918217) (lf 963886874261880872) (lf 22542605918217) (lf 22542605918217)) (node (lf 14430150867) (lf 963886874261880890) (lf 14430150867) (lf 14430150867)) (node (lf 3482023) (lf 1103469879702585366) (lf 3482023) (lf 3482023))) (node (node (lf 3288473609) (lf 116555346771979) (lf 3288473609) (lf 3288473609)) (node (lf 35737416622121) (lf 8043645201829859950636) (lf 35737416622121) (lf 35737416622121)) (node (lf 15101304989) (lf 8265123235300205346880) (lf 15101304989) (lf 15101304989)) (node (lf 3375413) (lf 134701180829732) (lf 3375413) (lf 3375413))) (node (node (lf 50031738724379) (lf 85765799706652) (lf 50031738724379) (lf 50031738724379)) (node (lf 483373) (lf 954868679756480564) (lf 483373) (lf 483373)) (node (lf 1892581) (lf 9150593984532266614870) (lf 1892581) (lf 1892581)) (node (lf 3457383) (lf 16845832262) (lf 3457383) (lf 3457383))) (node (node (lf 10625756967207516209168) (lf 8486511165991677591580) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 98531217821735768159698950) (lf 918834384642457654) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2007219) (lf 134701985955848) (lf 2007219) (lf 2007219)) (node (lf 100064618266664) (lf 720652910756888588) (lf 100064618266664) (lf 100064618266664)))) (node (node (node (lf 1269899) (lf 100064618856502) (lf 101166210400294) (lf 1269899)) (node (lf 95669055742090) (lf 123152416636968) (lf 95669055742090) (lf 95669055742090)) (node (lf 1531272257522401300) (lf 1026940568519524410) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3211535) (lf 1130514567211335702) (lf 3211535) (lf 3211535))) (node (node (lf 14161207443) (lf 1035947770391609434) (lf 14161207443) (lf 14161207443)) (node (lf 132504104607889) (lf 8265105209906579554348) (lf 132504104607889) (lf 132504104607889)) (node (lf 123710025195727) (lf 1080969472141819968) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195205) (lf 1130507971215212582) (lf 3195205) (lf 3195205))) (node (node (lf 2214830107) (lf 7822239228152575868956) (lf 2214830107) (lf 2214830107)) (node (lf 34638576148527) (lf 1117004865827602484) (lf 34638576148527) (lf 34638576148527)) (node (lf 15906676941) (lf 1035947768177016922) (lf 15906676941) (lf 15906676941)) (node (lf 3482023) (lf 1130534361105285182) (lf 3482023) (lf 3482023))) (node (node (lf 8265006124671624773776) (lf 963864884028997672) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 981897982089117834) (lf 8486367065097252634678) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8523817079) (lf 134706147213320) (lf 8523817079) (lf 8523817079)) (node (lf 94567328546860) (lf 7010483406417541988374) (lf 94567328546860) (lf 94567328546860))))) (node (node (node (node (lf 1335429) (lf 112159514787892) (lf 8781650060673777647638) (lf 1335429)) (node (lf 29139809902597) (lf 8456142888) (lf 29139809902597) (lf 29139809902597)) (node (lf 1827023) (lf 9150593966940080570422) (lf 1827023) (lf 1827023)) (node (lf 206716307161176) (lf 1103492968776024076) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 647185) (lf 9060565050) (lf 999895880608448560) (lf 647185)) (node (lf 792728653582860428) (lf 1008900880973856812) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1108007568553951382) (lf 131948912394298) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3178785) (lf 1103472079396962336) (lf 3178785) (lf 3178785))) (node (node (lf 10256632915856606773254) (lf 9329164394) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 65425170161703) (lf 1080958477025542188) (lf 65425170161703) (lf 65425170161703)) (node (lf 6913040483) (lf 9150548947436481200212) (lf 6913040483) (lf 6913040483)) (node (lf 3473749) (lf 138000118366250) (lf 3473749) (lf 3473749))) (node (node (lf 6375612447) (lf 7527136358968959959068) (lf 6375612447) (lf 6375612447)) (node (lf 106115691389105) (lf 1026940568519524404) (lf 106115691389105) (lf 106115691389105)) (node (lf 131957436235982) (lf 1035953267077333092) (lf 131957436235982) (lf 131957436235982)) (node (lf 3506559) (lf 138003608223832) (lf 3506559) (lf 3506559)))) (node (node (node (lf 4630585349) (lf 126453166161972) (lf 792721499911225376) (lf 4630585349)) (node (lf 88859811084653856798556166) (lf 8456192040) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1843345) (lf 1026926274868150330) (lf 1843345) (lf 1843345)) (node (lf 3162371) (lf 134702523645972) (lf 3162371) (lf 3162371))) (node (node (lf 1302663) (lf 1008911878707740736) (lf 1302663) (lf 1302663)) (node (lf 11879702699) (lf 954857684640153644) (lf 11879702699) (lf 11879702699)) (node (lf 122610245066907) (lf 8265096213702441074752) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195179) (lf 1130534359092019232) (lf 3195179) (lf 3195179))) (node (node (lf 12416458901) (lf 7084324429206577840156) (lf 12416458901) (lf 12416458901)) (node (lf 136902151184567) (lf 112155286782004) (lf 136902151184567) (lf 136902151184567)) (node (lf 1099008066820260004) (lf 9150666041026793046100) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3440993) (lf 1103492971191943216) (lf 3440993) (lf 3440993))) (node (node (lf 14966841503) (lf 8855392004271011168284) (lf 14966841503) (lf 14966841503)) (node (lf 55531042021443) (lf 125352782102580) (lf 55531042021443) (lf 55531042021443)) (node (lf 1974449) (lf 134700240912392) (lf 1974449) (lf 1974449)) (node (lf 981870490002604060) (lf 12348751880) (lf 981870490002604060) (lf 981870490002604060)))) (node (node (node (lf 1368199) (lf 954863185889493046) (lf 90164651655204) (lf 1368199)) (node (lf 1333088032240467976) (lf 1080980466318344232) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 14698602707) (lf 116555346772026) (lf 14698602707) (lf 14698602707)) (node (lf 3178761) (lf 1103473178237517846) (lf 3178761) (lf 3178761))) (node (node (lf 1187981) (lf 116557293273172) (lf 1187981) (lf 1187981)) (node (lf 35737416572945) (lf 8855301941074556616748) (lf 35737416572945) (lf 35737416572945)) (node (lf 1826911) (lf 8412724209487914467392) (lf 1826911) (lf 1826911)) (node (lf 3522869) (lf 134701180977188) (lf 3522869) (lf 3522869))) (node (node (lf 85232590831888008332066826) (lf 963856087936040988) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 532509) (lf 1026926274868150324) (lf 532509) (lf 532509)) (node (lf 1974501) (lf 9150611998930776129622) (lf 1974501) (lf 1974501)) (node (lf 3441003) (lf 134705074077790) (lf 3441003) (lf 3441003))) (node (node (lf 12953329823) (lf 8486529180390187106332) (lf 12953329823) (lf 12953329823)) (node (lf 58829979623499) (lf 1008906378532044854) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023603) (lf 134702925594632) (lf 2023603) (lf 2023603)) (node (lf 9328607272) (lf 76970512121868) (lf 9328607272) (lf 9328607272)))) (node (node (node (lf 80999653353768227677749252) (lf 105562444922938) (lf 1071957877524906022) (lf 80999653353768227677749252)) (node (lf 26941055131685) (lf 1117018059967332392) (lf 26941055131685) (lf 26941055131685)) (node (lf 1098999269653364884) (lf 1117012562409111610) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3326223) (lf 1130534358420930582) (lf 3326223) (lf 3326223))) (node (node (lf 46731190509587) (lf 119856096591962) (lf 46731190509587) (lf 46731190509587)) (node (lf 1080969475564880016) (lf 8486484153190006341676) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 122610245099727) (lf 8855392030659290234956) (lf 122610245099727) (lf 122610245099727)) (node (lf 3211591) (lf 137999849930790) (lf 3211591) (lf 3211591))) (node (node (lf 88521223397525) (lf 8412535038512355262492) (lf 88521223397525) (lf 88521223397525)) (node (lf 96114251527134608588390430) (lf 1008922871206674484) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 62129856929895) (lf 119855224012890) (lf 62129856929895) (lf 62129856929895)) (node (lf 3252619) (lf 134705073340484) (lf 3252619) (lf 3252619))) (node (node (lf 2886000675) (lf 1035922479140667432) (lf 2886000675) (lf 2886000675)) (node (lf 1495237412451287052) (lf 918834386655871030) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 8523800679) (lf 1103466580496564236) (lf 8523800679) (lf 8523800679)) (node (lf 981879282806915079) (lf 828753600967917590) (lf 981879282806915079) (lf 981879282806915079)))))))
set_option maxRecDepth 524288 in
private def p38209 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x37e48ab8171012602cc58d816b06320ca41938e9d1cfe3c3c076914d83fe45328abc05501b244fc155807122ae06fc0dd81b71f4a39fc74e912f22b703b405691598cea19dc33c86410c8a192434f86970d1a073c0af84e10241455e1c8838d064e0e4c8a98f0ea2ab06dc890514f814a251479680b501760b341618f0f1e9a09fc1418ee71c4e01340498171229e0e241c983a11d7e37e48a9c25901b244fc02c81cd0d4619243318068a29f251479680a505863d3413f8ee70506389c1668f0f03fe0aa406283190652453c73f515180b208f435586410cbe035c89f914d000a01828a7c04d045600bc8908e9d034203b46fc914d80b2096408f823d22971a3c3b486aea293047c030911b8d122bd63c7865e86971a84135c7910d05029657a8f65073e3d3413580a5069608b477382551e1e4524193839095eb09ac8a4838c84d72bd4135911aa29302941a582cd05863c3c7a68255045a3b9a57ac6270bc617640df81bb1f4a39fc7c8849f091e2bd28a2c3a11ec945063cb877aa237178c2ec81bf03763e9473f911b1f2144961cf8f64a237127c2478afc928b01e48a247cd880e0fca3e5c7cb0ca7039c07686528f97015c1c4838d06320aa416681271e1e1a440ff823d0c7b1944358426b8c56189c2f185d9016602e406381bf037606dc0d88fa51d3a3afc27584b522663e6c1f9849f128a101c0c840a58c4e178c2ec8a0513f21f2c05281bf224a3e92052ca0113e21f3c8a28f2d04d209ac1a591070a421f243e6862713f22814052836722360e241c68319059a0b0c7878f4d047a1ab432486790c7a02b406b8df88c7b44bc1f0863d0ad244d63cc875d8f261d7288dcf65072628044f887cf228a3cb413487c90f9a189c4fc80a507420e7c75f8f4d01b244ec207912f07c244d47d28f9b0a0e10e41f947cb93e21f3c3e5862713f218ac0dd913d1d3a055c8a089250322063c025911b229204ec1d7514983760b0c06e80cb012e10ac17d51478d6202b4328867ca237446c1c4513d8c4e44f28a2c2c904ed450e8678fa4814b44fc75f80a51d3a068473f91418d0a3d92116c22d003e08ca342c32907420e22052d13f1d7e065c050809b0696441c313807702d605bc0bf81710302007401780e71ca6389c020807f0cda19bc32286490d9e1a14052822f1dce088408340a5a27e3afc0cb80a7013602941c6839307460b8c7a6513f832e189c0cc819b1d3a39fc0a7c0772279048e0ff823c814b065c05380a50c4e02ec06482cd05860b2489f8f0f1e9a3cb47d281ff0a16141c241814f07120c6411e86af0c9a1a3c8a08e9d02de039c07a81231cfd45060d0838ba23639fa0a7c197014e028404d8627072645041718e9d0d9a06643208ebf0d7a07bc1368159029e251a1a5c34b22560e2a8a0c62702d605bc0f780f51d7e066c73f513f8c4e06a40d28e7f1d3a44f607a816ea2770b8c89cc0ad0d9a44de3c78674a26b189c06c82e30d9a1b4c320864d0cea1a94056912f1f4a141c28681d302e244cc0b58e9ca26705c40b981751ca6389c898c04b012544be20b8f90a25702fc060839087170e2c1b3912b059a0b0c7878f4d225a280c85e8a04a25b09646fc512b86960e241c881bf03763e946fc91271eca0e7c7a6825904b63c3c894caf11dcd449e31385e30bb228144fc912589d612644fb4b1b816602d41c84b1580be2c0e1668af18412092a1c5c34b07151dd63ce85af0caf195c3ba465d875e0e3232ac7850caa1dcc2d6434b86ce19741a54653a2423a721a5c627224a15842ab8af116362c845818acd162a112c2ff85250c721e64329875d0efa15ac1a585cc8cbb446c32e51258c56448e2f185d108f14486313911f80ee05ba32ec3671cfe3e8c2f185d9217a2c742ab8b170a4a17e430e87810cba1d442a3848b09362bf285ec5f7217944761938f64a2370ca47b251198bee18721c5c38906863d921c4c38b018a0e2288bc7950cba1e0430e465b8be6136423c42138cb61b9a108c211042617b2043c4dd010d196623987210c3e19643c5510ba2161e5288ac131066d444e2fc861aa22303f40a1510f8bee18ea886c7830db31e4c36c510b8cba1e0430f510981c607da19fc60f0bde0cfc3125107958a0d5455051058bee187a881c2e10b5d4406301863aa1ff1e5c37050fd8a221c6c3c9873ca1f704540c750f988a212e287bc5f308ae136c08a847a95b72b6c1ad8aa0a1eb112c23950f389a218ca878c94b06c62a82877c30504760c8238ec7870e391cb639687970f0143b632a86e506451c8e3cb872285ef0bdc17780ca810f07ac0438190a1d718dc2d687950f2e1dba874c61b21cf1444872c7850f0e1cfa871c44908e1438617290df8d561e3c36650dd8e06436e3b4868ea1b302f40618034a1af01ec6fa842307ed3fc621380ca9fdf107c86b4fe59fe23f942458feea1af06cc28150d58962433c28250d38af618ca868c0e1074a0bfa24ec5d9093231b224bc49d0bba125a282cded096a37d2280c505018e1402867c1b30a32433620f8506a19715ec864c5e30baa431e26e8632a18b187429a90c38f061d1e3c98746a1830f7c25e50bf885a10fc06550bd8c3a18e43c090bb8f2e1e5268ecd1d1a4e128c6aa4d1d894a129c68e50b98bfa187a85bc45b08ba00d22c2c5830b0a02b285ac4e108a212da859c23b04b9) (ReplayFast.packedGroup 6 0x37628adc05722b5462602b803d01aa44de03080ad226e197a541c0a5059a01d48ba800d049207f40d881b7037606fc0cb80c70c520a8402f827f04d22a0a8c2c48f024d45ae7358f6100ae106c0564a8380ea189c7358057230e1f347ad43e7859a017c134c32704950926166805f04960c9c78a400d8c520b3403a917505420294313801f005e00cc8aa8249230a02cc0638197037e06c404b809307ee0fe40b8800d037609a2006c02f22aa07e431482cd22ea0a8403882b71506015c00691891d163d247a080ed083612d42b383e722d6057a8c4c25b04fe37b48c3c2b700e2189c20a8567160209bc35f86450cee02b406c8e83096a3af2006cecb1d0a3a847718edd01da036400651858c520b3403a917505420e341c883270cba0ebc0f38092a3073b3c8a9cf3104b63772541c629059a45d4150838b07220c9c1978e6a871700bc8aa80330c4e031c0df81bb07ee399c72e8e551cee39f413f8567096a2c02134c2691cc5092631482cd00ea45d415080a507160c9c12487ff15062c6c78a465d8166036c32e4a83803e01d45418a8b0b0e2a1c06f8433012d2c6e1328a3f0b1e28da3ffca01140a163c4ff438b805e4554019801f0c520b3403a91750542189c1c48b1b07220e4c04b8093018e065c0df81bb03620fe40b883f70716399c7318e591cfa397472a8e77056201c406c841b096a09fc3ff913a871718a4150805704d20e2c15b80711e823b7475c8f9704fe036420d913a8717159c5008357147109a67528f131d123ca479180d9056201bc076800d883612d400640a58c520294134807507161f2c1669153054245d6107827aa2a71f2c8968f64a2a315041eb513f87260732896c39f064e0e223e5c38b1dce3c3c3e582571bf11f2e1c58ee71e1e07ec02c80a504fa18a43e5809b014e065c89f8ebf22da3d3415082c907220e34892c319072645f23e5c38b1dce3c3c0fd805904d201d48ba80a50f963d3416182911e5a01c4159912d224a0e441c68319073e08f4356877f225619e4065840f01594496052826905223cb4159807100b206fc7d2912f015a19e432486ad02460c64892512d8f963d348b68ebf01aa37e2892d12507114476357864d8c9a1a3c08f47cb87163b9c78781fb04d201d4052827d0c520b5415082c904f600bc8aa8e9d00de1f2c38780d91d7e455c7b247cb859209a403a827b004e45d4207912f019606fc7d2470f855a0164056913b0cf20e4c32483890d5a0c6411e438b84d2029413e8293052e3cb47a6807105560e2c0cb81bf037606c47d28e7f1d7e44bc02b80d9015a19e432486ad0e1e3c3c896913b0246194e1c9831907110e2e13480a5052e3d341498f2d055601c413e865302e2458c74e911d07160b341c8838d064e0cbc1c983af1cfe015c0d08df901ae450a1c5d11d0ca605c48b18e9d04d202941498f2d0c4e3d941c58ebf22ae0e8434280c91cfe06843e58fa30906121c8a8438b84d2029414b8f4d1bf2035c1498f2d1e1e07fc02c911d0ca605c48b18e9d009a45d403a8095055601c413e838b07120e4c17186cd0c82101c31f86bd1f0a3e6c136803f076a054c00b514595ea1aaa8a1c627227644bc8a1511d84d2029414b8f4d0e1e44b4787470f80be0b34104911d0495194e13480a5052e3d346fc91450ca6096488e8f0e8ca709a43878ebf22fe3a748a283191bf2015405282971e9a0a4c79682ab22a6190434486ab02463c3c1978e7f0ca646060d0811ea2a7451413480a5052e3d346fc80d700aa1c3c75f82931e5a0aac13e85e50bb2197c366806122a60b8c01d83931ca60e3409f82cd066d45fe0c09162a28b1c3c75f91450711454e02a813900c200ec729470f8e1e37e28a8c50b1f491c3e13480a50e1e0b3478782971e9a0e2c1c4839322a50e2e13480a5052e3d3412c82931e5a07fc155831922a20e2a8bec2e321be08f28bcc78f0d551c3e0e18269014a0a5c1c8838d067a0eba134c269017245f2134ce27014a45dc8b68ebf01a20b0c036862b22f23cb4387917d017e06fc0dd81b71f4a39fc74e819102ea03b402b912f227e456405682b31e1e092c18c811f0d121a2c32086450d3e1a5c0e7815f02ba138c13489e8a2fb02948bb82c322f91c3e052917705861c3c8bed12507191c3e71380a522ee45b475f802f22aa3a740ba91791e5a18a415282091e1e0acc02c803301a244fc0368627018e06fc0dd83f71f4a39fc7cd912f01da12d4387517b8f221a5a8bcce27014a45dc8b68ebf01a244fc161806d04fa189c147827b1dce00bc019804322aa3a740ba807f0cd6190434a9179071a031c0df81bb07ee3e9473f8f9b01da12d40af5179814a44948bbc62905460a9c03c82c922e145d60528629015e02cc05a838d05e2037c1519173854e45c6105827aa2df1e3c37e470f82be02b434b869b8f2219da006c15f0d2e1a6c322864d0cee1c3c056800d07c545b60d882c307460e32052c0a51ec945ae34d87690e1d4566076805722b145a606c9164a2cf0e340658393081e45960e680ad226e1a7a8b1c62722c301dc0b55133a26605d403a8e26a2bf0e248a7c39105860eba895c5e50bb2017402f8337225502968a79157014a3d341cf838d01660be28aec6410cbe01828abc1b107420e32052c9451e5a029413f8ee70506389c02680750556453c3138ebf227e)) (q (ReplayFast.packedGroup 6 0x17842ec87fe85cf485405282350bc2176417387ff8aa21ffa173c31907120e841c9894504b208dc8cc8dd5055a016403882e70b02162c34dc26f015a1a6c35f42e780e20ab402c8a4d05ce164c366826f0d7b1e3c35e5215959e479e1aa8aaa9c9b39348f38e0e8c9310646f4464580b202941588071015a19e432486ad0cee191435f81ff0bc217641378de90a8a154458b82450b020c64526839307111c3e8f8803900c1190602c82b1015a19e432486ad0cea190436681ff235e048c387854106322c6c1c48a8b0726161c174521380f20b2413b827b04fa07e438752118c4e0fcc8f883f900720202907c1ff0a8a0912906c0590246090c2a28f1ea4171dfc3565209823e398a903c0d701a636e28f7c0d723de159c6f651ff84aa09646e64e4d85160a0c7634af583760ca4342838907220e4c06482c92332201c8a98af51d4a201c744813b1baa38e472691a723f71a8c8f2c77f0cc52bd640391fb027637148f28e2d15ea469a8fdc13b23ca190432f869f1c9a37248d38e2e9c9b189c0e681d502e6143472685070a1e39428f2c059056219d435580ad083237a412c91af0b22165c54551a780b209648f25165814a0ac4006920123f601ac8d381bb100e0ca43428e8707123a8c1c981990276374471b805502e645928d3c00d00d647ec3138e61240e066c0d491ff1d4501ae035806f00e23a1c77581b7234d481e0068e6123ea015c0529201056202b433a86790c82192434f868d240e3a8c1d083890632047a903d1f500ae189c08f81210632120c1c4839303aa14342808f0b091e3bfa902c5671e05480e0b881cca403106477f51ffa19e3c2a8fec057015a464c09351fb81ae37428fac0e701da47d28fcc6270906123c2858f0aa3ef035c06987cd1b7147d68aa8e86a3e7031c1c851f18c4e01ec1f984071c39466606c80d71b9133ae67591990b0e33d28f7c94501ae37528f6c945036e44840788e3922c605c402c82b1074245fc1c48e0f0632010403f866b0cda190432286ab0d9e090c172857f0b0e2c728f5c19b03423a0a8f4c4871a91479e13f8e08a3cb00ec03051e38bca17640d89157066e0e428f0cf030a8a3e1a8efc7910cd944e689c82e4a3bb1f3470551db8632048a8ecce8723af151474a51d58a6a45062e691410e89474e06f91d1809a024a86ad0d50d59473e02c91aea39b16046bd50e19e0637b48d780d721c1472e0cc8175015a02048e4c6750f1e19aa8e3c58113c9471664e8581192d1f3620e87cca31b105420c8f868ca31aac35886410ca2197c382918ca38719248e0c679015946fe05686750cf21904324865f0e0246368c68064a37b1dfc38051b58376201c1c6839107260c6417486cd0c8219d435580ad048646d28ddc29304ed46e635887390e0946de02c805b1dfd46d60ac8e86a36707e413d51b19d7a1a147b051af83fe08fa3e6c0750c4e1f328d6c5e50bb20cdc1d78388a3570edc8d4c48f07ad469e89082c9234b00bc13d51a3859209ea8d0d17f1d51467e20c8f3ca27b159c1db84b507d1201e03b913c84d301c414180d3231100360069177128a029413488071e2945ae346811e928f039c07691551d11201e052800d04d20b340388947100e0ebc1c4838d06320cbc0cb81bf036e45aa8cbc0ed0c99201e4a380a5001a09a48bb82cd03620e341c88319065e201c70b5195950e099451d518780c2001408f4a4da32a02b2403ce6b00be29340d080ed00ae034c14182b700e2201c07180cb081e465a8adc48f1ead201e03d88070ace3d6a526ce8f03ce458a4a3c0a5001a09a4798465d80f60e2e20e80ca84d345dc4a282cd00be18ac313832722ae0e4412580b9018e065c0df81b7006607e4104819107ee09a41c58ea91d16384c7658f131e923d040ba84b5050e251a1c5c05722a60e2c32e918704fe0a0c704465d85623ae47108e971f2e03640ba841b22b50e2e31581910c4e383c7638e891d4a3c8c794828b02ea12d44a34269837602e44a2838b1cc50036166805f001a082413482cd014a19740cb81bf037606dc0d883af07120c64526519da32602b2326c64d0159466e3bf868ca33333dc678858f19d9293603a917522a645ac7984a4b9496293c2c08a4ca2d70ac47358ead1d1e015c07680d9023e45ac8c9c68d21ab1dfc33c464d8c9a19ea32ec2cd0cba01d48ba805f014a0e341c880cb075e0c64197917f22a6464c7478f310562103c735805701da435406b9197815a3d5c33c86490d1a049c247841f1ec1435631385e30bb237a46ea841d083e43546f6849f1bea159c2478d48a32b19f417386d58ca21b528c9ce6b03423a3a8c8d18f1d3606a472a518f8342069473e518d80120f428c4c2b12276015c02d8e74a2a701bc0388e8884930134115400d859a01d48ba805f014a00341c6839107260c9c197865d075e032c8bf824922a63c547358f311d1e0adc0d09188a317163c551518980de103c02b913b01ae37728c1ce890342398a8a9cf311d9e09fc78a4a838f1e1a22124c2cd07220c9c8c1400d801a18a4166807522ea0a8402f80a50166065c0df81bb036e06c41248071056e4624541824b064e454a8c4cecb1cba3a147508ee301b2106c8ad8e3380ea05c40b98093009638ca541c0a5059a01d48ba800d04920adc03881b1037606fc0cb8a831d52399c7a4841b2312) (q (ReplayFast.packedGroup 6 0x1ae2397c5d90bc6125238dc4870a1e354a050c71b24a21c6c050837924851c6e0508bf9245e0d9c38d872f1caa2c0c925c13b02720eaa581c71b0e5e39540508bf9245e189c716924b1d3606f4866862b0ba2178c581862b03e6063c4cb81031699492e397862718f6328c0508bf9245e0d9c31a84e31d3a321c0f983ad243b0b14210889e8e5f1c6c4518ca301422fe491783670c4e201c397899702d605b406280b3018e06e40d6801d01e239f41d68e591c5618d40bd8e7f1bfa169417980928e5f201c38d8ca301422fe491783670e5e03c40bf9121075a031406381b91cfa18d48afce7f113f16ec2d2472f900e02845fc922f03ce050a38dcbe51946180c451862718f602845fc922f06ce178c08e871b113e0d0c650921d18be112c8af861f0f061e4c39792530971487631585d10bc611ea44fc6271d1e492c1d5471b8142228c5fc922f06ce189c38d8ca106863a3c90e83aa8e372f9408e8ca30c061c6c8af889f18bd457e2ec85e30946126c636471b81fa189c63d861f0f061e4c38d889f21ea317a44fc115169a0d8c4cb479585822bc2370d0e50a25127612d8e8481431b84050923d1d22047424e8e430c5617442f18f7308f6317c2378f68893b189c63d8ca30bc603c489081b9093a3dd2050c6e1169a227c45192330712028492681b707220b34161879522be3bcc79882551d9d1e563708b4d071248cc451889f01424934403862718f6328c2f183430f2a3282926c62b0ba2178c7478e2d0742063c4cb8103160711ec62f40a18c523e7c74792551d162c0c742821b04aa028474382a1059a45d2581cf9f24aa3a2c581924d1d0d492631580c5016606b492482f8a4ab0e7c1c44795a2321e043cb8795221e494e26f849d89d61272370c6e124a30d5459a515fa2be3a3c927c1b122da45548bf802f003a45dc115515fa2be06dc747524d84b23712925c1ad03ce05aa924c297032949168b28eee8dc30d4c37087a186aa2d8a373c7930e5d1b861aa92430dc22f2c92286271746180c31586e70de61e8431d835909be138c4b48baf248f07bc28d5245860e180c9198321047615745e046e18c060c1c91985e10bb20d5485e861d0afa1e043cb86e1064208d411d85511781490e1aa8bcca483144c872861e8f0b1e1c3c2523f8cfa02b291ece91100e39ba91dd16d22ed48e67359237900e3a3a91ac7930e3548ce51c8355143148c61fb8f6ea45309ec78b4bf987262fe49148ca295bb2b2458e836f15b948be5fc8c42a45b0164091823d23663a22915ce871d2217942ec8e5506760c745fc8be498630e7c7474bf997f20da41bc8cf497f330c41b78bf8a4530dcc5f2522783de0eb2367c2730d821afc3bf87910d5a1b3c09191af06e6150417485ab0b3d489630084e50c75488e8f88f6ea43f01dc90f5221836e0e4290fc27904ee00bc0629120a43b06b4078816ea43706b48bf4807836a201a8dac0770c4e46d290bc0770c4e00e401d8e191c8646d6078818302d91f3e16887c98842435a341c7970f2a443a119c6830f2219820fac1f50465141674485671d2d07d616a81f5001a028428241f58142485c0fa85059de609646ee42df8a0a37120fac94505be17642f282d10722028490b8337100e454c8c282d5071a0ebc8958627140a27c44fc87cf0f9210842d485a5019615042d580cd03d607d48da89250a0e13b40ab8e9a89df05642778e9aa42f0b4456bc54f084216a216fc0a1128a0b5431385d90bc6065c0db81bb037e06c48a983af0712127c18c8ad71eae3d8416f8a0513f213ac4fb42df882e0b5c16f8e6b1d1e123c07691fc95af189c5708ad715aa13ac7b052158842032a8c2c2ab055a3baa4a3c0571e523c7c4a381a9230947be20b8efea3d706ec1948390a24f096c7614f9f81e24552119c9f106aa27ba050c2d50142459416891570c5647ac3ff80c7036e06ec0df85a923de063c08a81130a3608cc4fa8a03224e27ec2538f9e84670b548b282d10ffe031c2d4823304b6153c6e8423385a21ffc06385a50b52485476185530465485616887ff018e47de2a785a8a3df47bc49c893d86aa24f28f7c143226247bc8fb81750a9e3a8a8fbc54f1d0d47be2a78e0aa26302cc05c91309bf747bc8fb8dfb02e638028fbc17b02ea38b28f7ce2f1d0605e470251ed86b22b3a8f5c34306820e22050c0a105a21ffc16880c721af16dc2d247ff87220cf41c64649883a0fda322ceb9033639da173cac906aa2a92050c2e70142065c1568059128a189c3228b0114022b2458e825902b213bc6ea8dc503fe4484137803101ce03c436090d71b7a1dfc6f686471bca0ed402380168c8b0b9c0cb80a5046a17842ec86450c92460c890802f003a08ac8ff87fea30747ac72a81991cb1192605282e70c8a065c11a85e10bb2201c8c181990c9237228c1c2350bc217643248dc48d0b065c752819903363a244038e628c8b0b9c050809b014a251434291570176032432291831baa09648f64645846a17842ec85670c8a192612c87fe8c8b065c3138dc11bda06841fb8dc500624482173c0a5055a01644a28af5242a0b9c90b82590c8a04fc6e08dd51b7a01c40ff80e9023e1a3c3b486c30b2e09bc8fb91ee8c8b485c12c80a5046a25148cc8dd50c92191290cc11f01da03a4716459780b219ec35780ad0b2e091290bc0a5046a) (ReplayFast.packedGroup 6 0x16947bb841b0ace02b47b7867907ee1dfc7b683b10e0246a2958c0b3018a4942957c14d03ca06b40db880700aa396473780d505724abc1d6924904b20e64926887d06f22332926c807035a39640db8e6f073206e473e92a9032e0314056913b0cea09f43c7921f0d9a398c17482650b56493462452af900e44fc6fe8039037239f495481b71cde0ae40d68e5901aa065c02a80c5255a02b433b87910c8619d43c7869f0cbe19ac0a681e5016602e43138061046e0f740b68171039a01fc1c9827d05f10f7640381ad1cb2031c05c86270062039c07883f7002e38ac73b83dd02f6020289fc807037239f495481b71cde0ae40d68e5901aa065c02a80c5255a02b433a878f0d3e197c8da8e2b0076018412b8e5d227e4962956c07100da398c955c2911bf94aa620b8e74814706b40db80c501720154313831d242e3abc06a80610cbe19843c787910cea1a2433692a501460ab41598f351e2e487c148827b04fa3864017807f254f05c40b652a5836e06e47ba819700aa4a9472180e90242123c7b652a5836e06b475780d503723dd40cb80c70172015431391b501e238640b6806d02e202b4209841724223dba924cf35063a399a89fc171035a201c0cb8e5d1cb244fc92452a3832e02cc0628629054a3a8489f82f8a5430acc0ff80710cf61abc05682450a8216442d492a08603033406a80cf1d0638041d282970b7e0c02950d12f1f494a7e1619220a53b03b40d0807106a20c740ae925d23361a6294dcbf918851b1639c86c4a2e316e42d04ecb9d963c4c03c9170a53307fc376837b06fe0d4431a92891d391bb637486ed0efe1ce4356867d048a02b42a0841b225e0b142d45295a52a3a7293cc20b24f14a5e1fb8edca52b0d44796529387ee3d02943c1a300de4a1a37cc77f0df14a4610582a2a51f0afc77547078dde1c1a946c2a901ba0a4477582b5056e3bdc787839f0b720bfa148c075052209da945c40f24023c3c944c2c5113d4a1e1bd815d0dda1ce434e51c9a39202b2942c04d0526082c115528381aa033c751921b1c154a0607580e91d0e201c730527f9e260d4479a527d80f2494a93dc17102ea496470b527980f20a3c13c527784120f9a93ac355192149ce1a8815ca4e30154067807f00c649be8f2866ea4bb03b408f521999020d545d44cf388a2138425c47a189c2362a3cac05f0f291bc60db82c307190e76038826c83cb48cc050921924d611ec0f2925d24de0e74716833d0ab3156435dc35b06a62d3235cc6b922311ade5e48355193d15663d08c42873b201c03b85e50bb218a40e181ad224245fc012923b066a0cec11a925305460b5407083a505820bfc126855904ba1aec35b86f30f0e1e34378911919e632841b7839ca4bb079423d807724e206b4890917f005e4972938c47b100e079403b80a10bca17643148e2d24e20cec92982a5236a050a35cc7890eee1ae412e52718c5206dc3ff82c905860a820f2d21908f60284919927103ca38b419e9273064e06dc3ff8ec3058609647655273a43e3b1c40385e50bb20cec7698add02d60a04765416b80ee18ac31382c105f202cc06e816b24cf4484078819483cb11ec403921924e2487c03b92330142189c2f285d9035a05ac8bf8ecf03ce0794939833b1da62b7472692671d9549ce8b683271d960964761527188f60284936822b24df201c2f285d9005e08248aa833aa4db01dc3158627003a013c026816d02de06b40ca526b979a0d54651526785820be290cc47b0142499c90c8e2d067a48ae9158b4ca4cf48cc933821b24d30d5c5a6526788f601dc10a81ad22fe4484017925d05cd49961aa8ac8a4bb18a415382a524970afc13d522b86a62d8a90cc0a108f638b419e917586aa0d6c6214f9f86a633d2716c8070bca17640a08f9f06691c6e02a80d50336073408f919b0d4511ee23d8e2d0e3604fc747471b9b8a48cc050847b1c5a1c6c8ba8e831d1609647478e87067a04ec1938e551d2248641cc8ccea2eb3a2c18c8483026239548c18057024a1a243c7865f1b8a45d401f8e928e371c6c618871b014217942ec922b067a0cd2915c71b08f6492c716471ba4563a6431585d90bc645b41618e83071a06ec0df8e551d36126428d871aa45711ec71680a10bca1764072925d066604ec91552638e7219ca930ce8524bf037414b82f8a4333a642458e949bf7047c008826e88f7028418c923301fa3a3c19e847b027a39546e28057007637ec748922b034e4864344878f0cbe45d474580e124bb0b04928c5bf05fd45d606b80629bf70c9c8b6925088f73a3c0508e8308f606748c183291d2111ee23d8e8b0c5603f40c78e8f01420cf492e8dfb24b23a1406e807506324984748926306560b0472a917505f2015c90c8e8922a609f434782b503fa1da492f5263a4663a1c12b8dc4a4c311ec745862b01fa063c74780a1067a49746fd92591d0a037418c832706520b0c7438e5505f201640fd921904fa0a443478e8922a61da4159925f8d8609ba92ec9ad06a6265a23dc62b01fa063c23d896924b70d544cb447b9d0618ac07e80a11d1e0cf42e885e308f6496c1cc8e910652050a92dcb630206331292cc07501ba0a5c8e85257a2da3a2a929c20f058e09ea928ce8704b23a2a327c6c5002e1ce4327524d900e031c0dc85a5248739f431a8e7e9aa70b041254b038eee)))) (q (q (ReplayFast.packedGroup 6 0x31c06280d51c0a1f349658eb884c705c493e814d03ca06b40cb805500fa033c938827d04c60a1c05686750f1e1a7c951820924da08aa969d27d06e21bb40d681b9036e065c05980c5017201543138f751d7a3ca406a8071056a4b4c05686750cf21e3c3bf866b0d3e1a348d4811f07260e64073800501d23d240b68e5105f205c48da827d00fe3892969d27d03723ca403880c7018a02e431392d31f2e0fdc7c68031083205b47c08fa502e200fc3e685a51c4a16ec93882831e914b4e2088f8c86e30dc40dc831901463c2c93e8f29029a079406380c5017e02e4313824b00660f741fb8fa522a3159c7cb4371814606b40db8197018e031405c80550c4e45449418ef71d4647bc96692c71dd6487c13d827d005e00cc105816d07ee3b0c0b88f0300e60dc43c8866d00fe382c1488eef07320abc968c25b22750dc633b86a1015a0dc40e652c7814647bc37681b71dee4a0c0a681e5032e031c062805500e20ad405686790efe1c049638f030ace3c3c2d4854123563bfa966c0390076382c8da8e36a58f028c8f786ed018e02e402a862707ee3bfc1d8848f079d45468a892a588360f748975151a4fa1bb40db91510dfa1c04381878f0efe1da433586790d1e4b1c78b92a5056e0f747bb52c7a2a21c043bf867924fa06b40cb8055259a3a9406a92c700e60f7405692cf857a3cb2966d1510e021dfc33c814d03ca06b40cb80c7018a015403882b5015a03548cc8ea9258e4b2e2b392aea5930e64174524da4fa2bc47635151a49a4b1a129c0c7018a02fc05c86271ede0fdc7b680330762123c8a88252a58f49f418c86ed035a06e40db8807032e031c06280bf0172015431385d90bc6092c017803302da0fdc0b88eb91ede3c8c06a8071056a02b433a878f0d3e07347c3849f06e60da42478c72a49b49f418c86ed029a079406280bf00aa49342b382510a8246ac78f4af1818a02fc578524d8632493437651298632031405f9128a49b031405f805504a215048d583dd1f211bb6051814d03ca06b40dc81b7100e065c02a8e611cb239bc73e927d01aa4aa47318071056a02b433c877f0e021bb418c92c71cee159c92652c7818e031405f80b900aa189c1fb8e7500660ec4129854107a14ab62a0824c8ddb201c0dc8e7d255206dc73780a31cc249f473182b5035a396406a819700aa01c4056867b0ed21bac3768e6707320dfc31a924d87ba39fa376c807037239f495481b71cde028c730927d1cc60ad40d68e5901aa065c02a8071015a19f439c876b0cf61da437580c5017e1bb472e8209049a1504926854f1cfd49360cb80b3018a18d42ce837f0b5644fe1c982fe8ddb201c0dc8e7d255206dc73780a31cc249f473182b5035a396406a819700aa01c4056867b0ed21bac0a681e5018e02cc06280b90c4e18a410a83dd1cfe18d42b3837f1cee0e4c1f983f705f200c4152809102d90f7606380c523ed028e0a681e5035a06e40db8807032e031c06280b900aa189c2f285d9046a0cec05186ed1cb239bc73e80d505724aa492692ad227e02b46fe86750cee19e401c878f0f221dfc33586430d5a4a9c12b8e5d24f2398c0ff83dd048a05b42a081710b5201fc73f82650c6a2faa953c0c50172048c11e91b31cc5493640381b70dda39bc15c81ad1cb2035405185e50bb208d419d814d03ca01541d68e6704b20e6442e924c8ddb06b437692a7258b03548cc8ea8a54f1bb40518807036e17942ec8235067605340f281ad0372065c06380c500aa4a9c12c82571e6a3d247548ecb25421da434786a5256a4b048d452a78146065c95382b91449452606280b9024608f488ed1b31d49289602a91870e721ac411e8011000e4522376c0a30372065c06280b900aa1bb495382b9223a28948c387390d62048c11e91b31e51461e02a86670d22461a88ec6ed254e0ae405181ad032e031402a80d5019e38148da82911c5e3a94074911d0245289637692a70572028c0cb80c7018a015451287690cf61abc11e8243001e150405685a92567106c8974a258dda4a9c0518807036e17942ec82350676289495a92b31451435686a8242a56706b406380c52565289637680a3100e06dc2f285d9046a0cec3138a24a54f028c40381b70bca176411a833b035a06e40cb80b900aa189c90b8eaf1eea0354030865f0cc619943c7877f0ed21a2435192b5023e049460c80e709ca4a9a961c5b91d7d4b063138c1906de2f72376c0c501661bb492852b58d4a1a3c0cb80b900aa189c08f812501ce1384953c16d02e2073a376c1ad04ae4ae405181b9032e031c06280b900aa0e4c95382b9256a4b047638ee3243e0a4413d82f31c1207e42d2806d0dda3b9c31a837ea58306e493c8f290b7e49e40cb80c70166031417d85a5052e3cb4707841b0c6a01b495fc0ad06fe19ec95ec7690dd54aee75292791d414ae605980c501aa033c7508e05052e4ade2df82faa56b0ae4051814d03ca06b40dc8197018e031402a92a10ed21a3c35286eb06fe46a475e92b38c6a4abe44f8ebea353065c05c80550c4e46a2953c0a3029a07940d681b9036e065c06380c5017201543138eaf1da6035493c8f1725421da434786a52353047c0e680e7254d028e0a681e5035a06e40db8197018e031405c80550c4e4abc18e80a31d5e3dd412c8257047208ec06a8f351da649e478b80710b7e) (ReplayFast.packedGroup 6 0x176419d82630386028c06380c50c56178460a81e51d163a1414b81910dda0bcc2d28e9d23b215446178581185930560cb80d50572289412b81c3018e031402a862700de03b492e871b0d1e1a340b887690efe1bb433d86e9075a0bcc056837b0b4a0d440ab91a9182a160c60b4e3782ee070c08e80a30382098c06a8197018a01547438ef701da4974940871b0d1a382c0b881730efe38dc374913125063bac15a837786a20dea0bbc1c3023a028c0e08f691d0e3bdc0bb8376a50709f402a829105263bbc76182af04b600f417180610da747943684377a502382c0518e8704c603540cb80c5017201540e682d70d4a0ddc1a887691dd61b4c13d82770522082c13e8eef1d86096c171528181463a1c037826301aa065c06280b900aa05d40e682d70d4a0d443b48eeb0ce209dc13e803900fd0b5e076806f242e0572131c39304c60c641c482d71ed30c7491480a31d2203b403780d5018e02e402a86271ed2018c32f878f0c7e005c1d883f725023dba7b4c03f1ed14a060518e9100de035402a80630cbe1e3c31f8017076a3da2914c0c5017207e40ff9228a42f189c34c86970efe1e4434686a1024245ae0e784830a1a140216bc39304c60c641c480d50386028c0cb80550c563a1c77b806f01da0da41b982d702e2063c0ae81150d321a5c6328f070efe1e4434686a1024212840e742d781463a1c05980b9133a05cc0ba81cb1c6e382c646804b08620252131c39301aa028c0cb80b3018a015413186ed1d0e01bc92e86890d1e1e3c3b4866b0cbe19ec8b580ad05ae3b0c01e806104b63bbc77982f9251a09f490b8e0a85af035405980b900aa0b5c03080370072382c92c80931dde0a4c8c242d781463a1c037839301aa02cc06282d71dde496417c8e0b04fa461e01c9216a2d747bc78581bf1dee0e649458eee8ddb028c0cb80b3018a46ac37692511d15090606a80a3032e031c062805504ae07ec512918705761ce474e86b104811bb60cb91ab0dda035402a806f24ba1a24347878f0ed2197c33d86af22d6384c1b5803904ae01828d5c0d504b20ab4512516b80aa065c92e868f0ed21abc344878f0cbe19ac37680d5018e03148b591ab144a018415d8007007a46a4120c24124c315042d451ab81aa02cc062805504ae0be417f827d24c246ac15d85b92351498603780c5017207e4003827b1c1e485e0ba807ea35719ec0378197015a1abc06380c50c4e09142a085a9235216442cb8d7f1946055c4f451a99e5a49e4773516b80aa065c92e868f0ed21b0c357867b00de035406380b3018a07fc15980ad048a150417c85a904fa09bc13692a10b220d440df8f768ddb03540cb80b3018a0154376806f24ba1a24347878f0ed2197c33d86af0d8645ac12c825706d60a4417c82ff24be09f476381ff056616e413780ad048a1644773436b832e031c0628ecb03fe0acc0568245233e15042d48f4c84c70e4c0e180a30c56064413186ed00de18ac0e180a3032201540cb86ed24ba1a243c7865f0d1e1da4357916b04ae0964346877f0d3203b40b880c506d6057c0ae84b523523b2c7a48261037e49fa8d4c0c50522497c7718ec7037e4a74769516b81aa065c06380c500aa289403082ad05660aec003803d1d96090414885410b523cb2376c0d50146065c06286ed144a0ab41598e8b05223a22376c0a3018a096412b86ec86d705c406a80a3032e0154313836b0ed21a3c352925d024a073c241850d0a023a542478e9a86d70354332836b06e11bb69308e8a86d71abc31581c3014606443e6803d000e031476e86ed04b20daa376c0d5032e031c0628055144a090415c82bb0a823dbc2d487ca86e30154031436ba4be3d02131c62b0386028c0c8817101aa04740cb80551d0e01bc076925d0d1e1a343b4877f0cf61a640ae815f04c61f34781426380de065c2f285d9096a3c2c0df833b1dee2fe41b583e10159028e0cb80c7018a02e431385e50bb2201c0db81b9035a028c376837104c60cec9418ef71e163a8c96692c71dd6487c13d827d005e00cc0b683f702e23c0c039916b07324b0477792b505221da4705867100fd45ae9669283039a1c6c35292810ed238dc33891b500fe382a131d27d25a645ac9528262a2d701c403680731c1e38be3e68f2284c749f41b886ed035a06dc0cb805504c63c5c75280d5235202b433c8e2f0efe00148b551a9a4fa031c06282bd055e3cb48cec89f1e2538be37681ad24fa3a9406a81b71e2e4b4c1b881970166031405c80550c4e19d433c878f0efe19ac34f868d023e46a40738393073205b4789817105f238bc13e807e84c74a8c1b886ed036e065c02a8263000a485c08f82b52339098e95192d306e21bb40db8197018e031405f80b900aa189c131816d005e00c407383f7023e1a3c3b4867b0e0602b415a824d1ede15048d58f6ca54706b406a9199019e4a8c7544263835a098c96281b704c64b540b892d306e21bb40a681e5035a065c02a80ad0cea19e433d8e2f0f1e1dfc3b492710d3e1a34375828304ca04947548f35039e13941c052d5856a0aac79a426382e24b4c0db8197018e031402a8263254638bc05682b5056e4b2e44f8f769c5f0dc437681ad032e015431386750cf219ec3c7877f0ed21a7c346811f024a03a471792b52352073c2728353190138be70291b51c5d4a8e0a681e5035a)) (q (ReplayFast.packedGroup 6 0x9a48ad8f77235a492406b911ca35b031c062889ea2b7028c748806f245204740cb80c500aa189c15d841b19d649248ad823f0d621ce433e8705015a46b40678f6f1c3212d41488cd923a3159c78b4ceb8576015406b80ad0cea19e43c7877f0d9a1ab4174823f0b5615fc2a08cea84d3028c748806f2452065c05980c5017201540ed83a52492035c156911d1eee106c89d827d04ee3c5c134827f1c324744769511d855a031c06285a90b4a15042d5823f1ed3437c174469d818a047400192631d32098c03580a3018e478c741869d1ed2447415682b305763aa47528ebf128a0bcc2d2511d81463a0c0378197018e031405c80551d5a0e7c75480d723ea3afc2d485a50a8216ac17486d10efe1ab411f91af223947d6754841b24261904752469d81463a0c03781970166031402a825904ae3ab475492bb24aa0e7c8fa42638006047405180c504c6498c34e8e9123c63a0a931c1b3037e3aba34ec06f04c60e4c0358003023a065c05980c500aa3a6434e825904ae45948f183891d524aec8fac31905fe4ae415992c30836465a8b2d2b11e691a76062811d0006098c74c839300d6031c7b48f390d3a0ab415d92cb24911a7691480ed00aa459411f86b10e721c148d68f6f096a1a728d6c0c70172189c1fb8f6d0762123c20b83d6a2cb031c06285410b523ddc8adc5451ed91a7603781970d3a45661af815e8efb1e4c3be85cc9e7348a40cb805522b23ce411e5159818e031415682bb25963cd27b4c06b0006047406380c523c60e2418c8f45055a0aec9578ea89e8b01540cb91491e731ac439c869124b93a667ba91e31d79098e1c9806b0006047405185e50bb20d9c18e833b04c60dac3578c151c6d394603782b9018a02e402a835102ae3ca413d8277052207e413e8e25047a033c01c807f24c61ac271bca291c2f0dbc5104c158166031412c92511e911abe037831d0572065c05980c500aa06cc92e868f0ed21abc361914904b2095c75492bb05f207fc1a88bf184fa09b2376c77f0b131a3492e436b9d3606cc7414263863a4b0408e85d90bc6137c131836b06de13ac24f8bda86d7028c1b584871d310dae26f811d0bb2178c24c8c1084c70d9c08e80a309be070496081e106de055c0ec898483c32fac27181e117bd01ae001811d0146031c06280b90c4e17942ec85e31d0e3a8c8f181b306763bdc785806b02ee12d478183f71dfe127c019848f04f63bac1a88bdb06e631ca0bbc62725820da41b98c8080d7000c75181b31e1647bc062811d23c63bdc2f285d90676028c743806f032e031c05c80550c4e01ac78785a50b5605dc775827b04ee00cc13e83f71e0612d412082f31dde035c1578a4c8483189c5f88cdd06f230ea0bbc0031d4606cc78580c5023a478c77b80a31d0e189c2ec85e306a205dc6248c3b09d6127c61c4177818a04740018ea323c63bdc15a80c700d63c3c2d285ab03663c2c8f781db02ee3bbc1d28ef282ef028c743806f032e02cc05c805501ae293413e828304fe382c8e88ec280d7000c75181b31e16031408e91e31dee028c743863500d63bac1a881df189101ae0018ea303663c2c062811d23c63bdc31a82bd23de028c743806f032e031c05c80550c4e09ec13b8033041609f41fb8ec31e0612d466e8ef3074a3bbc06b92d08007098c0bb8003048201ac18c92551de501ae120826302ee000c0df8f0b23de47d403580a31d0e03540cb80c7018a015492e871b0d1e05d43b48e0b0cf60a440568eeb056e227c787424182ee098c00181c3023a3bbc8d687cf22c9000e0df80d50146065c06380b900aa189c120836b0b121a8c352877f0ed2191c331868d0cf6000c0308259047208dc7458f4900de03b4056801708260ec4949400381aa065c06380550006001401c81210dda096411c8f49015a123c20991f11e811bb606a867180aa01a22c4c36b048203540cb8055039a05c433886890d1e1e3c3b4865f0d9a19ec35786ed00c200dc0018007007200fc79c8197018e02cc06280b9055a0b8c17480ad047e09f42d585890126169471346ed81aa028c0cb805504b208e4745806f015a467c3e78f4c8ce3065c06a81d506d606fc33882591e92143c7a24671832e03540e681d506d606fc0518055182a03b437681210da219c43bf866300c200fc7c04c159d36143c74c46ed82e206fc0cb80ed02e605d409086711e92389472882ad05c609f489846718c4e13842728a7286d7090418c81bf01aa028c0cb805524aa3a3c7b080ed06d63b3c60b865f0f1e1a248ad812086d7028c747806f01aa065c06380b900aa49e493d8f15039a456415986a5015a1da420984170ce248447ad4241837e03540518197018e031402a91ab06d607941208e8b1d0a49e474492a10ed21a9474781cd073e05c4376436b832e46ac06a805500de03b492e871b0d121a3c0b881750f1e1da4376865f0cf61abc60b836b073e305260bc05504ae00f40304c159c2e4964767417784c60354051819700aa05dc71b91ab182a3a4479a80ed24ba1c6c344817102ea1e3c70c865f00c6496401e8ed2982b065c0bb8e372356098c06a81c3018a02e402a82b9144a095c60a8277182e03b492e871b0d1a05c40ba877f0dda1ba41d6837b06a2383c92c8ec6982f028c06280b3256e3a2a60ace37032e05dc06a82b9144a095c8d5811d0bca) (q (ReplayFast.packedGroup 6 0x33aa348c41b03c6028c0cb80c701720154313869103ca3a1c42e91530a0a02b41fb867923b23a541d8877f14431c041e8485d8146065c06280b900aa09ec148927903f23804742806d04ae475c18046918836078c00181af032e015403780ad0cea1e3c32f82690d223a8c60b92ba8d23106c0f1819700aa01bc05686790efe1c0413485970cea1e3c32f866b000606bc0dd80a3018a02e4348885d17f218d451084b51e4609dc148827d230e38825fcc06f018a02e478b8277052209f48c38e189443078c00181af1e3e028c062862b0c4e0a4493c819113a605d460b8e0890bb18ac3138ef71e063bac31a84b505220644705817513a51a4620d81e3032e015403780ad0cf21dfc38082690b2e000c0dd86270bc217642a886911dee3c0c387c635096a1abe1a48c808d23106c0cb805500de02b433c877f0d5a19d43c7866b018a02e42a2867304f609dc148927903f209f411f8257230e3822339c6271e2e3c8c31a84b51af5165e06380c50172015431383f700660ec413d8eeb0b0a3c7a134c41b03c6065c02a806f015a19ec3b486eb0cf21dfc38086750f1e19ac00181af0376031c05c862704d20fcc1fb83f907621f342cb86910ce638740ba92108d2301bc77d8e0b007e05d4040467380aa16122cbc0551d463adc2c2c54507a109a60cb862703c216141348f6e8b0b18d41a8839706f9078631381e11d5d098e2b38c7a83c7000c0d781bb00d6028c062862701aa035c0678e831d5e3af475f8ea91c0a0a443e68ea503c33ae41a88567096a31ea001c06b0006028c0cb80c50172015472a8e611cfa01bc0f092a904c6398c13d820b1cba095c2c28e7f0576078c18080d7019e4aac73345858006028c72a806b1cfa02e406380c504c6398c13d8e610416397412b92a903c201bc0cb80550b5216942a0859706020ab42c24301a28e08fa131c00300d639f49548e6103c2028c72a806f032e031c06280550566098c73f85a90b4a1504180823f0d621ce433e80ad0b2f035c2c2c5bb1ccd0c0612c91ad1ccd098e0018e61056601ac73e92a90146395431382631cee09a625a8567069a31ea131c1e1014639540378197018e02e402a862707ee39d41d885451ce200fc1e886ff0e021e443bf86430cf2005c05680eb01aa38ac72c813f1cd501ae00180a30bca17640df81bd067639bc72a8e6100d6096412b8e671cba49e47318351235a39fc131823b17d6163c5f24263800606f4730806b04b2399c8d680a31caa06fc73782571cba49e473183510602098c1348c9c860317842ec8551192d09a60de80031cc201ac12c8e67235a39fc0518e55037e39bc12b8e5d24f2398c1a882630b0216fc64c42638bc217642a8406b800606f473081bf1cde06cc72c85e50bb20cec06380c500d60e645fc81771cce457c0f080a31caa01bc15c80d5032e031c02a82630d621ce433e8667015a0f8420c870f1ced098e15c823d06d20dcc51f406b800606f473081e1037e39bc15c80c7018a0154035823f0a8216a473f81e38a8a39d20f0c0c5017207e40ff827b1cc501ae02a8003037a06fc73780a31caa39840d98e5901aa01ac03782b90bca176419d8197018e031435886ab0e721e3c33e86cd03c249241d682e9245e16ac2c285a51cfd07860de80030366396406a80a31caa01bc73081bf1cde0ae40cb80550d621ce433e80ad0d5a1dfc37486c10ce6031c06281e11cc607fc1a8837d04e6164c8af41e1814606f472a806f0366396406a80c5017209dc148827d230e37f2035c06f0572065c06380c50172189c95386b10d561ab439c878f0efe19f436686e9015a0dec1a88e6304f609dc019827d07ee0b8c73b8e67082a457a001c197018a01542f285d9023a000c035826304d20d9c15c831d06760c042cb885d1ca2033c0f081b30d5e452470286ad05221dfc75286e906ed078618e8367023a028c0e08a2101da0c7415c80c7018a02e402a81e106a2049c121823d0a8207e40fd85a904f63b2c7638f2d1c1e18d492c81db17f9049e0cb86270d621ab439c877f0d221ba4093837f09ca13ac12081e3182539460cb831d05720c045124c1588323ada510c367014607047b08f49074a09047288bd490bb000c035826304d20c7408e85e50bb20d9c19d83010b2e0ae402a82d501ae217460a86af14423e92357c31d0602165c1b381b3075a1aba510c06f05723a64794835114413a660cb80c7018a02e4313827b04ee00cc13e83f7227610547cb4c1580aa0ae418e830101ae21742cb806f0146065c06280b91e8a078460a863508364afa60ad143252a25ce13e827690bb031c06285a90b4a15042d5869d9ed2090a2cbc2b90146065c06380c501720dac91686ab0d5a1e3c3bf86cd0dd20dfc31a8e9d0b4a16ac8d68e8b01ae0ba2180c31d0572028c0cb80c700aa096412b85971d060dac7478e8b1d0a0e9493c830110ba4a64744459784ae096418e82b9032e031c062805500de1a7475492b9257607fc1a88beb06f61ba4375877f0ed21ab42cb824524c23afa34ec25704b20c740d9869d182a3d841d28f488d3b03140f083511d961a741d2824117fa055c271897303ba2fca34ecf1524f23b3a0f0c62703c22f72134c06b00061a74757826904b23d4479a83a522c909a6051869d1d22000c757806b2452047406292631d32098c02a8f391ea2) (ReplayFast.packedGroup 6 0xc1ee836a893b01548df436b8aa6028c001927d22a6065c02a800d18260dac9318eaf1d223ddc78b8f75035e1bb473780ad01da19dc1298791096a1a5c1a6816286d7162c001927d001a304c2a980a322a6065c02a8bf90dda02b41b586791d063a941d6877f06a2312462187010ace28021b5c1b30aa6000c006927d1826162c5fc80a322a6065c02a80ad0cea19ec3c787690d9a1bac24e863506d63ca41a8837b06322bc45258ee2893b028c001927d22a60034609819700aa02b433d87690dd6162c1bf831906fa19d43c7865f035e154c5fc849d249a305601e825b00c11276051800324fa454c0cb835103ca0994578849d23112fe6051800324fa454c0cb80551d7e3cb494a81b31f4a44bc05686750cf61e3c3b486cd0dd60dec8948a4b84b609fc171458b80aa028c0018553001a49f460983950b15280637680c70172015431386350b1e292c0d98eb907ee280475b4a4b818e02e402a86271f2e0fdc7c68a0187620f42376cc15083610640d98f8c8b1749f48a9819724c63abc7488f75035e01ac73780ad01da19dc3c8869704a612d48ac4253832e01ac05686790efe1c0412983191eda123c8fe4589800649f478b80a322a6031c05c80550c4e00f40fe801704de0ec42b392308aa7000c93e80c7018a02e431386290386154c2d2800d075a304c5fc8a4b0b120e641708f771e2e3d442c5803304120fdc1508f6f0ace28022c5c00301463a4493e9153032e031405f805504960c641958f6d1cde10648cb45898aa6000c06380c50b4a00340e183ad17f2292c93e8c13014618a42c4858b1d3a3cb473882a10412000c93e80a3252a3a740cb80c5017e01541258f6506320cac1bd8e7f0dda1ba22c5c0a3000649f48a98197018e031405f80b900aa189c2c5913b04b63364125924d245e00cc1048567252d3366051800324fa454c0cb80550b1602b433d87690dd619d43c7869f0c4e0c641bf837b0b0211ec66c815703991626051800324fa454c0cb80551d223ddc2c580ad0b1244ea2c5c5830b1633d2525c0c7018a169416e82db19d6292c7bb4ceb85b60b7451582db05ba031c06285a50146000c93e8a4b25292fe60e18003018e03142a985a5001a0eb493e80a30c4e2fe46758cf719b6311467882651e5a3a2478b863502b6055c1bc8f29037a1c6c7314ceba4fa0e6416c91951e2d2fe6001927d018e03142a985a5001a304c0e183ad0146065c02a862b0c5233ac1cc8bf91d2201f40ba819105462542675d153149a33dc6228cf10b264a547bb4bf9818e0e647bb8bf9082a10649114bf98732028c748800324fa454c0cb8055227202b42c4c25b0cf23b4c675877f15e239bc346831924b9154e0e180a3000649f48a98197018a02fc02a86290b562fe4728800d075a304c2a9827d05420a8c10487cd04960c6456e80ad149a19e41cc877f1d2216243314adda31a3e442088f9a8cc73dd40de8e6e8aa716ac051800324fa454c0cb80550cc63ce42a980391c660a0c56e8e9102ea49c256ec3991ce22b745268ae10b263a72719c62b0386028c03e8191037a000c93e819700aa3a2478b8e6302ea0e6407682d70e360de44d9466380aa00f412d80610cc61dfc36882e5259209fc78b4553800649f405181970166015479c81bd0aa639747698e851c1238cc763835105ad154e00180c5017e154a79cc0c5017e154c7714efb8cea02b274cc7cd1edd39c61cc835115752fe600192a509be16ac0e180a3000649f48a98197018a02fc02a8e51001a070460980ad0cf61da43758bf904b633ac1cc8a4d04fa154c7738e851d8e18d41a8837c8aa708241268553045933ae6758ed297f302b433a878f0d9a49f45fc92c90412092c1958f509ca30f740014ceb9ea20cac5784c13a5aa0abc78b4bf9815a44e433a878f0d9a4b2478b827f1da521768a98e8903fe0c02348c0d70b763aa2134d15d0ce9000e06380c521ae000a035c4171ed9000e00181bb00d6078e0f182bb057a3bda0f1cf0f05723dda035c1e3000606bc0dd806b0146065c06280b900aa09a47878e9d1d7e3ddc7d2912f00de02b433a878f0cbe1a44796827b0416305c773469181463a74037819700aa44bc05686770f221afc34b80c7016602e4313835103fe09b413e913302ba058400284b51f360fcc1fc91cb0b2f1f34713426983c6000c0dd806b014609a47858f751d36165c79483510d2210647c646918b2e3ca40ff80a31d3601bc0cb80c70172015431380ad0cee19e43c8877f0d7e1c0413985671f2e0fdc7c683b10b09165e0518e9b00de065c06380c501720154313827b006607e410583f71dc63e5c12b8415060215147c6426983c6000c0d781bb032e0154313841b0d220eb4134885d00de02b433c877f0e02165c5fc8ea31dee3c0c777863518252fe60628ceb17f2096412b8eca99d706ec0d783ad018a02e431381f903f648a413d8ecb0c6a3a947918c13873212d466e4bf98836065c02a806f015a19e43bf86ad037606bc1d68301047a151418c8f6d0c6a304c5fc8eb9096a05da609c63517f20e64466817697f301bc20d862719ba33ac466c4b51e81217600181bb035e0eb420d80a3032e031405c8e871d223a0c7458e890c6a09641cc827b119a07e46754269800606ec0d78691075a106c051819700e209a47438e911d063a2c0ff82590732))))) (q (q (q (ReplayFast.packedGroup 6 0x39f425a8e76940349f478f83510c4e3e447c684b50c6a3e1c1c083f70632280217cc1c105f21bb60de81bf02a6028c001927d22a6065c02a8eb71cea1bb4076921695e31c3c15a8f6c8e1f49f478f46ed9cea3c7c7b680ed24e50be617c8e510e1e1bb475f470f82a6031c331c1751f2210548f88f868b131dfc32342f9838206fc001927d1ca20be41eecf45227d0be60ab815306d6028c001927d22a6065c02a80ad0cee1e4435f81cb05af05c475b817302ea392470e925922622fc476c41cb800649f40a98f1e8383072c1b580030146070489681531ead072e001836b02a6094c93e8f1f0146454c0cb805503763db41a882b5015a072c33b87910d2e1afc728815d002209b413e8f8d0146000c93e9153032e0154056867b0ed21bac0a9836b016603147c8863505f20df2129c0c7018a227c9598f8c8397000c93e81531e3e06ec7b682b50146454c0cb8055015a19ec3b486eb1ca23e347b682b506a23e4431a837d1d6e18ac0e5851b1919054e051800324fa454c0cb80551ca233640a98e9d1d12447415b80ac82a71c3c728800324fa189c1ee815305ae31ec2c481bf1e2e3ddc12986538ace3dba2c4c62707ba054c16b8c7b190244f4728836b0146070405285810b7e31f216bc3dd02a644f4387819700aa162432981bf24c60b5c737465387ba44f466c8e510146000c93e9153032e01540e080a50ca602b415b8f3901da398a329c58907ba194a2c4c3dd227a336472881550b1206fc79c8e6a87bb44f43878e51000649f431385d90bc6070c0d881b315e23c5c7bb82531cde127c2478f6f0ace12d46a4415382a644f43878cd91ca2028c001927d22a6065c02a866307ba02b48ad86270bb2178c24f81c11da602921eed13d0e1e0dac051800324fa454c0cb86770f221a5c0af80ed07ba39ba331c153227a1c3c66c8e510146000c93e9153032e01540ad8663015a3ce48adc1bf227f3c5c15b8f769e73000c93e80a3032e031c05c80550c4e070405282b71cc63ca424784b51e723c8c34783f70ed20ec438183ce8cc71c3c0cb86270cea19e43c7877f0d3e1a3432984df037e498c331916b1e71194e33c877f0d1a19d43c7869f227a0dac00180a3032e01540e0912d1d5a44fc0e6865324b944fe89e8cd90006031c06280bf0172189c73e84b51c6639da89ec70f19b23944051800324fa454c0cb8055023a06ec3318f171eee0adc05686770f221c2c129913d1edd094e051800324fa454c66c819700aa1c3c7288f771e2e0adc05680c7018a02fc05c86271c65054e3878e510146000c93e915300aa189c2ec85e302ae054c89f81c3035e06c40d98af11cde127c78b8f77091e0adc6a4856704a544fe2c481bf1ca2162405281bb000649f431385d90bc6127c7358ed3856e398c794848f1a9216546a64e6b8b1206ec1b58003225a3364051927d22a6065c02a80ad0cf21dfc3468e6b1e72123c7b0458982e21c3c66c8e5106d6028c001927d22a6065c02a8f171eee3abc15b817302ea02b47218e190cee496489887911da609f432186bf0b1144a68a98627225232040b180ed248544a694a83511cc63ca431a848f09e5447666c8e510006031c06280bf0172189c8a48e339c660fda7a8c3f907e52fc60fe8bf09e7301540904ec781de046a387c0a3000649f48a98cd9032e01547288f45015a19ec3b487370cf21dfc34686750f1e1a7c3138f39229244fc7968f231ea23a948948ec7223a1c3c7944ec7876e19dc3c8870b0c8619d43c786f50cbe33641b580a3000649f48a980b3017201540b8817324b238e4763804b007a025478d83f907c60f2c03281550432005a89fce511e724524051800324fa454c66c819700aa3d1405686770f221afc1a8913f04da09f48ad513f9ca23ce48a483510146000c93e915319b2065c02a8f45015a19ec3b486eb06d602cc06280bf03f249f47a2824b063216fc89f837aa2b70dac05980c5256d0be61c982f8a2b3178c26f85d9093e189c6408c73096a123c73b5149800649f4051914783ca450e2828e9ca267388471384b5225f159c1f4511d8146000c93e8e89032e015488e5129800649f475280a31d12065c02a862b1c1e06440ba8f691e5244760de8e6324ba0b5c1b481cc9ed3189c31a84b513a53d460cb81af0366398c794848f0c6a12d42794f45856a4b3a79cccd91ca2028c001927d22a6065c06380c5017e02e402a862707ee3d1479682bd1e713d1666c80a3000649f48a98197018a02fc02a82b51e7302b4719c6790efe1c041d8803300aa4ab41e84cf59d2600fc0314ceb8632092a66cce51000649f4051819700aa106420b8add1d3a3cb40528fa50f9a3ddc0d981bd1c4e0d4475f8e7f02ea0b5a5fcc3f71e452bc69318f7503623af22c5d12d1ec10f768968e6a86d7000c1b5858b1e6a0f74006458b80060dac2c5919f07ba3d322c5c36b0b163cf2525c56704e609c4008836502b9162e051800324fa454c1b58f13056a065c02a80ad0cf61da437586790efe1a34051836b1d16000c93e8f1306a2065c06380c5017e02e402a862907ba3d342c58ea914963d240de8e6701da047c16b831902e205cc0ba8e3d1c262bc41509130949749f478982b506a2189c31a8c81070212d418c8f4107ee2806019824a8b1717642f181af0366399c24f8f490aa7123c31a8c7286d7) (ReplayFast.packedGroup 6 0x3c0a129c67b0ed21bac7c38f9b056e06941a8863506fa094c1c98e991e820e641348eb89d3302dc9284e6b9f3617842ec8e6a838301ac25a8f9b2566069403781c101ae033c7a082911c4139c67818f411cdf09643204e6b8aa2478464e4e51856e000c7818e511ede0e441c6831917e1394678181ff056e069403783510c6a3926136835d06f9070602a807903812fc602a812304b23d6c1cf8f408d9f3ae4276cbf104d304f47ad41c1a4a609ec781820b05763b740568257007a09a2035c06f0006015403584ed0d9e054c7948f81007e1f3471280cf03820aa416282cf1e923c2c14181ff04b209b403291e50d81070603d84250c4e0fdc01481c10b491b3e276806b00de01547cb84210f920aa416282cf05a20b2c7a48f0b1eea3ca406b81ff04b2068c72483e10d9e328a724c42100aa38be57883009c27096417490df024533661cf8f6097f30cbc92e8bf089db01bc31381a5096a1f2405d80c905520b1416884ed1eda3dbc79a83f701ae0ec45108af18a82194e2db859e89db1f2416582cf058a0aa406480bb096a0694035806f0c4e194c3e683f707621a4446685b700aa167c2a08a211dfe3cf412c84ec9443015420b91c30d31233606b80cf1c251a6602a8a208d230694037805504923c4c78f8eeb019e00e420b8259226d194e16582cf058a0aa406480551e463d0478180d704b216dc276c1ff0b3e150411f83010d5a13b43bf8ca70d821ba413682dd06f9154e12c830084c7189c131443b80060e4418c8f410a9e0aac8a68f0284cf45b47a0426380f60fdc01481c082b701e413d802702b507867a08f2306ce18a407180df1d720eb471082a3050639c20e0c62700f6098c1f9415b8c5201e413b827b0196082c0e040a3800a018a035c15702b6099c03580a301820b440f08f74814739f400180a31eea0e441c6831907261c6c75e91571ec1028e1a881e11e52009c011827a80d7055c0ac806f00aa028c3e482a9058a0b44165836b1e2e01ac79a80cf00720a0c8e4807e85af00a406540a3896a189c1a880a3004e008c01480c1018609ec5fc426780ba099c0f08f7505a247ac7b041e1800618a41a88f2900f20b2c13b827b041610840f0426780ba028c13387cf1ed9099e02e80a3096a056c0ab815900de0154313841705ae10843e7836b1ede033c01c807b07e60fdc1fc83b1010219bc336877f0f22191c33b801704ce02b216bc05d0006189c210809d1e463c5c03d83f305a21694131c43b0195028e25a835101463c7c0a98f8683c3169406585bb0383037c153415380f20b2c13d80330c4e10941fb40a386a212d40ab815900de000c02a8627082e028c0718421013a3c8c124807b07e6033c01c80cb07f2020415491c88147105c25a806f00aa189c210809d1e463a94124807b07e6035401c83f923960aa4157919c813b108416590d68007031406380a302a6035c06780031d1638043e6889f2291000e0a980cf01ae031c0628627038206c40d9809d23e2078417c855300063dd47cb8fa506a2098a001c55303c2054c06780c7013a47c40e081b10c4e1a4463d8c81000618d4329400383c2189c34880c5018e054c06b809d05f207040d78e7f0006319c2438fa28007065c051800324fa454c0f081c1035e06c42a980c5018e054c06b809d05f20b5c34c877f0d1a39fc07680550e1f120c09046918aa60314063815301ae027417c81e1019e47c40e081b3036206bc31385d90bc60d447378f771ede159c24c91e91ee5154e001809d0e1d0be62d285bb1e7907860a980cf018e02748f881c1036606c40d780d7000649f406285d90bc63db478f82f906a207847c885531f2e18d424c8f95090e31ca2a9c09d038206cc25a8f8c83c307842d2409d838206cc0d881af02a6033c001927d0c4e17642f1849f1ca20274331869106a231ec6338c810dda159c31a82530aa639f2376cfa5091e39fa348c5e30bb2127c3138f751cde3ddc70c848f0f9a194c6a446638bc6176424f86271e2e398c7948f2d091e18d46a6409d9ca2178c0e081b30bb206bc24f81b102a6033c06b800324fa092417c836b06a2154c12984b5013a3d222a9c5970aa6193e3e68e2484a73e6c7cb863522b10276001927d02a6033c0e081b3049206c41b58351035e0be40768e51013a028c8a980c5076e12d47d28e250ace094c771925903b6497a1b5cf751c3212d474c42f997e21f346fe42499e52383c25a8e2e83c316ec7098f490f9a23320e0c15301ae03540018ea9038244b475641c182a603540678e050f9a3ae40e083b51d6507060a980d5019e38143e68eb9000649f475281c11d7e159c06b8ea9013a028c8a98eaf03c20d4475e81bd1cb203b41298ea104120a5c124425380aa00f40fe864f04e507060a980d5018e031434885a482a7028c0a98e9502a60dac051800324fa454c0cb805505f207040d781b103662bc412980ad0cee1e4434b866285af39fc16b8f768cc739d478f8f6d05af03b40e5c35102c507060e086ed1ca2054c06381cb0cc63ada0e5c1cb0006054c0e081bf15e20dac051927d22a6065c02a80ad0cee1e4435f82d69403002403142d79eda0d4416b467f8cfe02b217cc15306d6028c001927d22a6065c06380c5017e02e402a82f9036206cc7b68af104a602b433d87690dd63944500427186a2159c1b2827097e3)) (q (ReplayFast.packedGroup 6 0xafc16b427180d607047d28f9704e2035406b80cf1d7a3d24712916d1eea0a44794856706a20e5416085bf21a23d821cacf0b1f4a17842ec8f8d0aa20b762a28c9685230afc148427180d607047d28f97082a09c47ba82731e52159c16e836b9e16162c00642dd80d607047d282731e5201bc0a682d31e920964545864109de28e2169c003058633641c6427380de000c02a807924a60b244a28f0b04f60e441c6827d057607e4105831907263b8c12b823d0d621aac39c878f0cfa1b3405682e303323d248b68ebc84e301ac0e08fa5082a01bc02a81a3057a02b433b87910d2e1afc169927d1e52159c1a8827104e600440ae42d380d607047d2841500de068c02a82bd015a19dc3c886bf1e160b4c794856706a207fc13942d383823c2c0358fa5082a01bc0d18055057a02b41698f4904b20b747c685e10bb215142a8834923890b7615e80ad0cea1e3c366839505d10b4e03c86770f22190c33a878f0cd607040378055057e0a4413b827b1c4a09f40fc8039045f13b403f83db03c3055400b41c180d6000c0e081e1045e0b7416980cf06d60b3416b800c85a7078403581c1045e0b7412482b700f64acc0d2806f00aa189c05686750f1e19ac2c2800d1e6a0b4c1b542638506098a2c2c1c1045e0e06001837d85820b5a16ec1a500de0d4434882c117e201ec313869101920fdc1d8803305820ad413092b300aa18a405685850cf219ec33e86350efe1da439c87010dd61dac1c0837d0f9a0a8c56786cf0b3a1a6416e8f3c8d9f0c6402f8541049d1a6602a83d08d23017c313807b000610741f98597886a032a2c2d2b3056a015405686750f1e19ac7a6807b0c4e165c169c283083a098e7a884ec845f07840e0806b04c608bc16980cf06d60b0c5f842d380d607040f08263045e092403d862701920fdc1d882a9256606940378055015a19e43bf870105a60b0c4a38a210a8a10e2169c06b049201547b685851ded08be03d862701920fdc1d882a90bb217842a8826125660694037805506ce0d44169822f015a033c8f885970c6a32742a291dc845f0aa42ec85e10aa206941178635193a328c2bf85bf194d08be33d87690dd619e43bf87010bb217842a892b300aa3c3c7c8822f09d60f3a131c1c10006098c16b8bf084c7078403586cf04920adc2ec81c10bc2154495981a500de015405686790efe1a444a3826304921a642a2834d19391a6677b8439a48a3bca131c07b0006189c271841d04c60fcc1fb80290762032c34c84390b1e161c6c8494784923db477f8e6f1e791a4634881c085af01ec31382d68d9f01ac2ec81c10bc215440f081a500de000c1a886cf0c6a3274651857f194e098e20e82628d9f1b3c06785968d9f0ad49598055015a19d43c7865f116a1a46313807b00060b5e20e80e504a70b5c1fb422f993a0e0411d8a3e83c3070403592b3034a01bc00185d90bc60784124822f24fa3c7c78b82cd07220e34006838b06320cbc1c9916d1cc6127c75280ed091e1c6c8fe815718da1654639422f80d6078412492b3034a01bc117825305520b2415f8f6d1dee3cd42a280d704b21272129c22f0382189c03d86ce849302947bb422f83c2070403592b3034a01bc02a8f2d1dd63c5c15d82490716470c117424980d63cb477582bb03c23c5c1618690845f1a3400183910632251c73191eb1e2907860e0807b00d64acc0d2806f00aa189c31481e101920aa41f983f707f200cc01083b104a649f41608f1b1e2600fc06b8249015a01f433a82a30f1e19ac37a808307963934298822e84a707040f080c90552094c15f8beb17e31f344664beb80d6176431381c10bc2154403d83f32566069403780550bc602b433a878f0cbe22d431a8349194632742bf8ca7086e3234270849518e522d602a8f0f1e9a3e1412c803f00c9094e03582531e5907860e0807b00d64acc0d2806f00aa189c1c581e100be49f478f8f45015a1074719438b80f6000c06680cf049209ec013838a83c301ac1b381e30c4e070403d92b3034a01bc02a80ad0cea1e3c33581e104a61b3e13d80330c9113b601c808284a718d403585d90bc2154478f8eeb0a8a0d2464e41e180f601bc3138f2d04ee09ec13e803304160fd477383f9080e00f40418e26838312d403592b3034a01bc7cd81c103c23c8c1298f6f059a0b0c1338e7084a712d40f08f2303820aa40358f9b25660694037805506a218d412982c11e82035c056867b0ed21bac1ca837c84a701ac25a8f9b0c6a0784791835103820aa495981a500de01547818253015a035475c86cf063a13b2367c3670bca17645f58269867604f41994253896a3c0c0ff863506a2069403786770cf61e443b486bf0dd639220f0c1c1055202ec03584b51f364acc0d2806f00aa0b2492982bf1ede3c0c7a0863501ae02b433d87690dd607841c0837d063a0e6436741e1838212d416483491edd070603584b51f364acc0d2806f000601540e08f23056e094c0f08f6f07220c6413380ad0cee19e433d87910efe1da435f868d0d5a1bac5fc8e5084cf035406b82671d71078679183510c6a22d445880cb01ca0782129c06b096a3e6c0e08f23056e4acc0d2806f00aa02dc12980ad01aa035c75c8f410b7e0bfc1d28f5a84a701ac25a8f9b03823c8c15b81a50006015433c877f0d1a1ab41298f6f07220e3418c8bf117f2) (q (ReplayFast.packedGroup 6 0x433c57a4f5b8d3e075257ac5d90bc63bfc75b8f3d0936066457a8f569ea33abc313806b0006280428585e50bb20b0c1c68391073e4452771c06b1402070412492891d5e1ffe12482d100060e3431390cf0ffe0eba757c15103823db234ec0ad232604820acc00300aa0b441c683910b4a16a41c983190b56150479e8eff04b21a720a8c06b0c4e000c500850b09060704037805502a205641398249001a106479a8e990562066405686750cf21e3c3bf865f0e02018c00483ce82b3054450081c100d601bc02a86270bc2176475782490aa2106432086cf0e021dfc33c80ad0332056452590cf1d46151412c8a369d33189c74c4eaf94023acc757841100d6189c00185070382435c05d82d103c23dba759c2a921ad3abe0a8806b0c4e000c500850b090601bc02a8eaf015a19d433c878f0efe197c38083cf076200241db8e5100ca3d0412c8f029d5f070403586270332435c1688e99a19e3aba0a8c62700d6000c500850b038201bc02a85d90bc605441be82c117d63a641248add1da60adc79c80ad1dc63acc7b74f39829a06648c18eaf1e370cbc1c84ee3876e0b0402f84830006015433c877f0e020f5c2a0824d005a3b760728bf89da749f4313850b0bb2178c78b8eb387220cbc24d4e998582227a719c0dd17f1054650081c100d601bc00180552512092420c8e330c821c043bf8679015a06640a88beb1d723abc738c2c305ad2fae31390ce82a3070450092890492106403780031c66015403586410e021dfc33c80ad02a205640cc86fd0f1e19ac0a6862b0c4e0f645f5894700fa00e404083df132e433c0c846418832189c001850b0906015432083b1076e39448f083d49ca3189c724c07b07ed38ce15482b70576078c1c68eeb073e01e40728e09a256032a320c4190c81381675c871b1ced30568e28c988d9f0ac415d8eee838301ac31381c101aa30543674cd9863a31b62b38be4982b01ac0e080d5019e2fc403a80d71496251c1a880cd000628045fc87cd17d52fe602f82c101952fc631390cf1c092fae31385e10bb24a242a890cf1d723afc751856705b9292e31390cf1d51251e31390cf1d4a0a4470246539e5a0a44713449d8d2e1afc4a341c1838201ec313849d00d5070603586530f923e1c03581c10ca61f241a883e1081e292c545d28915b9292e1b386271e7a433c75b83ad144b0e6462147c98c4e000c20785070a1a068c02a841115ba433c3e48eb9058a0b3c7a08f0304b20e6403491fb03a9194e0e082b5034601bc02a80ad0cee1e4434b86bf144a194c4a38f868ca728940358a4b1f2209cc0358a4b03820ad403781a31dfe07fc7c88a8b0ca601542a0830104b23cf2545c2c51496227c7c84a4b884e3e42512c1c1056a01bc0d18055015a19e43bf87010cee1e441a8806b0006189c500850b09060f3c35f869700de004c00a815d14430d941364a01883e01aa4a3c351056a068c0378a4a838301ac0e0869980f6189c24ec4230006141c0f0c43107e5070603581c115ba127415e81a300d601bc02a80ad0cf21dfc38081e124fa3c8c78f8691876e107c320c00300aa189c34841e1893a0af40d1806b0c82078434c806b034601bc77f82bd00aa02b403c86750f1e1b3432f8f3d04b2251c13e82790416305c76c4947857a189c17183990d9f433c75b4699857a01bc0d18055015a19e43bf86ad0cea1e3c32f86991e0647847a08259047e001c030469980de015405686790efe1c040018627076e08bc777858b01921a462858483079d162e03c86750f1e197c02a827b04163054761422f876e015405686790efe1c0400186270b15078603c806f00aa02b415f9279052209dc13d827d03f207841178f868c9f0394065422f8cee1e4432186750f1e19ac03780551db2387401e822e83c301bc02a80ad0cee1e4432186750f1e19ac327803d0cfa3c0c70583b703c119f602a854504ae0c02327c6770f22190c33a878f0cd601bc02a8edd1c120edc01c81e183c201fa320c2bd00de068c02a80ad0cf21dfc3808f231dd63c7c00180550c4e0edc2c5c54507ae120c2c2c41f0a15127603581c11f362b74796807924a63c3c1b381e3034601bc02a80ad0cea19e43c7877f0cbe1c041ed8f4d04b212747c844ef890647f224ec3b700f2000c02a8627079e01942418039007a142c7138ee7019246ea1edc6750f1e197c796807924a63c3c60b91a88383109c0e08273859e47da0e0c1c106d60e2c139439584b20c74512438b84e2027478f4271882209c21b5c2af05723bba139c1c1084e068c0378055015a19e43bf87010d5a09cc78f836b059649821b5c0551dfe3c7c79e8079059609ec12c81f9047d09ce3138003084e142c241805504e20edc1e74271813a3c8a0e0c427251101ae03581c104e23e34139838b07023dd4169918f033246c2169cfa506d60adc20c806f00aa07fc169854507b60c021c0c38b00de068c1c0438b819e193a1c0cfa5056e189c7c6841900f6015405686750f1e19ac1c08f490f9a10741318e2487033e947c68419056e015405686750f1e197c33c877f0e020e047d28f8d08320154785854514020f42139c06b03823e941388f8d083201ec0378f2924a63c2c15d8545071609cc7ba81a307290e2e0e08f2904e2035c1c582bf1e910e5603d92531e163e341ca849d07b709647a443958006) (ReplayFast.packedGroup 6 0x3d3431385e10bb218a42a285511aee31e453682571c3a09842b382651e822bfc3e682a29c3b3c4c1648eca9a931f3c05140698cbe01a2051c1c11e7a070479a81a300de01546a48f4d057a02b433c877f0e0201ac70e927d014538767a688ff083e19026a4c1c11e6a068c04e80a381463c4a5f5c351063a2f7221cc25908712a2e8e68d7691ff17642f085510c4e3cd47778f4d1e9223e631a85451af5028e037805503824b5405686770f221a5c33a878f0cbe0984035927f014523d60378055015a19e43bf86ad0cee1e4434b86750f1e1b3432f806b1dd63c5c12c8eaf00ca150400280070b3e058c11e85ab06d20ba23e5cf49091e399a3dfc6271b0235f42c78d788d9f3cd41768f4c8c9f078c36787ca85f3032405e827b04ee07e413e917c839746141598eee8383000c0e082f903950df66bf8f8c85f3103c16082d71515072e0e082c10006072c0d18f3922da2fac0d241cb83820b0493e805f05aa01ac0a680030c56189c0e5837d22da0e341c8839306320cbc32782f9014a23d407282d7019601d447c81910ace1efc75c81751c4123d60018ea51cc6039407680cb0e3601d40ba8e0e8c9f01bc02a8f1f05a60adc05686790efe1a3470e437d83960704160927d00be0b54035800307ba0be41be824901ca0b5c47a80ca8b2b189c7968f170c6a039447f80ca87bb107c78f82d31eda3e34176c62706a218d464042d388423e420e5c1c1058249f4035806f0006189c0e5836707220c641978595251202941ee80ed05da0b4c2858ed309060adc8fe45958396070400182c107220cbc18c927d00d6108405283dd05da107c16943db87b602b2176c5d90bc6137c24f82ec87bb072c0e0800305820e44197927d00d601bc02a8e6305ae0adc73b80ad18ea0f6e7a8867685db01bc31380ed091e35246a6859523f9072e0e082c124fa01ac037800300aa0bb444f83dd015a19dc3c8870b1d9e072c0378055038249f416082ed113e0f74056805f00d6000c31383db06a2222c32742ed838249f4037805505da10841ee80ad1db2107c7ba4ed98cee1e443858421038249f420f838085db0704160927d00d601bc001805508420f7405686770f221c2c1768ecf9e2e092416b8c751edd0bb60378055015a19dc3c886bf0d2e01ac1ed835105d90f6e03586270d5e0f6a47ac8f51edd0df693e806b0006189c7c8837d1e3e0d4463d86918ace3e1a0e5c6790efe1c0433b87910e161a5c0e0927d00d601bc00180550c4e0e04285848306fa0f3c348801303950e06035806f1f4a3ca41c08c751f2d387692e8e7498eb0edc89742d385a63ca2510c627190231d42728c6691ef123c09046918cf21dfc380927d0d223c8a176c16102c6004451041a5834606947ba41c180060704176840f25120b0c16b8adc85db07041618003071a0e7c895806b0c4e0bb447b80e505ae4a240658f03014a01e447c85671dd523de0e082c300060e341cf8f5705da07041618003071a0e7c895806b0c4e17842ec9289014a15442a288f70c9d0bb60e0916d1c3a107c1764e1d83820b0c001838d073e38747ab4ead80060b0c1c6839f22da3ab270ec421038202941618003071a0e7c779800303820b0c1c88319071a0e7c1c9916d00de015415d8545015a2fc433a82570f1e3ab4767869f24f607325f8d0d501590bb60d281991d7907060e080e500d6000c5f8928905da3db247ac62700f2474447c42ed84923bdc31385e10bb215142a888f511ee35dc63c8d7b0196160415f8d791e2e0bb41328afe97e3070477b806b0c4e17842ec84211eda154412485451aee35ec2c085bf1af1070603580030382103c5f892891aff189c20780030a0e2b740f0c07b03c12fc62078bf125663e9420c8d7e97e3103c94441c1834601bc02a8bf1083e4a240f180ad0cf21dfc38081c10c823bfc5f8841f034601bc02a80032512078c05686790efe1c040e086410cea1e3c34f865f0c4e141c28690cf1d6e073c60b817102ea3b6492c8e1c8383189c001850b090601540e08f909e0f0bcc13b4bf180d6000c3138f0725122fc47858f0f0c6a039464088fd11fe032c1a8928e97e3068c03780551e0e4a240f18bf101593da60ba8f6897e3078c03580030c4e17842ec85511afe3ddc2a288f51aee31e46bd83510c6a16047948bf11af13dde33b87910d7e1a5c0d1806b00de3dda783c42103c62bd40d1806f00aa02b433d87690e6e01ac2f085d90aa23e047858f0f09e713cc2428f069f03068c0378055015a19e43bf86ad019202f403586271f02151463c8d7b06a20de431a8f29236609127c0c1a300de015405686770f221afc34b806b1eef0f6c1a881ff144205827b0c6ff1ea31e443854ee380f60fca051c0a302c535fe31385e10bb23e347c885510c6a35ec6408d7f11fa15fc1a88d811e3e2fc615f8bf09d5f015405686750f1e197c032800706012fc603c827705ea032a357c6350d5d13ce31a84f295eb01ac3138f8d1dfe3e4431a8c8106a23c7c93c8ed904ae29ca500ceeb0522382a0e0c3cf07aa0ec41db8e5123c23e6a0a8ce1905223c5a035c00300d607040a880cd01aa035c0678e9914962fc4161838d00ea0e7c20f8e0882a328040a88af51d5e0b348fb800c95eb0544035800305822fac757912d07220cbc0a4415182a2189c03580031402142c7718eaf1ea2)))) (q (q (ReplayFast.packedGroup 6 0x39da34bc0551cfe16547874663881e032405e805502a23bac7318073063a02b48c992088ca7069c73f8e770c83159c7314595863a047a2c5cebf22fe389a279cf2d0a8a3baa277cf2d1dd6398c31a831d185d0f7603b916302de0094078837d81960374070819484db0f3c0e0d16f0cbd027600880030c4e3a4478b80770139054600880030c4e3a5c791809da34a05ba035c1a7035639f44038e9a8023000c0358011019a035406b809d02a22334754807515fe0b4421091571c11054604e801101aa3ab204ec01101ae0354035809d02a2070452586cf1e910706037806b0022027c0a8809d04da092400181c105823db416b8f6f18ea1c343bf870101aa3a641db8f7500aa0f3c2428f7284db000c035801103820b0416b8151019a189c1a88c7b11162fe420f826d05da4542136c00300d6004404e80cd0382189c4458bf9083e3e9420f806b0e5e10b451041c182a201ac00880cf013a070470c82490f9a3dbc2b38ef70492189c2f085d90aa23db42a28d768383189c035815106a202742f085d90aa231e4518809d0c4e01ac63d8c810b1e3c3c00880d51d7e17942ec823b1eca2f740adc13d06750546035801101ae027406a8151119a292c789807524a623fc79e4151800601ac00880cf013a0354329894702a2056c02f927d05823ca42ca863507ba3ca4313872f1a9a1214792415b8022033c50080d5128e0274329806b013a189c2f085d90aa22bd42a28d771af616042df87be813b004406b842125123cf421092890022035c001809d1e6a0d4400880d701aa3aa4525806b0c4e3cc4397813d0f96319a008c06b038200440ad837d014a0034138920104b209b21bec7cf02b5078602a8e1282b700440e0806b0c4e056c0f092b304e20df41a88c7b1902164c7d290cf075a3afc21cc39918750df600881e1256635fc7ba41e189e607847b681e106fa056c0e0806b0c4e0d4421c90cf075a30ec1cc8eb6887310e4313806b02b60d441be8f0b04b228c221cc01106fa47bc12c815b06a201ac3138a3083c30df40ad8011081e000c3138411082e10e47ba8f6f03c2141a21cc011082e10440e0806b06a210e434c87c88873098431386291f2e1f341518e2507030a0c560437d83820df479e424182ee09021bec0110382104420b8f410d323d220adc011038201ac0ad92b304e20be420c837c85f3189c1248f2d1f4a01e492990cf1e1e0eb475f825907322912138d19f1e99056e00880a31e3e105c13886991e51028e0a9838a813b3c4c165815a8023070403580a300220274052800d087209b631385e10bb229cc537858f0aa229b2131c05504b20be20b1c5ab02c310842d2409d8f9e004605181c100d601bc02a81a5013a49f460980ad0cee1e4434b86bf0c8213bc1318f6d07ba304c0d2806f0c4e0d4463d888b02c6058400880eb02e209b413e828304fe47c4348858a84c713bc32081a500de015405181c1013a49f460980ad0cee1e4438586750f1e19ac03586270702092463a8f6f00f61f3420e82631c310e062778641034a01bc02a80a30382027493e8c13015a19e43bf87010cee1e4438586bf0d2e01ac001862706a231ec640888b02c60584009801101d605c4136827d050609fc331858b05da163c1c083d70906142a2c5ce531c4e3b9c027858a8cc7189c03583511116320403780b7083e10741c091330c6a024c729804f1dcd13be04e927d1e2a3c7c357809d24fa3c5c32081a500de015405181c1182602b433d87690e6e19dc3c8869700d60534001862709de05dc12083ad219e04f489444efa4fa01bc31383190656198c731850b01da13ba357c09d24fa3c5c3208f2d034a01bc02a80a30382304c05686770f221c2c0358627083e1abc1c04641813a13ce1678ad6813b0694051806f00aa02740f180ad0cea19dc3c787910cbe1a5c35f84f30c823db4035826107ba078c0d2806f0c4e0d4463d8163002209b414191f1116a481478748b5834a01bc035835102c6001402a825900c119062798f6d09e63bfc27981a500de015404e81e3015a19d43c786cd014601ac3138259116a19047c88a730c4e163c2c38c7b06de0ba245ac4f31e3d190603c80ad0cea1e3c3668bf106020c640fc817704f209f417144f3834a01bc02a809d03c602b433c877f0d5a19d43c7865f014613cc32083511dee092412c8545235d19062ec85e10aa20704035862718f6320463c858f1169162e06f809289e7176404e85e10aa2078c0d280a300d601bc02a862709e63bdc78b824904b201e42a28d77060235ec0fc858104f209f489c44f380d602740d2806f00aa078c056867b0ed21cdc33c877f0e02028c5458f0f1dd6162c32084f31e15162e064858a951701ac04e85d90bc215440d2806f00aa078c05686790efe1ab433a878f0d9a028c12c8af100f22a2c2d5913905d209f40bb8279063207e411e4a8b8bb217842a8806b0c4e35242a28a8b0f7d35260e0806f00aa02b433a878f0cbe22d2578c6271e5a48342a28c7906f235ea04ec09d034b068c0cc8e990349027604e81c125aa028c035806f00aa189c05686770f221a5c35f8af11dee0d44445816302c200440b8826d04fa0a0c13f8e0b23a63b0a578c6790efe1ab4210805504b223d657891ae813b028c210809d1d663c5c0d188f48147070403580a31a922bfe79e800d1dde) (ReplayFast.packedGroup 6 0x3a1c01f825904da0192007c09d06d600440078f3d1d2a3bfc06b88070729003e04e80630c4e01ec001800f024705bc0188648801f0dac034801100aa3a747458e8723b2106406b82591d5e1944007823e80d300440018055084a054c728803122423a4c7458e871d1200fc06b825900ca197c3c786ab11e9018e0318f8700d2048c031801103ca49f47c885671e3d048e031831f100e048c0d38e7482470274034806303c60c7c34c880702461ac479e412380d2078c04e8063063e201c2f285d9067600440f2812304c20c041388413082a0f8417c4301a43e09f4039862700ee000c0b780e722c605c434c880700aa02b433a86790f1e1dfc335865f0d1a1a5c1e58301259a01fc70580610526449a180c07300aa02b433c877f0d5a19d43c786cd0cd609f400881e504b20b9489d857f02ee0c0412183df000e07ec18e80831cba0a4c6fe43cb80aa399c2ca8eee82470fcc7c8406380d2027400881e5024649f416b88070d32194c16b862700ee000c0b780f11e8a2b7402a83cb0aa63c8c7258071007602b433a878f0cbe018a2a9c62700ee000c0b780e7100e3d1400881e500aa01cc27780ad0cf21dfc346841f0e1e142a1e5c2d70c4e01dc001816f01ce201c56e801103ca01541e58073015a19e43bf868d09de154c2b386ed0241154e02a88f71e5113be3208e7e879701547918e771f2e01c4247869c845f3d0478985671e99048e034809d0022078c1178807024601ac20f86ae8247027403481e3045e189c03b800302de039c01785d9100e1a642f186630b1601a40f1809d045e01dc40386990c4e000c0b7802f01ce198c56e80550aa602b433c877f0d1a1a44034809d03c608bc40385530c4e01dc001816f01ce17942ec833b0d322b7409183cb243e09f427745538bc6176424f85e10aa201cc7cd8e771f2e478424788e889df09642ec85e10aa2015435f913b227215148e2836917e10f2e7a092491cce1f2c03991fc824708bc03b88070d32189c001816f005e039c3318add00aa048c27783cb1e8201c40ff91e10aa5198e064827b0cc508be2ec85e10aa22b7400886271d3a3a5c743822f033a01ac8678e82845f151403980111d16096406b822f1d3618d45424069884209cc04e842100d20c7c403869906d63cf477f86af072b0e5473a4069884209cc2108069100e1abc04e869906d6435c16581231e821ac678183951ced1abe00880030c4e17642f1858b00d51a6600180d501ae46844664123876e1044039836b0c4e01dc001816f01ce201c02a80ad0cea19dc33c878f0f221dfc32f86430d1a1ab434781230d2339848fc81208247189c03b800302de03c4073880700aa07fc00b803b1c7a38ac12c831d02451a3e3138077000605bc0788f131c72469c775458b8936142a034c42100223a5c13983b7082202740088e8b01ae3a1c12c858b0c4e000c285848300aa0f3c37e878f00d1162e0088e8704b2435c1658e8903fe104403982af01ae01540358e2e8a0b153c12642d3a5aa304c789409d802207940018627243a0b4c748824900ee05bc018809d0ace0c6e3248f6e813b0b4c04e82bf1e2d0b4e90e800305a60c6c93e82c107ba141218dc2d30022000c313831b0b1601ec1fb8e95006205ba2c5c31b243a078c169801103ca000c18f83dd057e3e4434888071e46398c0d383f38c4e01dc001816f01ce201c00881e500aa01cc20a85671dd6398c18e811f0d1e1da433d80ad01aa033c752917f1c1d0f2e008806b0c4e01dc001816f01ce201c02a8f2d1f4a1a5c03892b30d1e1da433d858b01590c7e0088e94863748740f182d30022000c02a86270d32142c24186af00f60fcc1fb83f9006600c41d891211d263a7474391d9007e10641eb86fd0dfe1c143c787910e721bd432186b107960f24925801103ca148402a91531d1207fc8d7920f002e095c18f831b089e4752357c2d30c4e000c34c850b090648740f185d90bc61abc403849a8d5f2b7400880551d3a3a1c74b82d70a8a0edc93c83d71d0a1c140fd82570e721ac411f46998bb248742f0855103c60b4c008800300aa189c035869900f60fdc01883b122423a7474d91d9083218d41e889170e021dfc33c80ad019e1f3470046998bb248742f0855103c60b4c00881e5000617942f18add0d5e201c1ee833b093e0afc27780710d7e159c8f08f971cee18d434c46bf8c4e01dc001816f01ce201c008806b1cfe1bb4787831d23fa162e06a80cf0b151abe2ec85e10aa200440018e9d1d0e3a6c16b80e50c6a151403c82bf122a032a1eec62b0c4e0f7216bc011228d0b4e16980c90186487493e8505100e189c05e800302de00bc073916302e217942ec8d5306320cd416b80b7019200440f285bf21a20bfc1c9867d0d5e159c70246af9cfe1c6c75f467d9cc61c6c7524505802207940018e9d05ae1412169c011083e032405e81e50006189c33e82d31d2a05bc017827b1e3e159c16b8f868cfb032400182d70cf91a662478d628cfb0044035921d03c6032405e81e50006189c2f285d90cfa201c0b7833b005e039c13d866301aa033c277858b0ace3ae48bf8e2089df17642f085511e5213cc277467d881e032405e801103ca3a747438e970a0a01cc93c829104f63a1470081f9019e19f2331c40f0022079402a866300e202b433c877f0d1a1a5c2b38f030b2a)) (q (ReplayFast.packedGroup 6 0x54603280c7251205420f5c065018e4a240de815083cb0cec73b831d17c630ac617835106de16047918bf71e0e30b20f0c35118d902760018dd506a20272007c00f1e5101960018de100ca01e415f827b004e48740a881cb81ca058e20f80ca82a317642f085510006189c6e88df91bd20b7c47c8df48247162433740a7a392020a04ec0031ba2370466c8df880d718d460c40698bca176419d80030c4e37446e08de105be2faa032c011243a018c8a1847a80c7000c2f085d91ba237846f68df906a2159c2a882dd1bd100460018dd4801f3cb42f085d91e3e154427986728007000c007806900220b341c6839107260c64197806300ca45b48c1809d08460f72032c063002201940074063801e004400182cd07220c9c1c6927d00c601ac1d7917f22ee029c0fa924f1c99029e008800f00d60034001806300ee0b3402f9163071a0e4419383af03d6032c213832f00d2399c0d48f4880d7018c007801100060b341c8832f06320e341c9927d22da0f740a8809d084e0292031c00f0022000c1668391065e49f4034919104e20b5a008c00f0006189c035807b0022201c0b7803107ee0324211838d0722478c1c9831901390046035807b00c601a404d80a7001e004400186271d0e3a2c0918e8905920e341c8827b07260c64019826307ed048e03180111d163a1c12c806b001e07942f085d9024602942a891d9163627fc3e69176824701a404d80a7001e000c1688425071a0e442d28393063216ac0f0406b801e000c313806b00ee05bc01791a30c4e01ac03b800302de0074017880700c6003c00881e502460294117815122fe45dc0fa822b1c9905663b4868682a301a400881e50d0a159c3224123801e000c403806306ce15f4168838d0722478c1c983190ffe02763138077000605bc073916302e2201c034809d0e3606a475e409d9cb2067c73e406b80c601a404d80a7001e004400180551d0e3a2c12c806b00f22514164827b04fa0e341c881f9224901ae00880690136029c007800305ae3a24168838d07220e4c18c816303c101a6007809d024601a4035806580ca0032035c00f013a048c0348003059a0e441978319071a0e4c93e807b0c4e45b40a8916302de01ac1ee817101ce109433e82b701490546001809d001e048c0e580688247003c00181591ce21a62034c09d00f6000c313806300d205bc01883f70192103c212864f024501a604e8063001e004402a85e10bb23a1c74a8e8b04b20ab403480a50aa210642a2885d0fd2484a04ec00f002207940018627013a49f4166838d07220e4c18c832f02a2099c0ac807722c605bc34c817101ce45b490e867d0ace02920a8c00f013a000c1668391064e0e3493e81510492458c132826d83ce0eba132c2490006003c1c8916d1c59092600882d71d120aac90e8e8a82a3003c04e8003059a0e44193838d00be0154313824900ee458c0b780e700d60ebc0f580cb081e0994056807100e60542132c00f00060b341c8831900aa19e43bf868d023e003c00182cd07220c9c008923880d7189c03b800302de039c017916302e2003c1668391065e0c641c6839324fa017c02a916d07ba19f405b840f00e2459c056806b1cb10926007809d0006072e1668391064e0044747409d801e17942ec809d02b2201c34c86f1253e0e7c19b415981ae0354007801124ae3a0a04ec00f0006189c2f285d9013a0aa41c6839107260c640ac8077100e458c0b791e3066e05c401780e7073e09ec0e5867c82b3003c00182a9071a004474382ad18623a2a04ec00f0006189c04e807702de00bc8d1824900c6003c00881e500aa0564052822f0832105490085910b06164c78f8259147e099487041598492103c313809d00ee000c0b780e722c605c4007880700c60b442d4838d0722478c1c983190cfa0564208843b1ced092604e800f02460b24124807100e63c8a124c01103ca018c007809d02460b24168822f014a015405686750f1e197c34785671cde3c0a091c62700ee000c0b780e7005e458c0b88807001e01541c6839123c609ec1c983190cfa01c405686750cf21e3c3bf869f0d1a073408f8e58813b018c007836700223a2c74b8e87013a104c20a87ff1d35027612c80111d2e01cc007800300aa02b4909867905ae3a243bf82d10d5a476c1c84063801e004400185e50bb20b0c1c68391073e48dc19b400f8022000c313800f1d2201dc0b7803106360044007923d1d22189c03b800302de039c012802f013a1a640f2807300c63bdc93e8f1705a6159c12482cf024609b40d48f7504e3109c139426d80aa01ac056412388223db2035c0550cf21dfc3468ceb023d018e008800f247a018c0d4819b1d323dd2031c09d001e3cd4008923d1d22189c03b800302de03c47218699234e197c3c786890cea0ab403980e700aa02b4090840f0826120c2858f74801f027400880030c4e018c007927d05a60194091819d00d6108c28386af100e146474141238c4e01ec008800304da048c74a426d8c4e01ec001826d0246004400180550c4e3a2c72a91531d3a035c20c80ad0cf21dfc380841d1ca20ec41e78483091e142c74d426d802201544038e8b22a63a7406b8419015a19d43c7865f19e901962128272801f189c031809d0022000c02a800f013602a403584230a16394435784830762201c7498e8b1d2a) (q (ReplayFast.packedGroup 6 0xc6f6800f100e17942ec833b00c60eb4120814d01420f84039836b100e01ac03b80030c4e37446ec91991b82372418e81a7073202b433a86790f1e1dfc34f868d024e36f4078920302d9049e074811e80c7018c160805f001e201c03b86270bca176409381ad01c205bc0178d53066a0e949284127813a003c403814d0bca17640a88335024d0546007814d02a2049e050806324fa000c6f68dd5024e159c6fc41518632018c160927d00be003c40380031bda37246e08dd500e6067402b82b5024e37e420a856701ca05446fa8635067a05ac17f827d0b56166c3b3876d0efe1bbc34686c71bf5054603b81b90395018e00780770c4e018c0d6816f005e492c00788070bca176419d814d02a202820adc0031bb905460018ded1baa159c90e8df880c7027400788070bca176419d806281470884862406b80ae01647304063829a028440380770006189c6e88ded1b92370402c82b900e6067418e921d1bf210542b38dd5243e49e414882bf04f609f46e68db9005e034402180a722420f7c0dc8c190c6a37d2007c069013a028c1a8815100d6003c93e80030c4e18a46ec806302b6074c5188c3b05b22b041508177841205da0e9c00304e20b7a0adc00f02ee007c93e815b01b601d40018dd900be189c31482cf02ee08246e682a104fe024c56081db1fe20b7a0bbc2cf00be14120adc0031bb2189c31482a3219e07aa0a8c06b001e054493e80638006189c6fc90cf00c5054600781278582153c8b840a3801e000c93e8dd480d7000c6f080031bda003c03583ad0145048e104823081f704a407d40a3a4fa000c6ec81e504e2028a035c0031bc2000c6f6806b001e49f40018df91baa159c1a8849d0f221bfc6f48415076e16fc44e8ca3193e161c1e8406b80d6003c1608427113d01ae0018de1000637b490e8122801f003c034c0031b89003e04e8627024e433c0078065800637b2007c00f024e01940018df50bca176425a815102b60902031c0031baa0b7c1768df4801f000c6f680650752049c0348003001e37440fa826307260164031800305be37d431a862714e64a148ff4063882a098c1b581a300de000c6fa92070c6a02b433d87690dd60dfc18c813d00d5003e0348063001d049e034806506d6068c03785e50bb20eb40e980b9018a049c7818f411f363ae402c839901b2099c7cb81bd067639dc917831d17aa2ff41a885930b023c8c4b98a4c824f074c06280b900ca0eb403485e50bb205dc0de833b03c209dc0938293045e3a8c7548e591d420c7412a8e3703f108be13e85e50bb20cec120836b034601bc117839901b248bc1f0827305ae398402b8a4d0b020d2462442d7a45e0164526913b0b0209545fe831d1cb909ce7878ee700b2095489d422f8bca176419d8eef24920e5c0fc41e18bca176419d83ad06d608bc1398ea31d4a3afc72c831d03c109ce12081a300de0e6406c922f07c213bc02b80ad0cf61da437582730ace3bac18e81f884e7068c7878f2d063a0dda117c22f24fe4a6a0bbc065000605dc6ec41d38006074c6f642679d723e6c0d1806f0c4e4acc31a80ad19ba312433a81570f1e099634f81cc83a70194034800304c605dc0e98dc883f30d245ea41d386d6068c0378627073203640fc8f0f2402107c28381d30d4a1da433d91b7015907e606c8399034601bc313805903f2105405686750f1e1a7c20f81d30a0d07e602c80d90732068c0378627083e141c0e986a50ed219ec05684111f21074e28681d482ef01941d680690006189c6fc8dc905be37d41cc863519b9049e03c862922e609da051c0031bf237546e4856706a22892034c1d300ca01a403c82cb04f6082c05181f906d617942ec80c7035e16a419d854104c606cc0d780031ba20b7c6fa91ff1b8201640bb823f01da0c7409341d38c5201940348079059609dc13d820b054e028c06d80272429028e032806900f20b2c13b827b041609f413080a306d6068c0378263000637446e4919923fe01641cc913a80d301a406380c521ad01a60018ded03a6004431390cf00ca000c03482df027a05420f5c0030c4e0b7c1c08db883a71084032836b034601bc31383ad03a63bac7778ea306a20e6406c8879188630ec1f084b5015a3c2c33a85070f1e14347ad41d380ca0eb4210862700b207ac28381d306a2099c00186271b920e6462182651875099e0328263800637620e9c6270842141c286850b075a0dac7898ea50732036413181d3188609961ef84311869098e2f285d9048204c419d41d3834601bc0ab81d30d4a1da433d838b0159092633d80ac83d701941d681e58006189c6ea8dd91b920b7c1a8843882a317942ec833307520902032c00300ca3712035c0030c4e37446e08df905be37d418e806a8247000c3158df905be37d46e482ed1baa0a440c88f691b710196032809d80063782032c5d900ca031c94485e10aa2031405c85e5013a3c0c7cd91e103ca031c9448f9b23c217642f085510c56189c0d781bd1f2e18d47358d7b06a2055c79189e50522064204ec065018e4a242ec85e10aa246dc03780c5017218ac2f281eb067605440d981f5013a098493c829104ee09ec0c8827d03f209241318eff1cc23a8c5008ec3076e03b40ba804301a2005c091807e84c7000c18e8dc08493000c6e880031bd236e46e4854502ea26020fac0031bf1) (ReplayFast.packedGroup 6 0x2dfc5c38a0d09ca1d5a3bbc35706aa0d641a980fd0c1e18342fa85cf0bb22a54592895916d22d641bc811516ae1c745ae84d703d218cc28d857509be1db65b2876b8b0e43aa3b4c71d094213943ad8367246a0eac39e81c30a251d8628f85348eb7112425084728eaf08ec2c3908c8eab152420787448e3b112438e47498a3e4752347c60f0c1a182c3a4868e8ea3128427292250a261d2e24e879e8e930d541ac835301fa2d845e38b9312ce2ccc1a181e7022a0de41d583af17060b0c2248391037e1ce45d6871d89424894239871d0f351ce626b851a8d1f182c5a5836306b6265462083430e72182c3068c6b193a03f42fa81e7022a0eac62e8367089211cc38c90bb0d1e18ea39cc60b112e226c39c8b4b190a0d8c1ad89951882079c26b83430e2d1d0e3078b4b06c60d6c4ca8c410e83079c1a1873f87560ebc161839103760512347c60d18d632742ee84df09d6139463c8c85099a0c7c347851a8e731cfc64d84a7094a317463590f70e711cfe3068c6b0942317439f81150e711cfe2ee82d309b61ce65a5836313291cde26a82d68e6b117c18f473181e2059a397c5810c711cae2ec86328e53116432d472788b20b5a390c0df08891c6e1a182908e2f146c1d7867307551c5632b85b48e1f037c04b470d89c6144a380c4cf0e011c2e91a87470a66171c23847098be218ca380c45905a51bf630a83348df7115c16c46f788ae0b4a37ac61502620cd22b6c5810ad91bce0f783aa8de3185409884988977138c25d46ef8f06187a376c73d0e7e48d43c284730b86187a375c52f0a5a00d20f6c4a708e603f40ca81c30a2d07760f681dd01951b9608a82d28dbf0bcc1d646cf907a0d5444c4275841609d2366c07300da0ff2365c07300e21b0a364c7850ebd1b1e67987310f0a187a361c5210add1afe1649220810f137404380cb00ea0642358c04f04611abe1e886ad838201820b1c1b301c6058a355c17b00fd1aa62f882308d4f034c1fd804501051a9626b81948d3f00fc1e881c106e11a660da80f502cd1a5e2bd840c8ca701fc32981ce8d2b069c18e811e8d23117c26684f505f11a3e07881ad02fe059a346c4d90d1317cc319468789b618ca320c29b0c8105761aa815c847b07ec60b914504791a1607292508cfb01740dd80ca8cf70dc433cd26f010119de2df84448ceb0adc8e04673858606fc0e5464b837e192a336c4570cb519ae1d983ce8cc703bc09b4653a3be1a82328c4270c8d192e1688ff0848b452c1224017a1b6005a2dec5bd0c65062e06f818b08120252324c5ef0c65191e16885a68c8b11bc084415982b2005a321c31923f90a7614e86328c83102c04b4189831218ca19cc49d0a21074e13e81d286630cc42ef83388c7f46e41e846258d864af41bd40a780da029a2e6c0d1239516a602d86508b3701cc897459580e631d22c9c06d24e116460cd91aa89db01b427642df80060b7a030c05500c1019e02a806682bb01bc0ae423d80b208f2041c06d010509be038826e82bf01bc0af43d380b60f4a1e8c05b07a101fe036807e87cb01cc1f243cf80b60f3a1ebc05b07ad0f5602d83d4848b0164122423f80b208fa121c0590485048602b8120824b015c092411f80ae047a1f1c07307c50206036808087d301cc1f4458b8f0e1d522c4c7870dc9154e3c387488a7f1e4c38a45058f261b221cbc77f072d13ce3bf872689df1dfc35444cb8f1e3bea1c6c78f071913263c78708898f1bcc36f44c58de61b2a24ec7430e8112063a1873488ff1d0c390447d8e861c5a23dc7770ec111e63bb875688771ddc3a543cb8f2e0f2a103c797040d10e63cb875a881f1e5c3a843f78dde1caa1fac6ef0df50fce39c876a87e31da439b43ef8ed21ca21f0c7690d490e563c8839487bb1e4437b43cb8ef61732103c6a7040d005e3258016872f191c00b43958c86005a1c6c63f002d0e2e076805723010e0602f8d5286ff01ec1f7409980ea026204bc075012d092e02f824a86ef01ec1f8436b80f60fd2127c05f049d093602f824c84a3017c128427b80f209ea13ac07904e909de03c827684f301e413c431f8c4e131a18dc62709910c0631384ca85f3189c262413780ba04da04ac0750129024e03a809285db17c429f42dd8be6120216cc5f308f90b5e2f9847885a717cc23f42918bde18920b4c07702d1059e03b816682db01dc0b6427380f2492a138c0031be9099e0018df08483000c6f4422f800637920fcc0031ba107ae0018dc883cb000c6e041e1800636e20eac57b0541074e15780d907320b8a0b7c1a300b20c7492e416b8a323fba0a8c5070a12117c26541278b0242f2056c15b001e0b0c1cf838d01664942035c78f0d29018e03680d30516010c03f400f80c6003c001806b1bda378403981ad22c605fc0b8917f100e000c3138dd91b82481c6dc8dbd055e015c0d38041024e01fc33687910cee02b420990cf1be9049e001827d0506487c6ea406b800637840018ded00c601ac93e82d3075a003c0398807000637648cc8dc11b92015c0d38399024e36f40748151037237d420980ad0cea19e43c7877f0d3e1a340ea811f02420c64270824082a3000c4038dc100ae01cc313916302e2073435186a50efe1da4346867b024202b4241840f0826142c6fa4127800637546ec8629236a36e41518283068e2aea035c0031bc2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1aa635482a4906715d4151482f90da0de448f4825803600b411847ff86461eb625c861c89db43b43cd44b984261e32011c0230ffe0d641aa87ac870f138c25c434da06641040ba8fdc810f00e41b8926f09d9008e3ff802b017204dc42e885110be214401580b9026e43dc3ff80bd0176008c03a8077070e079c04388630322134c1a6481f86aa203a1a6c355104a207c419882f094e211403d807900ee0f7c849834d2069217e42f887983ce0eaa42fc87921ee01e403b886310be423c1a6902c90c701d403b84d703d2064242fc863094e22e41b4885e90c723041b4886290f301e403b902f21220d44850485d80ea01dc09e813b0319214601580b9026e1ffc42881e7027a1fa41a988c890a300ac05c813700ea01dc0c6813b0fd220f61aa88508fff00ac05c81370ffe04ec41e87e9115d20f63e587b7005602e43ff813901fa04dc87b888510b201d403b85fd0322134c26b888b111e112c25386588fff1f2c3db807500ee06340f3887f06b620523f4c60d05211f2e1b188148f930b1c107824c8f7f0b04104824c87d31424059844487af10441db83d71ec20fa23cbc0730826132a3c9c1b702cd1e462ff86388f0f06c406546838d061e023bfc52121891dee29d8777a18618723b6c05d092d1dae2d787518cae1e223a1c3f70cd11d0625a83e287cb159c1f24645808e191239fc0790592032a119c46f06e208cc084440b8816025c2ba84448d3b015c34e47398c2617b204cc2ed0aee15e404c4733855607f413f826e8e3306d407a81368ddb1bb4288471789021e7c399847b0b0215a42e086368d1f037404b464789ba02440ca45438c1e150c323835306b20d5438b868f0e321cfc3a089628e330d541ac83530c1e183430585f50bba2d845ac8959164a2d7426b8379060e07a428d82d309be2d5c880844916c61e64292877c8d1f183c2a1864706a60d641aa83570e2e183430585f50b9e17642ee871916c22d644ac8b25152a13941bc92250f3e127434786330aea1db2347c4db0d1e2d5a38cc35706aa0d641a187390e3224e239cc34306a60d641aa87170e82259c4af895506f248943ce86570e720ebc0e1875105b2257239cc2d505e61ce44b5471796d21d044b746478a86183c323876b06c61d0c38b874113391dae30785430c8e1cfc5a98717168d1cfe1a181f30e7d1da616183908e87191c2a1860f06c61d043b489908ce719cc1d7471983ce1cfa38bc71706c6191c30585430e86183c3a087768e2f191c1a1860b0a861d0c30685f50bba2d0c27287170e32255c1b28a930ef60ea4179876b169e1dbc2c387968ef7255c1b28a9306ce48943ce86570ed60ebc0e1875105b22d023b5c2d505e62d3c39cc5870b5d1c6627281e707560d9c912879f093a1c6238bc5430c1a2d0c27286470686182c3a1860f0bea173c2ec86330ef62a4c1b2895703ce0eac1d7929f031d191e30585430e86183c30685f50b9e17643bf864706ba0d7c1ad8a9312ae2d0c59183730e2e2d1c27292250f3e12743bd86330e33136c3478b408e2f150c323835b06be255c1ae8a930efe182c3a185f50b9e176426b81e90e7218cc26f877a8c8f150c3bf8b3d0e2e191c61e471786c22aec1b189870c1a30e430587430bea173c2ec84e50e3218dc3cf849d0e2e18cc2ba876b18891c662c78c428e2f136c61b868f89421442323c543167a0d8455d8363130e1dfc30587430b9e176426b86330aea1e422a1c60d0bea03f434786470e2e1dfc2a1878706c60d6c4c38c39188a04542c38c370e321e4c61e47198eb6139438c8797a17618da3c9c68f0c8e1c5c3bf85430f0e0d6c3c8cc450b0e0d8c4c385f503d21ce43c7c4df21d51e1e2a186470e2e1dfc34780fd0c1e18342fa85cf0bb22d0c5918b4f167a0dcc2c3835d06be18e454989570f32045491a8b410eb611245a3847509ae18cc2bd8579167e0f045a445438c8e1c5c3bf80fd0c1e18342e785d90a862d0c5918b3d06e60d741af8a9312ae15d408a86331682135c38e8b468a87191c38b877f0d1e03f4307860d0bea173c2ec836306c20d6c4c38abb17aa30e408a8575060a30dc319844909a6135c61d8c3d09c21d6c250871921761c8c1e586370a8612423bfcc4906b62d4a3abcb5306c22b3a38bc71703ce0d0c1d5860f0ead1c5e323868f0e2e0d8c3b489910eef18344c6899d09ca17d42b1876b13311da61a1860f0eed1c5e1a1864701fa183c3068b5316861c5c5a08769168e1dde0f983ab075e0b0c1c881bb03e60d0c0a447178c8e205440883430d1e1c5c3bb477b8aea1dac5a747778c1a2d0c5a98b4709ca17d43b58563169d191e347860f0c1a0d641aa87770686191c08a896f0f5a257c4aa87a906f21c5c4b192250f321b9c3bd84cf09b225844ad90b507be25a23bdc5dd05ad1c5e0f984d50e2d191e347877706860d541ac80fd0c1e1834323896f12be25544ae83790e3a258c0f983ab0eaf0ebc161839103760522323c68f0eee0d0c1ab835501fa183c30685f503ce0eac1d7836705860b541c880c7037e1ce43ab82f30f0e191c5948b3b0e3a2caa323c60d06aa0d5c1b386470eaf2a7c54d8a990e3a2aaa323c2d505860d9c307860d0c1617d4179864704a21d5c5cd877f172d1d5e2fa87870ef61d5a3c3cbb517621dfe2c387750c711dee38e875b17a21c5438f47579716) (ReplayFast.packedGroup 6 0x844160824c902b17e428f88150c39234647188d3094a2342471c4a70946238a462c8c50c390aee2a282ba922f13740ca48f982f623e226cc4d905a5244e88586368c7b18f411f4793810205c43c9490f8962140a486c4c102d1240606080b105f523fe0d4848f024123e6145807e91ef185419d449f89be030c05f805d005200942f185d90c4e07947289121093e123c16f88e08b230c742c840838516020a47ac7890c41151e2c3854691d717ac2ef849e91cf17ec30f469d81ae096415684cb0d3a197c00280608ea31d4488c48e586c61ef246ac2b3239d08f612b823c919b434c17d48c98d064462056c263018600a472880ac84070d544554201840608041e548c78c3623161e5878091871b6c581825e917f179c2ed849a8b9b01bc2e648b7909a216e1b187c08fe7439c31047e58bee18da370c6e10c411f8e1db83e28d5f133c3194015802a001c35747e18a3e14ca3ebc5790c651e7e18288c88d3f0ecc34f47498f3e1f5c466834111ce1f8442d85610e921fcc00c802704621f843f180c3018202fc02f86850ac61f942818459117e23623f2c7e5116e0d6c41047f38ac20064013823101860304058805f0ac60bfc3f984450cb622fe45b882111aa0b8411090468fe7030c05888d90fcf196c22247498fc21f8c02e87490fce126c2b18901094223b23f3c7e30fc21d2442d85610ac6157443787f312191d2642d8561018202c402e85ab05fe1f9c47a82e1117e128445d849b0aba1d2446247e78032009c118805f00ba41bc7fe904709161f9c24d8827044223923f9c7490fe6158c1ad88468fe7158c46347498c0e111c06080b10b560bfc3f382e11032230c18282210e911f9e00c80270462119c06180b100be009482384450fce41b42378feb0236432c3f9485b8aba23ac42d835b1189216e11d835b10b523d642d82e110dd23ae406823b1075239e46680c10162006401385630ac20bfc11888eb0fc2239c479c25504ae3ef2475c019004e08c405880c105fe017c7db904f20e2096c3f048e79f66096447348e98da60b92441c0c3017e017428488830a0d239e0608019004e1a142b0823120b5232628f87610c0e45023f2c05d08ae126a3f1c0c3017e183428447d78f3e0d0c3f2805f2116017480e87e311821e7c06080bf068223243eb831d071e42ba464c2590d0a427a3f2c7e311922334460805d2036017c80380c3018202c400c80270ac2158c3428231203211148068ffb007e0ecc1fc80d704b2305c3f2866109420f741e448cd86861e7a464c79f0686017c3f1848b211223043cf80c1017e0d0446487d7063a0e3c85648c980be422406082590d0a4272460c05d1f9a3ea42458fc88fc71e7c1a1805d092e22ec1ad88268f3f1e7c02e849700be4294851900f20fa122c148860b0c1e239c430823b0fc5220e22f849a8f3f030c05f87e90a110ce619c879e8fc31f841ad87d090070d5444147f38fe6086c1108802915f134c3194831911a0d54418487b86aa21ea454c25904ae415a451c57b21e516a62d4823e85770aec11f489389b60b5a055c3d1015608fa43ac2cd1e3521c615880d3238112fe25f911e90d30d6c5a748598eda42fa425c1910d4a03c488f483f99a20d4c637483780ba20be0f981428fcf20bc3f3821b106d20be111821d0fa1207e02f824d005a032a40ac7830e8e14ca407c6150bd91ff62e483168fdf148429947eb8fd610ec29a85c10b92187488683168fd71b6c3c483170b8a18723efc1b10e7d1c5e27187170b8e170c2b491350c6d1c5e2718717096d1e3623e874c896f138c25b45b18afe14942b445a38af60244151418d8b4616c40c645a38b461e323eac2d50b5d1e3640f818c8b4706342d18355107d168e11d878d0faa0a443fb87cb017a02ec2d1878d031a1f54425802d0496008c05c80790c1a0e443f5882f0fbe15fc83447eba002421484090830afe122c47547df80ee0de41a8907b11e63fcc24590288fab02ec016824b031a1fdc3e5878d017a01ec03a80790aca15e42d182a3054a0b5410a87d510e21fac48789190476419c83c856720fd1f5605d802d04961f5448988750fde246c11d857f20fd1f56434861d0f122c0c1aa880f107e42cc3ea47b78aa61dca2d8c3550fa906363fb87cb11521e3403d807500f220540c6829f054a0b542bc87df1146224c29082210a6a417482987470ace1dc42d8418d90b2205418282150ffa22bc2fe861d06c61e0c3db86d9031a223e07e83168ffb1ff42b088928ffb006c01685310461063603a807703ce06323fbc7f7111e1ff245cc723092522d60f983aa913f087429d47f786ae1fda44ec1f3075d225e85d8638907b11fc238478d868620f444b878d113a1fde1aa87f6913b207c419884b05aa17f444dc61d10a31c543c4484b8f960d54425483380ea01e4151829f0af220923e5c07500f20bcc419478d868620f442c88970ffa1e343e587b68f1b214410a889b01fa20541828317098e1e34445489b80ea01e403b818d03260e9444cc6310545225e1ab888e90c701d403b8862911f0d8440a488b8bfa187237bc6110935167626a86f687e716741f9923e910b3fa40ba8fd090ff0de485e48698bfa17e4434486d8a4214d2431c4d703de064242fc3df096d2176110823b1ff120f641e88ae90a301d403c8077053e0a941d286310321)) (q (ReplayFast.packedGroup 6 0xd8458047eb81fa1faa4b4c11505b9253e4a78e5512d135162718d4493f7088c11089fa9d3b088c1108a029d3713ac2718d569d330d944b749f9844627e26a7c4eb1a9d3a5e10e8a1e9d2b430c30d4a75843629d2749c22314b539ae29080a31485394e8739104907b1ddc3f7474d907a1d3249fc93f1ca639aa49fc35b06c624fa4a5c3631295253e1b08363129d3a4620e8ee29d1f3a3c5ae4e678b1e17fc31b48c7860a231a38fc3c10e1511c6733871f08e13a3e1ae8a9e95c33a3c1ad836115c13a3e555835d16d1296e10d8a5a9d172a641b2895c9d1308845024e8786ca2552742c4e50c6d3a0e1b289669cff0d944b2440f881e1e0273ec51f0bf2431273bc3050c0e0f2a73ac4a7175939c61ad89649cdf462c555493f86c224fa735c93906ba2562733c43b0fdd398e2fc861c9cc3128c2538d4e9cbb14942c785689ca70d7c7294e5986c2250a569c35b06c22b4a4a5c361129539561b28aa49ca70d9454a4e4d809a02523c2c7850f35392e1ad89629c870d8c5ae4e3d8bf6335271cc35b135538de4ad835f16a938be1b189ba9c5b10741bb4e2b844224aa713cd890942357a712c3c121c5388625189c49c3b112c4624dc19b8238661b183550f6937063d58359102503e61dc80f921b23922308c6110aa126c64d88dc09c2710747244d4589ca3512622c3551889378606280c71bc1383e5a38e0b86a62d72704c35518c538161ad8355187938061aa8c4698930d546244dfd86b630ee1aa8c3a9bf72d141a98b5a98f70d5463d4df983ce0eb26fac305062d07b625381ed0c4137c630183730c7107b626e87830f1648d424e81ec9bdb0d644b04de98c221252462c5250bf223126f2c47f0e99378613d80331c9137764b3835f16c137666a987918f221e6a6eac131092d1e163c291049ba306d46e6c0f502d137262e584729b8b047424b49b186c60d6c4d84dc192da0d7c5b34b1b8f0618722b6c56d0bee11f2364c6c90b6126ce4d98b1a9b7b0d8c4f24db98eba35fe3b885ac9aa717fc2c386369aa30d8c4f14d4d8a420ffa6a4c7610b5e09542a44cf599ea34e2699c60d09292b5e07282fe9237246c56b4cf58b0e34ca4d9c36306b626ca675c5810b1e363266cc5810b1e34d2396c5810b1e2f0a25bc44b096e17dc3964c9389d63542640c367119131d61b189a898df138c4644c6d8a42028a633c02104611cb6396861c8b5316a40a44c4386aa3282618c2f1054d30b660c8c2b86aa0d6c61b4c199682305e1a98b569827145c872862097fb0d4c5a94bf18afe34da341c6830c3d26b62728512909726b44254beb818200d2595c96b06be2d9258dc96f06be2da257fc22905d91e463c291188ebf161c3c846c98d92444a25ec4bd0ebd2bd62fb90c4857f0afc17f487d930e21f2578c35912b12b765af835f12c9268656e836306b6268256ec95d06be2d5a56bc96906be2d8a560cb4f06b225aa3ddc3630f752a2e545899186c60d544c84a8b968e2a161ac896294e729bc4c5c35506c6262a537c95d06b22d02536cbc30b1e2f424d6c36324b5261e1ad836306aa261a48dc35b06c626b248cc5510ac923e62fb85fd1675234e5a4835912c921f6438882290eb129c2508b9890e30d7c1a9895690972d34421c35912d1208e4ac83591679207626b884a8ca7034432947f581b223e2354c62d0d51151e2ff85468fa7117c378476580da21c21f4c0d5039d020e20f83e88087010c04147178b021c5a205c0df08151aae02086aa8b3710542cd4595882216522c9c0390b251d8e160891a8e2706e448c46cf83722432321c1bb10e919061b99100893f037c320415380de01cc74b8e9500e23a2493e8e8702a63a742f085d90d9d02b6313816d006245840638e49036e003a014c027018209ec01280bf2242454c02e81e500d203b412080290c4e030c7248065082202b402f81f9055a127c138850b0906068400791e32332190c1c844bf837212fa2a6c54d11a51b961a187e88317012c0c540158a8a0052367c5450aa21b3a2aac4590dc9154e1ad835510f9131616a83ac890307cc28d447d8ebe10e63c2861c87ff088429a43fd87fe212426283fd103a15ec23e43fd890220e4039806d07fa1c4c21c86cb108512f62a9853489030ffc42484c50af211f63fa82db0fa50ffe318806f00e601b42b985711086207441c86cb0ec611f424083ff0782208c2aa882d097a111c16b45558c62210c2b888390d961d8c23e807300da15cc40e83ff07821c9c41144c580da01c42aa88490aea15c43fa884310721b2c3b284c5051a08743e9477988fa1de22aac8430aaa29b436745558aaa1d743b8857f0b5d29b6536855d109d15565368555109d29b6536807300e2215c2b6884294db1d7c3c2911910ad155603985b10d961b3c2aa8838949b08743b04a4b85820942522c7470d692896017801d04612886104824e9403035c00a49ff8bd60cda331c3b307a516a6331814a802b00542d44973809e046a302c6050bf618046d749478f6e16ba25fc0f9097d25064a0894b0782250a4a2cbbd06aa324a489c5f71225247e19486be9237153c12849198846130428345a18b42246449c82211295246610d821d12c9168649289310446249a2cfc59f01921682471c5870c721e6c2c4858b064217242a447558a3e1d842c3875491a7176c2e985e10bce) (q (ReplayFast.packedGroup 6 0x1d24307860b0eda1fb427287e7122a1fc411d900320091fb647884e30e4e23823f3c05f09ca123c24389150fe208ec84345a78b4e01740a387bb822a216a2d3c7ed0dda23bc00c80270b4e1eec2ad855f122224241188221100608ec3f3480380be412c245904e8fcf0cf443947bb8bba030c05887e68b4f177406180b10b4e21cc32d844500be017400c80270ab6157c4888909046221722d3c8310186030405f805f00ba184c48885090f76401c7d4901b0a8a096480f900d0b72169a3ddc92309ca23ba3b6c86109ca21da376c6ed018602fc3b687270a0d1bb630a860d10621db426f86ed101a213442a8821094e1a0c1bc88108ddb20c484287bb0eda137c02e814301fa200c25386ec8f771db40e184df0bea42340f387baa11b129c92050858c1a080a840c1e702351f5632b87d4887310e42d75003890a400a837c7470eba1d846a4cf29042a0984150479b8a3e1e643cd879d0e8e162c32b8d489207120c46888dd0942240a3aac5ff0ea91fd602087f49eeb02447ba506d8af62bfa834c57705d941761ad88708087034c02146ab81a21aaa7b6c4d31ed91c9e26787268c9b183c1a082908c7f015c32642bb8a8a18fc15d400780c2001c11f42f185e20bac06550578e8e14ea829c4d71095131630e87890cae13142da504781c64852820c2a7054a0bac13d503589c64402618c08518613a6e06280c70b49385e03a807b081935ce094833697d702ec5f546a583de1a9222ec45908ba447a0b2c1ad223d04360b2810d0325352e74d8d4b1ae533e670b8cf883b3056c09f81d8a067031c771800e9ed30d4c1b98b2281f7043407d46058c0a3da2817c353152531561aa8c54a05b107c2844fbd9f7a2aea814c355187140661ad835306ba2a4a807c36916753db60b28f6c901f117c40750018c66499c0c8431b82a20c6a7fec36721793fee0db911e9ff30dac29682ec95870d845614c7f86ae479a5d3cba706aa31fa7f9c0e902413fc617982a69fdf0b2413d4feb8b7e0eb27eec033005e189c88f9155018e3f46728800e87730ee41bf4c4987220eb25fecc4906b62ff22aac4db0aa93ec60988f950dfa0b341264f858302060c0a54f6f8be222ba70bcca906d230ca5fdc4d317f522be31388ae97f711940b28bfb1d7e0c025fdc4d31ede0c7c1bb816521b1293e7c28bfa9457322c2728c70945300ec1b84a23945228fc1b48a4e920b28ac70b8a22915324147d888a920913f365ab8355186d3f265bf835518b13ef61aa8a94988f0c346234ac386aa2b0a700c45f1edd24164828e00988f0c3c01a4a2b86e60de45154bfb988e0de45fd4d4b89ca352a7ddc16506013e96650858f1935241612d82551f6923f648288fd09c223c27d1c8df094223c27adcf5b06a60d6c5034f9b86aa28fa7adcf5b141107660ca819303b2447a7cbce0917113e5630a91149f2332a41aa8bd29f1b04c41984bdb86de0dcc5ed4f87894e2f62311c6230c1a04dc0a34e01a0d622a47dd4b6796ce0d6c1a98b5096cf38045b34f8586e60dbc5f44c4998922da27c0c5890f35303e2fb8c0e9eef06cc2844f7589ba1a5a7b9c4210b4d3dbe26982f88fb70d543ed488d911a13944434f6d88ca0c7a7b4c5f91ac53b0e30e91191d853d961aa8ca49eb70d545154f57964a0de459e47918f221f927a6c35b19793d2626b86329e8b16048754f41a1ee2e6a202c4050c6515be13083d90add3c7e290856884a710941294eb39d663c7a6bfc7471afd1a7684b90131f82420c02b81a90d393cf61b08b78981f18043018c0e9e73136c1694f35894a346a76cc2bd01d64a1a74bc4a31ab13a3e1ad8ad48503160414046838bee1a0a142c2850a691e163c2922495cf12942538ae6917322e43c046c7894a1b1a502ca1f06c2281247ac36117150a1621d88f485030a043b887470eba21b41428f289b2f0d8455748c78bfa231a44bc61b218621b23b7c8970edd251e170894710d9245e1b08bb4811b023448b4ad995b23a3a129c07b04a533ae6758ed91b2d27e611089f89d131154185877c897b2c3c1b08bbe85130a241b08e9685133a2455542818a4216bc1408289097a3ca2759c35b1d653c7e78f8b649e6333a4796c35b177d3ca6290856a9e4b15fc5e34f2386b6339a78fc36115bd3c6e3db85b49e2f1494303857f1e2b08ec2a44f13827604f40c74f0f8846140a2cbc4290b2d3c2e1ec85b08d8f17ec363447d8bf211f42d84f07818e1112781c5871d9d3bfe23083ba9df7108c7714ef78b021daa777c26b0dfd3bae2c08df09dcf0f7c2d84ed98afe363a31bc5810c0618da757c5f7222e3aba75fc42306ed0c263c484790a910566185830902b2041a360c1fd072e1b041ce46f5867a1bd247bc13111ed1ce62f8852b0e7112de1ef84b6870f112c1c34ad395a63afa31cc6030c713b4e26e8577004202341a54ecf85b61daa471c60311c53b2e18285fd06413b0e2fc8bc69d7f2a641ae8b569d7b17dc2fe85f9185d3ae654d835d16b13ade30190ea971b2e345d484e117352e3627284e317193ace553835d16c9384e0d8818e812f007c04b434b9c261032084c1090696073a757c5810fc91c5e1ef87169d5b19548824ea98b0216b24b4c4db12d110e621c87729d4b13ac3f2476b8ed64462751c5870b593a8627284a512252b661b0835b15b139562bb90c69603) (ReplayFast.packedGroup 6 0x15922dcc2d50ba6173c2f985510afa109c16285b90b5e0df44df4f1586ce1232740c33d1e99280e1d6834490b310fc21e88591405380e06a837090b317c42e985ef0aca21641d68bf9058a184242cc5f10ba6173c2f78859059a246268dc5f10be6295c68d822116f537fe8b787249b7308845754d49843a2a6268cc5f10be6349452c822116fd2c6e2fb84ed163507060e0820093c30c5473e48598c960b4442c463d8e0a07ec156863c847f07ec156823e8113022415349bb8be217bc4dd89e099e72e3c5fbc35b19952ac62f78ab0938f17c44e38b9095632e642f785f31a3e040c4e543e99402173c2ea83e894072804317851b09fa42fa4ddc5f10be626ec25389d49403173c2ea805d0935271e08189c69347284c081892e9243109c24a437d8c5e0df248ac51f0bf2028a08fc047023d244e2f989c5171e040c68c49118be632f45ac81031345240e24584871f1523f63038f1491f715fc2d648ef81e21b3a474c2d508f51a1e2f986868e171c2c37748e59e3614ea25cc3790bfa1f9c25c911891c3134417c47e784761f9a46ec2090d61206640c825b1041234622b88cb8c2a04c424d46af8be6189c35747e589c61f92460c5fb09c243a2084c0e90336042245dcac5152608844f8485f88a2217a45cc45705ad22c62c385ff21d5223603c82cb208d221e317818e90f733bc620837917ed005620c801490ef0b2c13d486190c23a040bd8dfe90c305e40b98e0290bb06f4771837709ea00c409b42bb876607fc20c82ba844729fc50e82231405216e10d821d177920ee41d8b3104362ac241dc221043a2a4240cc03d103120c601c807e905703b4090468989aa1a22413c0ed02bd208636982e29033096c03047f1815a01a23f6c48b09551f061db841107a1167601c837081ef167426a814b0a36050c169833d037a03dc09b47bf87b20be23decaa70f770d5456547a9837a4332125c20f058e092a3bac5870ebe0b843ba454d8a9a1efc17647a5883614423d1c05700b20c923c2c5750541005e192871d00ae005a3b6c2d50b691dae09881488e93035c47480608e4312943c2412b8256126a38ec321064a069c09046498c4e134c32446ed88460dfa34ec58710fd1a562c08d7f10d91a0e2d687b70a6519ee1c283a68c4b0cf40f383a68c4744641a7c7890cae3a8a102c34f040a18941ce447b8a4210ec23d8d490a69184e2c08ffd075a0b543b545a99b7215a22c8c4070e4114561568a0089db1d1c91a853b062a11d2246c60309da44021f4c16309290e3e0d681668717060c0b4431d80aa44da15cc211049d09160d484871fe508f620b866a846701e416380ca840310441db83ce839b0fec33d416f8a1e067c1f4415d81ea1b3a0abc03b0465047e1d9846f0791030e0ce81cc8163035c030405391ce1394873402780ba009c0a38027018602fc284883100be01740ae80530bee055c8828781217602c427292252162422c80e8fe5063a0ae4246876d01d2069c08f8201048902c6013882700ba02c20abc0531062009c02e84a5104e02c60a1835b06c622ec0f387bc80a720c40ae802700ba014c05884e509421d2446e81430e02070c47d85150e7a1b9c67989690f82055c45540b18406209c0b788ee80a7057401380c3017e1424101883100a623bc3a484e70ac61e8c06080bf0162017c02e871b06820bfc1c786ed0d3905be38d861280a720c402f805d00a613943008749118242c4845901d1fca1e9401d848d01d2050c0e1823d11ba1c0447d85130e7a1cec37390bb040242d46799225076e005c0b7423d891a180427285130e7a1cec91a90bb0402438c91283b3002e1a520aec027040620c406080b100ba23c40a181c302ba248c3a4871b0ac6188c46582ff0fe2248438082e11f46402c247909a82bb23c441884a511ce1e2c24e8516804f009c4108854804f03f406180bf0a1220c402f805d004a0064013815d023605c440c84e511821d24481908b203a429409f904501aa0e2c18e82b90b2208f484f9065045609f414b85931fc50e2e27286830e3a23720aec15d0fda209a0aec83b0c46030c05f85090f5205743a487ba82bb1ea41b186011062129402f908b00ba4074858848d0b521ea405f8025022a05a481b81a101da0e2c345917b02b91ea63a48831109a129441581150f5120ae41580bf004a05c40b4903702ae204241dc0c3017e142422c84cf063e02fc012889302cd206641d88268407080c401c80310f62062401c35b06a62042376c8bb06e62182309c35b117517d620c81fb0575080e2fa86130dda080c41884a50bba234444988e4863b017c02e908b063a40722fac803106217d410147b386c61eca2fac5f521d120ee1aa88869007184c376883b100623c241dc83109ca208430947c586c61f12410c3551161200e1aa888c8fdb045447247e7860e0c82248c4490921184e10188310dda209c25280c3017e142442a84e50c26017c844805d20361a0c851831d067a2032309c8310dda209c42a84e5018602fc2848203094a017c84585f50eda20ec309880d0b52123402e901c8edb151448945a98d060c7445c88e684071bb44188203109a209c3a484e510a9073606a81cd0b4f47ec1b842038b4e080c37685a88c4720c447e84e509c623822d4c60f017e009400c83430b52420431145a78dda20c402f805d0b4e)))) (q (q (ReplayFast.packedGroup 6 0x12842528b8891cb16e42f788e51a3116e62f885ef0b7234642518d89044229ea2dcc5f10bde17cc25084a50b71244e24584851cf5240e7398f891c8e240c00a48e589462eca009c013079d230e1b7837317bd221e28380bd019522166398c1106d2335218dc449094611ca05ec627017a02e403d8077063521862bd90c690b322147f348299faa40840bc8fe8904315dc70b481582ea073a3d6c8c3062d1de62c08ece862300cc01883108e133a543f746a983ce045432344ff8af21c221f4c57915fd042e15280dd0129030e2f88c1e805b0f043f7402397120f045bb401b805a01e400d80750d521fda00ac0c30bde17cc00a810b0ef22dea00ac0230b9e175424d80c3002a0fa427f81e71226129c55844ff802a0fa42f789790186129c67943e98be60d8c4db81e71e9907de06b8370821713fc011c015027a205400a810b03ce04f46ed803b0be217cc0fb813100460fa43d6822d1d9a36e45068d4917011eb6154839304fa0bac1d48f2f059a035c778837104b220820fbc5f316f60d8c4db410b802a04f46ed81af018617c43d6813101c607dc7a9846f1a36042c76680cf01ae08b470a82971e5d1eb600a813d035e17c43d68137144a3b3440a8d1a8f5b008c3d68015027a376c41481af0be2174c2e785ef07d203247a9810b019e035c70a8f2f0b7e0b147198918821705c400a813d1bb600ec0ab837101d61984746826b1f0a042c70a83610b2520a600a813d102b11bc7a947ad802a06bc06191088b7334bc1108a608187030c00a81e903e6261a1bec9e3044224da061c0c306fa13fe2e785d509350df600a81e903e62d641af895e8187005409e81f303d217cc7a9846f1341005607e862f0bde052c0a1805d0b7211bc00a80c309fe146c0de87ad068a008c42c862f0a36107c2f88b91141e087454d82f106f91eb6317851b037a01742f885d30b9e17bc098833d06562e445cc8a0f10522d6421e90bf172e0b8440a8b930aa20b1479b44ff802a16e407e81430bde13fc098877990ea2e3a27fc5b9002a030c3bc85ef042a03f40a1805d0296173c31685d5068a008c27f8875025e125420f82f1075a0a8415380df0e7d13fe02e85cf0baa2e3c097849509fe1ea23bcc5f10bde1de42538bbd143a087455447798be20bde5098bab043a2a7a061c0150b7211bc07e814b028617c43bc80c305ed1de62f885ef02620cf45c88875141e2d645c7843d172e0b8447240c3802a03f40a1805d029618bc2f783450046030c28d841f037a0bc4317851b037a01741bec3ad06ce18bc28d84df0bde21645cd88c91731030e07e81430bde052c00a85b908de17c4061837d17662eac59785fd0ef513fe26f85ef176613fc1788bb519020eb21bec17101fa050c01185ef02960d14237805d0b9e18b42ea84a710ea04bc24a837d10c2373427f82f1075a247c151437d8bde28740b885f11bc63b5492c804d04623cdc1048920818711bc2f780c312c6129c4b640c3804617bc1a280fd0c5e0654443808501161eb438c40158b7211bc07e8143029618bc2f78779068a008c0618195110e1c6400a837d010a022c3d6492184b23be23d6c05d0be2173c2ea84951daa3ac46f18f79250a0a5c11880d51e320eb479b82090556192c77c8b1b1f050df62f882f7845a3b5200ac143110e1c640da80f50c5e065401185ef02960d1402e85f10ba6173c2ea8015075a12543d682f706fa38cc16289118c2215923d6c4ff223d11ae4fd8a75160900560da83910c860aa41688eb11df23e0c6f18f7901aa095c00a40c38ef211ac07e8143004617bc0a583450b720174488812f0186216408187ad137608844d147ad8bde143425389bb044224d2061c5ef0206030c25383551335030e182810301fa050c08e814b124217f406187ad125e0c8c1b389be92430c142f7811d0c5e276c28d89bf09be3c544f640c381fa050c09783050bde052c1a2839300460414081805d023a17c42e985cf0baa17f43d68323064a0d9c11a823b075a26fc06189d7045a184449082f092231de423585b9020611bc4968ab1138e17f4110877a8ef303f40a5814302620cf43bc835b12211de607e814b067a050c09885b90bde1de4253897986b6334a3bcc0fd02960cf40a181310b7211bc18a862f032a01f45fb84310be225e45338d05199a10f46ae82e10b6a1de420049798f1a0d6c656478d88021e3429d446b8b72040c07e8143029618bc23587191e2625e24dfc5ef068a0eb4097802300ba18bc2e9851b01ca13ec0e58bf9058a18444df4c1f852e08b2061cdcb1d3e030c768446b8bde11ac253835517d111ae07e814b0bde0d140a1812f0046017442c846a98370dc48fd81d690b318bc28d841f10b12c6e12c801488d711ac23785f10bde306c60f8b1b184116e607e8143029616e47048e810be60d545ec4e818be604c47404e098be62dec0988b288b73173c2f785f30baa16e45bd8b89092a17f426f861d0f0242ec5c5910f06f22d022dcc5b90bde17cc70445b9860a03f40a1811d0bfa18743c487810cae43fc192832306ce16e26dcce930be217cc6dc89f49d2717c42f98e928b730c640a581430c5e173c2f985d506c60d842dc84950e323c4c4db45b98bde052c18c8345075a08d40a1802300ba06f42dc8f1b0be61b7c4fa823b15d93c6e2f885ef0ac926fe2f885ef05ee) (ReplayFast.packedGroup 6 0x2dce242848720212d8e0dc8423224200c47284b4d812215ec1a5463b8bfe138c31d4b35894e43d256ac215185d2b061a2814495631a8c8cd870a955f403c5a94a0f85fe0a7a069cc4b094e3132053c0d3014d267e1b1899e891b137c08e848c8bbf177c24d49e786c6279a4fdc9fb141d2a96560899986aa0d8c4cc416782ce0c0250cc379244927fe1bc91009237246c5a1835912bd246e1b18355131922662fe85f71821211660786091865210e6a58d829083043c08b80348e2b066438a47e98bfe1fa20b7c03f02dd20c620b8ab08fc7180474240f783e603da3cec02f0f391e1620887e286bb09f41ae42fd81ca0bf22cec0cf0b3916461798784847b10742c84233890a08f202fc05f0465130e30c84c2905715d47f84815830e36e2407c17f1b991f9e22b8736829f06d40a7479d803a2fea302c627101d130e2fb860481f3130c07c479b845a08c410588988e771304669471581a22052385c1a110551bce14188308d0f06dc39f42cb859609d22eec5dd13fd0fce0d5863507e5192616682508c170f04253870a87370e6c609405380a648aa2d2c5750d0d0d2626d90fa80a70d245d78649172a014c25285a51795014e5e685a517960d245d7864900a62e522d2c649172a2f343008349175e13943058bc90aba1692324cad50c920d245d784a70de519ce30387e68c931bcc1a48baf0c162f24310878b093a144426f8bcd09c619cc5d1460b955e182c36f81e71095182e4258715172a0d245d7860b174619242728bcc8c930d2455785750c922f2c7048b850e2a2e543208bae8c171c545ca860b06922ebc27085110e2a2e541a48baf06ce1cec85d922517991c561a48baf0ac62f2c38a84a715a91c5655782f30abe2ee44258563179615d42ad8bc122261e0c3a38761042a0a9c0488b730e3e43dc5c246f38dca2f2a339cb4d08be34cc5e58de9178217e43e98bcd166a0de42c3869a8c8317ec25390e88c170d245d784a50ac62f2a2d2c561178228642d28bb889f7045c16c434994320d245e586731782182c21e8bc91236137c5e684fb166a190438d8b628c83190417087150f3919ce21e8bc91236137c4588bcc8c9b17fc2d2c5870f36354a27dc3490c9a2f2a27cc6730de50d261a48bcc89ef109c2d243499236137c4208845223223243c183670dce2d341b78b63108607bc1d6835706922a9427b82f109fa13e46bf44f79236137c27d84f71aff2e5487c8ba295f73e142d64af989ae491a56dc51f11f9246e829851b123607cc5b1491ba0a6146c1c9891a890313542404ad5970a43dc425491b83d2246a557d269154927de4fb8dad0b1e36c24fbc5810b0e36aa268cdaf1b6a15fc6d943eb89a215dc1f5840c8fd314942c785488edf16046bf87ee8d371dbc2d646838b0e1a0a19ac0710d35084619a8337059a08423aac7551faa3d9425087e913ee158457c49f78fd21b942b08ada8fd3128456a833f06861fa414889f715362abc3058fbd04762bea56ac4a11d1e2b543f44e8f9d1e2a6a56ac4a115aa3e8c1ad8aab0aba0d045518a9106e61dd256acf7915a93f567ea84a71ec93ef61108fbd0d6a09723aacf650eaa129c7eacaa9159b0d545664fbda0ae11bc29a4fa9860e1df23aac55d09423ea457d856115f227dc1708ad5067e2abc11d8afd0eaa088454d4fa99ef20b847d1c35b13dd3e163b9858b11f93de63728fbc9ecb2a647a6c355157d3ca625288969e2b08b4118857525213c3e1aa8a3a9d2b0d5451a4e939eca2f3a740cbd106aa329a32cc4490bf6196273dc19b039d059e0b3816d03720be21f2c41507c938ce2c08f2890f30cf443c44ab882e143c24283cf1bfe12aa04fc6ff0cc20f3c04f837082df05bc8fd8e028e8303ac0ab441388261d0233bc0c7016619da356c6ad040138262ba86ae82d303c40b44dcd81e206b40b44db981b63666025809497df2f6c5f747fd9a96366229ac7470db21ff429a4d49973e284454e8a4d1741351e1e08532948b29144364d1b809e051a239c5c308e534662bd82a69a0b10742038ee299f3351c2728d6c99a706e47874cbd8bba17ac19a4c8185e60ea2341c51f0d0530be2bc82ec983f0c8c243910097f30f647ba4bf789463892395c5cf0e552c861ab8b468f0f06fc28447338bd2176c19946bd85a21e1a1c5c0f1071516ee06c8b2085fb0b142dd82fc87cb0ed41f24583894a129c65e436d80e2015401e825b04fe07f4030865f0cce1af436a8733073a0b94171836d0b06132a172c2ab05c92ef6125879505490846108824c85cb09fc1724b2185624702466c0e511992bfe0728afe963709640584aff858a485255dc6930e0e0f52278d0dd02490fc6242823d09e20fc43814ab1891e0f520ddc1bb026d29d60ce82af0995090e8a2824294cf0b2c2128377006609ea527c4c1223d021604281948e630b4c4498730942f337c2538cc086bb25e41ab835d167921ee43d8c9d06d230ba507cc2919d20da464a49fb93f62fd41bc8c3e93f70dcc1b78be093db21ec1b9836f17c5278e5278cf8938f2fcc1bc8c3c8a97147c2a549bf96422c242538af293772a5c1aa8abc9347375c1cc8dde92f30d6c1b08355157524de49b9051055e415249bc2ab056a4162490c187124124be2458014810f033c04349218096046a48fca1706aa28da472c0150b7317bc2f985b911ca)) (q (ReplayFast.packedGroup 6 0x18fc3c44cc5999e128c6624db9970e0d546304db586ae0d845a74db39b662a641ab8b409b670d847a64db19f021cba622c869188a2d92434c35310d136be66f835b175536b64748c3f06aa2d7a6d5c5810fc5369e0298b611dd62f1a560cac10e32063a549c18f0e32050a536ca6d00a51a3e14b868e92af2a4c4ab89389b2b117c6f449c59426129c506495d938a0d944ae84a712c5255e1ab89569b170d8c72c4d03894e128c5c7493b86c6340c49d4d839a5a128c6ae497f86c625fa6bfcbb1094e2e1a4d4cddd06c638e2420c8411ce226a26a2c2ad0e91237e6a288de9ae72eac67cc4a7170127b61aa835b1881240648084a71d2d21ee4f6887a911b39844464c0d8bf23032649ccf909c6324a6b5c36106ae2d2269bc359158d34a669b84a71b1d24961b183611249349673a8b8298ff31fc4928361124d31fe1b1836513dd1d5e63f87569827304c1ab83551521304e556836116452a8609786f6952b30842538c0892f3304c5a4835715410d764bc835d205e2a521f9c41b07e52a4e1b28359152534661e08cba9a070d847434c0d8bf617f460648ed91da0a8262cca5915750c06180870098af1eec6244c4d966e0d545f34ae9a1ee04540f38ae9031d31265538357169d311e55b835717cd2bfe4a88aff06ca25aa609c35506c22b124fec9fd06c228525e0c1bd0a05242e3e4890a962f0134027819495ff0d844a84abb95460d5c5a54a5986c20d5456347bb86c21eea3dfce5d09be1efa30fc61f0f0648d436c8dc9062d295e1aa8a2e9437031405982fa94033c3c50d490b921609324f8c0b501921112443cabb110d26e60df85069247129c2518d0292170b04150412d867a0e1409683309213315c2528c58920f40a45ac49019a52129469045838b06332c2518cbe91e338844dc48ed9c9a0a8a474c35306b62d22266c4cd0c6522d619e88b491c72c5c1ab8c9c91bf2f046b5430188b2133c0b380f10601236646c835506c227c246cca0706ae27ba460c355143d22de4fc8a1091570be431785ec911b3cd4692488794ae129452c48738a1206e4180486f8542304c151480b8bee202a435c35719311906272864090cf2efc432c355192921561878d72909b0d545dd4847867a13e2420c35f06c62d7a41bc385019503062fb81d106ce03049134811878220f2406d0ff1d9513d627a8bae9017138c874473589a61cd2404c09109ba064231fc5810c7d13e60f7886309f22be20e8c1d11191037615082a501ba0bfa401c1b71c25118e26d8893022a07a428d84bf031d006600c84628ff3006462647eb80322102343c0190d0d13e600c84f88cbb006432e47df80322bfa35ec0190d791bae00c86ea8fb7006444347d780322232178c01905e11f5600c8c468b2f00642cb47d180321f7a39fc0190e7d077600c81dc82c700640b1464b8032192a0e5c0190395032e00c80ca8f8b006485f4035803200d23d9c019216d1d362e38d468b870f0430585c10b861d34299471f8f121f541d646ef8e3e1bba3cfc2210f3d1ebe2bd8091054918fe32b88e90b5d17d61aa8052857f0c9c125420381c20afa00cc80300320d0c00c8d8304060a422efc3b3079113161d985f4803300643e880190fb5075e2f585de83a3137c57c411b894a230205fc2551b9d00a60e4863e804f08ec4714019804e10f44018019067a360a00cc01910e6046c3d7802910ca21cc40680bf04421faa014c4d710de00a42f886330af21fe443582db1a32155c433411b8032046c6c1833d1005046e1b1880c817f20dc401405d85b6226a012c1d70136074200cc01909be200c57c84811afd006640188370032045445b888b0f0242ec01287c510a9009688783790f66204200cc0190f061e64445892322020de44554019900620dc00c80250236135c07e80290db201744268305062e0d84110880b09fe242202ed2350db2200c41b8019004a046c26b80fd0052017446c8847060a0c5c1b0831b04422024476890714021f5a02ec5fd100607cc18c80bf00ba23241b384c481830b5444d405da46a1b6402e88df10aa0c1418b831b042a0884478890b117e30ba05fc803018202fc4808c489b07200c02e81f3029135fe40180250032046c41b4d6589620dfa68cc5f90afe10e2669ccd32029220e0488d18804f080c02e80271106125a6a7c09b06e12f2688d870a8613398c28f8308973b096c7db4af799a6404a4a5c94b1cfe2a824a8c95106c62a9a574c71902812b9e26d82dc939f2b9c57b84a315d1271654f8859894e2a62235d27d053d0bde23582f6905320a442c44eb939e271427589dc905320a40bd81731fa52e365c68bc9173920c60068fd0824b122c09244f18352123c278883087ab10641ea48998bf62262699c4d505b916567b0859499a7334c24784872155334e856848b215d313642082d8879b11bc02383cc989717ec794446388ca118c01a4abb8946129c532412588322aec0924473a46a11ca2b5c61d0f061d7421c827f0ad5304e0268230933f38dc1ad899e97f70d641aa896c979b34746ca8d65094234fa5e5cd871aba13946d3426f83fe0acc1374425884a0dda29bc51f044214da5e4cbb509d62e3a5e0cd4f1b1524f61b1836112792ee610e822115552ebe22f849897472e6c2518b8a972b106434f49f7a1ba1c2a268c9f709a12e163c28f610401) (q (ReplayFast.packedGroup 6 0x28c2fe861d188a0d7c5fe41558a4229d443640a38866028c1de85fd15c20e6c75941198a4a163c47e40a382aa028c2fe861d0f0242ec5fe8eeb1889028e2af8119014605543f383bd0e120d6c2fe861d0f0242ec0ac8b791dd62dd20acc5fd0c3a1e0485d87830e8e00b40ac8eeb17750ef621e80a282b317f430e87830e8e00b4796415582b205544cf83bd18ea155c2af85fd0c3a1e2423c892a877b26842fe881082b3028c08c83bd02b10efe32b8ea8877b17f421e85570c3a1e0c3c083bf0eba42ec5aa8cbb197232d41de85b10c6e0c1465784b311890efe21e87830f121e043ae8657077a160c1df8ea916ca336c3578cec877f337467b8ee719dd0ef63488c451e1627b20acc0a302aa09f42fe815919662d546558cbb0c3a20f429083050f061e243be865708d210f4754882282b3028c0aa85fd087a05646748ce7073718741afc5810ca905663bb802d0735055605187e70231028e0aa893f02aa028c08c90f715a6129c56c4155877e09f405185fd133e05541af835b06a6388430e84a70f12268423c815912ca155c4d4855f124e3c5c59541598bfa18743c1875d0e8e1e9c290883d11d221b20aac3bf133e028c08c85fd134e129c4d0845709f6055463a86fb0aae2b7407e810f135218743c186d90eba22f41ef8e5d136505561df80a3134e129c4d085fd0c3a1e0c0ac883d0e4e05520acc35515e105564cf83bd0e8e21b4024827d1be21d743738959102e2d6c1ef815908aa055486043bf8bfa028c08c90f7077e18743c1875d06b60d4c44b87b9134a155c6928961094e2d1a4b0cb7d07be16c42af8d7e912f2dac2538b6e8f7317f430e87830e8e1c24253802d1b5d1c261a9835b16810efe051811921ee17f41df861d134a155c3c08583094e2d7456a8ce08b071e2423c90f70b050efe2fe8a170c3a14843c187470736129c6a38cb0873739ac5ab40a386ba0efc05185fd0e120d6c710839b0abe2caa384c3bf04fa028c85c87830eba17f41af835b06a6267c42087a70a421ee4384889711d301241de872712c20f7c74481588d5f14942258e76877f1abc051835b077d1abe2af80a3023223a41a9835b0d5e2cfa474c35306b643dc5a046af8bfa1bbc47440a381460d72185c5790d5d028e18585fd0c361e2423c80a30aae157c4954add899e22e256ac5251cee112c66b430b8bfa186c3c080a302320c2c6e689a514da112c1e585250aae27b2560cb5506aa30d2536cc3b16b526962bc8f6e917b2d6c45e8df50dd62b52185d0f71f99028e1ae81190bfa0c2c0518c750f732684377899e8147028c6d6430b84fa046487b899f10821c9c2fe8709077a225c024861b0f061d7429087810f720d8c1ac881716b60f7c0ac845506160f2a3dcc5fd0e120ef444b80490c361e0c3ae85210f7225644d28355118e0f7c22a815893572bcc2518afc8d8334c42518d6082b31b2c78f86c3056e1b0208ccb5902b204644d58ac1135617f430e878121762dec251843d15ba2e5a4d5c95f12d226aa4d7ccfd094a33ea0acc11902b226bc5ac843d0bfa18743c090bb0c320d142ab8a6d0b3e369c2bf90a6935f26bc0ac811906b6155c1a98b4f0bfa18743c4865711f60e6c5d649af8abe05621dfc5fd06a621a41cd8b4682b304644d783bf06b605645c884a3170105662fe861d0f061d743a38521107a43143658049042a2dfc2518d4716da05642b78eb896ff17f430e878121762dee4af843d170e2b767758ba292bf340c5bd84a516fd0efe4d78119077e2d6456e85fd0c3a1e0c3ae85210e12225c365804902b317f430e8783246a1e041af89a10f4e05644af43bf983e36b20acc449077e0c6c0ac83ca983f26bc2fe81190c3a1e0c1ad8897042a1d74290835306ba15bc7094b5986b604621cdc39b11352b06231905c935f04644b4905c93570d7c71084a512bd24ae495836315822d920f6c3970b7504660f68118925724ac4d78f1713552b065048f1716c107b60f685fd0c3a1e0c91a8b5909ae07a430c8ac101fa0c6c4834b5988c63f320f6c1ed12d23f3448384490aae2d642248b611b9a23125acc557060a0d544628c408b07157c6638a430aae3c5c66141ed92d207b42fe85830c361e0c65f8ccb19be11242908fa9187907b62fe896916b2160c1ae861b0f061d7460f80911982333422481ec96b325a42c18dad0bfa186c3c192350e8e21b45ac831506aa30dc30d8783246a1bbc18d8cac999f1aec6674ae781fa2b9a710c35f1c95269e72189a69b9b0c146e64adf86c2014a101c88304061eba4c3c35f1ce1208e30d87830e8e21b410a85210eba208c2b78ade9047331c3778cb88233261c4114111823204443754d4584b23512709cb410dde2cfa6f8c3631c55028e29085fd21ee37c40518b5d16aa182c5ab4df194861bbc5204b5996b22d545fb8b568edb1db44414ddd991e1bbc6284a6d94da37c45e849ed93da2d826e6c307167931d663a8b5e983f225c2908a75842a15ba0e6c0cf0399170e25385c2908b17ec42246f3819e1bca3cec0310f3926de3148273854e09cc15246018c02307a466c5bf11990db6155836c839b01140e6485d81b229d21f8c41707e11cc622e87309033035c40c42b588462172102c2b50409145612c85148adf1ebc2b78f748eff1dfc02948f191e2129c25289b683bb07740c74dc9a232) (ReplayFast.packedGroup 6 0xbea2d7c93d0aae115417982d5112e0e8c2d785f70bf236f45e345af8c361e244258aa50cae184c2d7857f0e120d6464e4897916a07b23cccc2f0a5e3fba3bec33d03e61daa3a8c33d19011cce19e811503ce052a364c00f073e056a33dc98100a512de4ba805288fb1534399430189020c042c244778986186c3c4865707870f0c62b445583da0cf444e414582620512229c79906ae273a1dfc1e7067a1daa0edc1db0cf507b623e896903d90ae63a88ea8843f2ffc3098c0283db07b423e82b90abe087c4d28c4d0aae271c1aa86c917c50ae623e85f109ae0efc10fcc1303db11f44b482b9043e07b422a85fd0c3a1e2432b85ab0aae114a22ac55f14be2a1c5468a5314e212dc53c4453923e26a434e88c087870f0c1aa836114b223ec56443c380a623ec55d421f88fa135c2f8821f077f15e44bd8632857328bc10fc8d903db11f44b4855f12fa11f42f883bf0af207b410f897b1e920d5450b421f83da0efc2bc8ad31ff211f42af897d060a17f42f88c2f0bce17842ed852b1e920ae444b8d1d09060f0c46d8d391a4634d41ef861d118a114c22a823b0f02413487f821f042e005a1e1c4a71b2235c470e8d8c83db0efc2af897d185e14ac0f6835513d907b62fe861b0f0625f418283bf185e14743be852b0be215e4569847d12f62b5c7a4844b15b207b4685840f1a1107b6227844d0bfa0c1430d878121fe1e8c3c5849d0f12195c3c192350a7e1b6423b83c308da0c5c10b85170b6a16b428886cd033e1e940f64ad99ade103c6b6447788ee0c548314ad788fa0efc2bc85f112fa2b4c4bd8f490abe17f430d8783060a30bc28e852b0efa17f430d878908f22b642258ad71a812b666c08d7d023235e256bcd271016348a50bc557142e129c4f64ad58af214bc375808b20812b4e51783be94eb0d543cc4a2f934a11f21dfc97d06c225f42af85fd18ae187493283bf0f1126061b0926492fb17f42af861d0f1211e432b80530aae25f45e88119178525f62078ea9178d25ee2f08c2e877f0efc3ab4977952e0d5c59f4975970e184c5c54971974a184c5d4495580a63b0c3c48757157611e408c452596422a7a23ec55f154a28bc292895506c62c9c029836312e217c42bc84cd165a0f7c2ab847d166525564c1895512ea24ec2f88579099a25ec1ef855708fa2602292ca2f0a4a25f44bb8b2892fb25f45178363165e014c25386210f12195c47d8557166525f6517898312fa129c31087890cae23ec2ab8980945f28bc1b18a49109628bc2fe861d06c61e2423c8f1706aa155c4ca4a6983e6184a523c355132928be02987f7081e28bc2ab8966945f0d642ab8b4a92ef0d8c4bb497186ca2a424a8c36312670d544b847f7924e1fae1ac8a068a4b24cc2928a470abe25442ab8727138e29a425287eb0c6222e46cb47eb85da0b64296852f0fee1faa4e3cb37164e2ccc02989c7165925464a885570abe28bc499894f15fe103c52c4a2f8aae157c4998a7492a324cc63f45258a4a24ce2bc8c2f0bce14b429784fb145e1fe2463c363126514962af8ad318fe2544318855714ea0b5c22388c714b214944a74ad392763a1c54849518aae17c417685e70bc2176c15c855f18fe1b4416a85fd0c361e2432b8a7506c216d44a84a7580a62bfc2078aba94d30d8c4be4a4986aa24a2523ca470abe1cdc2f38c2f15fd291e26a887d090207cc20f88b90e4e155c606889b05aa0eb44abc1bf0a1524f649e89569487362c7454a4186ca0d8c54f4a3b86ca0d8c54b42478372032a06ec7c9048e037251cc40f157128de0598f06941f129c57540bb80f201d405780bb141d28be03c810a93e327c456b428d85b60a32516cc8b18c612846384a17990a230e2078c868d1f013434746c997ba2f5c46186c917c927b64f68c5c938f14944e349ed98be31842078bd893b729245208a470b86290a4e5ca2f1466182c51647ff8bfa0c1c3ff49c78afe0f7c2d449c19846301c60e85c317fd222e6ee8c5e881f222c2078f16935328ec51c88fb146d1b261ef86c8933f267c68749a79c4e34ba4d0c88714f629a42508a60933f1284683496593b6270425089ca92c30b6c21c495985f60eb2495c4dd16991efe3df8e669087210c68a490999aa128c66445498a3e152247eccc709463342461cf8717bd1e6648484a3094e31a21b4c3691186271a1b9ce670b1e41bc3cc436f86de0de41b98c3486df2f5c1b78bec91e73e9465448239046336467a4369991a338c1b48c20910b22145f7837917b630e2411cd4117e234f240bc823102d042e08582a0917b22f469d48e98146278a266c627099922f61e08d10912f34342538cfe8f431e846ba4843878234fa411cc931af613846b148179926363a3fecd4b0ffa210c2708d6890233af430e439181660e42034c199033601a440381e48da31b444798fb304b2416a368d071173a413a003c0d7055a0b8c36891e52416001a3dccfb91f9e159c7e547a7883e146a34dc5810d351d362c0857f1ac51c262bf91c68d5f03248f944f58c2a04c427a46558bf617dc7a040a381461954592835517a91a465ec8bdf17c2170c5eb465586b618de1a98b2285b30bb42f382d88a671d1c91a85330b07171c23a40a381461562234c74d09d90ef62d685170a2216d43d282b1033e45a21cdc4a30ddd0d7e2ab8bac82b301e403a82a48147))))) (q (q (q (ReplayFast.packedGroup 6 0xffc1e080f688d3014422ac35506c6264a1efc5fd181100b6016805d00a22efc5bc83df08aa2ed42e18b8b02e2214c42b839303ce0d2487b8655029a2e6c30e86c7094a1e243c58ba90cae127470483bd17a111561ef802d00a22de40298bbf08c62e2c1e0883d108e23e21efc02d077f25bc1cfc35916a5037605a80dc872329dc52885c314b903761c883ac805b037402e839f077e00b4029896922321e2432b84551d522dd2016c3bf00ba03741cf91190f061b9c0f784d707be00b402986130fce146c5cb872709be217c4b843df80ba03741cf81ef077e2dd43098052805b07bc88c87830e8e014c01684b6877f017406e91190f061d1c3c4857505e6014c3f783df08f6163c2ad8184873f44643c48657073e014c1ef83bf00a50f7e88c87830eba1e242ba82f30b22382423d82610b1e1b0c1ef855b16e10f7e1ef855b1741114e5a5835912cd0e7e1cf845288ab3aa45d885c3170d114e0be8a6f0b862a2a1cfc43d073e014a1dfcea915490e7e5348aa482fb256c1ac8b3e81bb01740be805122321e2432b80dd03da2eec16dcea900a507b6179810e83a33aa4647417d82fa44643c090bb00a22cc45d581d101ba43dc5a48a1917210746028817d1756017441c883522321e2c24e87890cae0e4c6b980dd02e207441de8bba83a32cc488c878121760bcc2c88df906ce1afc4649035244a137c5cf8735172105f602e805101ba03ec0608bba81f707bc36f836703a1037602888d280bb01743ab40bb8a6a03f4699405d81760174399893c8177017488c87830176014406e8361073e0d8488c87830e8e0d54110853b157e0f0455e40dda2321e0c3a385f702fa03ec0f68a0b01ba28320f6d1190f060d5c3a3889f16820f044bb40fb908e03ea0c2cb7107822e0a0bec0fb22321e0c3a385f7152e2a6442380dc81f744643c1874718fe05f41b0836301f505f688c878302fa2a5c54c8939030a170c520417d8e8e05f20c2d1190f0648d454b8a9917ee1df454d40bb80a2441c0288d6a815f0d841ab8b5280bb017449e84db03d9017602e8051015e281488c89fd0f060e7c1b08a0b1426170c50640af80ba014405784bd017623d479e85c3122d02ee5848ae50b862bca057c05100ba02bc2fb80bb030a0d8410e90c50a3a0efc5b78b6b0ab62dd416d8ecf0d7215f411a86110c822db21dfc3610bee44643c187890cae1d1c06e855b170e0b6c2da418580a244643c187470bee3d944dd80dd8c160f0417b853a817735ac06e817122321e2c24e87890cae0e4c05d8b05100a20041de855b161503760c290f080bb017402880dd140a44643c1874713fa0e7c1b08a0d141600b4029439f8e8e27cc4f789f504db0f0423440f78b8e13b202ec05d073e03dc13683611d3109b607b826c873f017402884bd17720efc1cf889f11ea0f0479e43bf95722b9457985fd07821dea1cfc43b0f120c0630e836111f109b68f6895280bb017406ec0f71279017602891190f061d1c2fb80dd1ad60d8444f826d078210f402e8b7484db17dc21e805d170d037606e910722321e0c3a385f7087a07441b3922705aa226c5778aa715c60884108c3c10a75037606e8185a2321e0c3a3894b06c205f644f836514860f044ad40dda2321e0c3a390f11486037407dc5a1128214ea06ed1190f0614fc51d83c10a6605f420040af91b2014405784bd177239f447140af815e037407d821115d20612108c0af09b624f207dc0af00a2084426d894a81bb02bc06e805101f608440f68185a2321e2423c87830db2061449d836104420d8c6fa89e1129906163a3818515462a4408c894e842301444a581eda1ee04540f38a9281f744643c1874709b6133c4a580fb06c206165268e8281f703ec11083631cfa253207dd1190f0242ec3c18747153e3524551863b09c637641b38aff1016129454d86fb027e3faa07bc11501ed03760578463127902be07d8ebd00a202bc3bb80dd026704cc094c2f70252129c4e2836113e904ce29d87611a4a34a488c878306c214d42378aec82530bdc10e822110b102be46c80510c3215942df805101f602bc0f38117875a192436840af815e037408b89251389045e4ae8a43122a045a057cebd0c361e0c3a380af1296290c1e08a3b0b421d844da40fb887a014430c8564815f186c3c180af129503766b983610177283c58240af8e8e1f8429d85a106ca34da028c051060214ac61740518abe09b41808579015e07b461780bb01ba178427f8c2f0a5e176c2f485e70af20144375812901f60cec0c28fef0549022e099821080a3022c089805081bb03744854301815e0d7216cc4570ff109b6057887c822f129c1b189d6815f155c057410f867a09b2057c10f12d202ba088c5e702223ce2087c1ed015e043c08b8579067a0bb42a685db0a5e2154820807515a9045e08b85af021d045e0f68879015d043e2af81ed015e211c1df845308ed02be2ab839f060202bc2bc893c815f157c16c82ed022e043c297852d0dd643640578444873f07b423e874d07460e7c3b584c305aa157c38484548e9b11f449e85af8af21e64150447d8aae07b419e83a9127a15e423e8c2e88ab186c3c4865706d716d4552430183da225c1c2845509aa22e4393873708b60dac18044558aae115416a81ed0b5e157c3be870989862a9421c884b1046128c3a642fb887e) (ReplayFast.packedGroup 6 0x41dc20b907c83ff01640ff43358c6a09c2159c6850b4507fe0ff82b3066911de2718476811718543ea808b006911a62bc852f044e0bb21f4c5e707d21eca1ffc4df1e890f7e27285110e96354a1cbc4dd0aee40021c2cbf90b51087645b89f9043a2a7209ac385026a0cc2191cbfb16a20d8c4cd430186022aa41ab8b5086030d84566408d83ce0232142cbb310ea2e2210fcd170782350a0c7c923135d05f62fb8e3c82671cb402941298af60a64299412780f201d41514113886202ec4b481270176044c30c805d068a024413e83f91fb6021c7df412780ba049c2538e051c161492093cc2b182e1492089c05d06b9034e64b8357162103068a783aa80bb02ec060805d0d5202ec0f3805d0176118c06940e9a1ee02ea069c05d018202ec06985732192045426c40d38182034c074867b0eae15ac3de85810e3d03a605d80c109ba017408a818f10061cc202ec0bb03ce0172069d1190c4218742fe85c480bb02ec060805d01a6174c2f0886081a702ec060805d012213740c880d3036e1afc3b485a281a702ec06084dd00ba02442bd80e9032201dc06986190a62044c08b8127074e2ef44888e9b0fbd049e26e86470af604ec864872b0935044e048827d02e2099c4308def0b26388a074c09109ba064417986df0d7e168a02ec0e900ba19ec62b811306ce049c3ab411381a6017462b867b0c32044c094878322320c044df41298a621d1c094886c8227148431082850e3e1604144405d8ab6034c0898ebd0c361e0c3a3805d0266236202ec86d00a60d8402e41338a6220ec1108954822714c475e877702650236089808c822f29d44af40e983ce02ea069c431018300b410a80bb072e030406980bb218a43dc44c40d38b8218741ff878281830e5c19180c106aa034c016821501d2148408b84b681d32bd410f40c1872e00b410a80e9017607bc1aa80c108d205f42fe90c50a423142060c0bb07be43142908d3d018234e21efc5f707bd0e5e016821511f21dfa191c323072325a405d4323805a085429886210f060c8c14285c106aa1d1c436888a86d700cc6334323805a091610a86210f061d1c11cc86d00a508de3c5849d0f12195c3c1853f0d9a0ef2074c0bb0a6203a426d85db22461692074c5ab017617a4179802d1bf208541b3843d06d614c42fb9119217a23243c1878108361d1c36c90ff10da0e4402989c1060a3b2c6fa8e7d218a14ec3d18323047208dc02380e90a4616643b3919b072e091446b86ef119d12de25b8d1286d70dac28e45e98a62176e116802c8b8b308454a84a50cda3042292cb47094e2d02137c6c504dd0df61b1837c83a307441df40bb8a4a02ec0e845af86c62612292c3bf017724f488c8789017615ec425863f0a4a2a922b5d1190f061d1c1b080530a4221b462485f70b0215aa292c433017511de27289c2843f431414285fd152905f610f8c00817705f405d847682fb05f405dc0bb06b621c405d439f86ce203205dc0bb06c614941cf80ba8a4b02ec29982150bee0d8c3bf40f78ab62d2a05dc533042a17142d780f70176254473e85fd0c3a1e0c3c4878b0a6a195c24e80fd0df627744f289cd0ab6129429240bb8a6608544c285fd0c3a02ec3c140f7926617f407b861c8b8b25bc2d7c5f70a66085488c90c50f06148436c8053130637d413680fd137a1c0437d8d3313a2272408d89d88b4342ec87f8600873717ec1cd4475878211d2299c02d10f914ae4ea8363175514964f587c30f8e0ef228ecbb51716170c5bc44ed8946298a267cac30a49131e24188448987189c28084311d22003c216895683bb135c0ee43f3857a0fca25ec62711550db606b836c832b06440ca80f11ff511ee22a88d285930d6449340fb86c6292202ece7d162100b6016805100ba11ec16480fb10ca3e6c110835524d6323462590f718e503ee23d805d005a0dac07d44b79b26170c69e447b859225a402e802d1f360b2407d805d005a3154110835518ca11a61e0826d0a761e0c3a7861d098e171418b878d01fa01f4352436b98aa0d5464685c318c90b2602e802d03a30d8c1aa899c81f70174016805110c90176016805122321e0c3a3836b00ba03ec0e882c908f644643c486570f06045c754923304420ffe5738534859344643c18747140225a408b84b683a349d488c87890cae0d540e840fb86d625a41b581ef00ba44643c18747005a03ec164826d08f50b261648a5d0c26297a164c355044221b462f40fb86d607bc02e802d00a20d546488613191d01761b5805d01f616942f18892822f44643c185f704da0d544e58c6d18bd03ee028805d005a0dac2c880fb0aea30c408b87cb05e644643c186d90bee079c08786df05921abc33e835513961a4411091111be90d266f78f4304b63b7a08bc05d0b2200b41b580fb05e601440f3810f0dbe1afc1aa8349190628d462d84a70ab6045a1b5d1190f1612743c486570f0600b41c9805106d611a41ff845506c60d545458aa51c3224a4110853501fa1ec41de84a50df62632234c02d08d20d8c1aa8929044239f42ad899488d311a4016447b88f612de1aa822108fb21b4628447ba2321e2432b8a531d522942136c74704d90dae21e91190f12195c016805103e60ffc24084df11920d9c1d682d506d50ffe22a83ff08ef0d541b1898887ff446407bc7830e8e0d8c1aa898b1252)) (q (ReplayFast.packedGroup 6 0x18c7ff80ef02e206d40bf903b008a0fec83c8fb502de293c83e4045808a01d47da406380c6122c83b4063809613e40b8807f0e06018c83b407f82e2012c28690db07c21c2c73d902702fe40ea031c3b3008a143411983cf040241f4054841920f2146483f903b1cf6194c350827d23be0bf4040906b07f20a0c533906680973bc477980630806012a03ac59d019e19e2025c07502e2018c20e8039088a012c7ec85bf1f6a41ac03f85928133257c142404b80c61074025407580c600e403a84071b3101d67da8fd900da018c20e9075007201542ce80cf0cbe47948b7907b20ee08cc83e8075088a16fc2db906b20fe0ac420c91c10cd6065c241902c80eb167433091df019e41d402283f906ca021a031c07520f5012e025840b0316018a03ac0ed1f6a41d483c83b520ee104403a8fd90b3a0fec053865f09061214264907d07c6107c0de890e80eb41e483b841120ea00e40768fb5007e01540398075013205c40c381832076409c06a8e0302de066432f907d0996107c0de82a90195026602580991d8e03b683c907500723ffc83d90771f6a122c01f80ed014e08047ec87030e0e366486d866907f21c2c7018b85204e40ec25881ad071503b683a803f02e207347ec8187030640ec8138bc91c0503966cc8fd8814b04e481d4099a0ea026483c83b5014a119c01c81151b323f6402283fb07920fd4334859d1f69026683d80a50072107422284670e4e0dfc1dc83b105ae41dc0728483091602647ff40e583163f6483b90750b6e3ed483f859d0832197c8b7866a819b37fc25640a5a0ee41ec1fc8467014a40ec83a865b0e4e0ecc22b84ab20fa10a42818197037e06e40de8331204e3ffc076848b02421a2c34983dd07ee0f1c08984ac814f07042ce40a5a0f641d432d872708ae05ac407813920fa409c7ff848713ee08ca04cc139207612ac5e0907c80ff09f414585252091018e7788ef30c65010e0ba84b102d2409a01cc0cd01be3f647da803906e219848ef8fb501c640ec06f8fd901ca41ac05a80431fda05ec3fa86ab0de602948244043a0f619848ef865f22de010c83f8fb501be3f6401c80e32076039483580cd0166026483b9075046641f4086807f00c61bcc13e80a6821b05c40ba902701e2243207cc6cf204d029e82482cb20cd026683c907720f6197c8b7804320fe3ed402a80df1fb201b4071903b01ca41ac059841104021f0442e8483090a1504839907d0ca2110c816404381ca41ac1588fb500aa037c7ec803900da038c81d80cd1c06197c021907d0836067c2654043819a039406f8fd901c640ec83a8fb50072380c021866123be41ac05a8099204e05d4379807f014b419c13e8274813319848ef865f20ea039483582b11f6a015406f8fd9007201b4071903b019a026442e84cb20e6066c7ff80f50f260fec83c80a18982053a04cc41920ed010e33386d50cc2477c8f2906b05623ed402a88a920921fd4021806305163fb41fd817102ea0b8c83c9027038a03c43b286cf083641f202bc5210709004600c8fbb0069003604683f904fa003493e8011044e0a3c1498fef10ee078c12091b7045e1fc413181e103ea106402281a5014d00462f285e10bb2178c339400d8bc241b40468579001a0264152400d8c5617842ec808d0af2385c02b800d05461a5c2df921d083a03940fa824101963b743f88011058607e42a8809d0a8a0d4460a400d8c4e02341fc827d24b202843e690cf001e08bc3f8801100ca09c43e7800d076a104c05281f90e22159c13740a1811a09f4050406980d207aa050d2590f9a003c3f8801104c607ac03287cf033203640fa800d0ace10540ff81f880af15e43158e17011a02b40a9862707f2031405980c7032e0284018834b1fa2392492c81bf0cfa06c43e7822f0022098c0f581e504e201940fa88310c9e0f9406c805725660f6a050c5790c56385c30080a10bc2178c3e683ba8143031404683f90af20a8c2df921d03ea0784120822f0fe2004402d8419008a0adc2e681eb21a2056a046c5f101220234050880910c20e5c7ee80c504f60aca050c08d09ba10cc41080a10406024426e8601021a24aa050c09109ba17c401883eb03b23952046c1e70ac20244046867b0c8e2024078860107d608a41138f7501f2053420e853d09ba17c42bc84330aae10c421a859f0e260bb4175854d05e204b446681eb03ea099c13880a10a1e33aa176c647101203c42d182ed0d0e0e9c312813b092e185c18885ec85db3784890408d8cf615e40f38647101203c404686eb05d919ee03d8f748b0719ec64d447f8a7211fc2c1467b86aa2f1233ac0d5183519ce2f882ed0c5217b232ac6070bfe30ca28ec51d15ed0ce627283390fc5192626086ec861317e4184463f80e219d231dc4b10a010d961b28080844718ec111422b962e08aa31dc63b10b63a74554463b94fe216c5864611842a00b2305c3790ce50c863018db1064118061148227006917a647889648bcf267c68040db81b639322e2c05b00e610448e045a9a12e420c12c8fc08b332bac52d8b808aef0174051456b8ffa0174202453b8a8a1452202c40511be3582292c55f0459148e1e0876e80272a0c8b7848f082e004c47f440591be1e82201c40308090bfe06282fe8a3b2dcc66942ff81660bfa26cc90514450a7e1258a4b053d038607082fe896f) (q (ReplayFast.packedGroup 6 0x52e08b843d0296014c5d182b90051052e08b84d7087a052c57c84c309fe0d541b089ab15960ae4564414b822e10f40a6814b06b623f20a6c35b1989052e15c835b1211045e08b89691516129448d412d89c2274a090c2e11ded04561bc86388193288414f40b78342209a056c029179d027690d923b0c4e059404e80311fa2032405b81ad001e094c0fa8b63066900362e880ad0c5218ac7ee822b052e40040db862724da08c40069032821b385c2cb410989461962083c2d102c1001e12c800681ff0d0c27c40f986aa03c2079c0f106aa0392078c0f301e2156c5d840f381f22ecc70780f11762157c0798baa81f303c42b18bb081e3014c70780ff020e03e45d584cf1c1e1864078857b1b922ed207cc55701fe383c07c8107867e2eca07ccbad01fe16ac70785f901f103fe5098107176603fc5d58b2f081e0d7a083c0ff0ac22eaa07fcb2f01fe2e3c3048bb501ca0de434d40ff9c1e01743728bb281f3039430e878121762ec45d68bb50ebe161c1b3843905aa0d64312896281e72eb476187890cae03945428e7d042a186407880f301221db44158bb081e714c417b40f180a614845d98bb50c222bd2068c0f101a22d1a072c0f301ca322a079c0f1168e03ac0688c8281d703ac078cb4701de158c645855b0abe32145198915190503be0778c89190e0ae464640d181a228ca077cc8b168e183c1ad871b1879034630c80d10aae3212068c0d101e203bc64440f199162f7c11d84cf1322398c1798781073e37e2077cc8b11862f7a072c0e501db150c38d40eb968e017406840e5968e03461ad8c3c819b160419c40cba0d20142053c61110d9029611685328143092c58a82a0813f310c029409b89aa146a03fc0530b1e2f4a006c00d09fd01d61448a81161e086c5df406b9c62005476f40579b76372c4728dee8097160402b402980522f4488c878121762d3c0258ba50f2221fc75284df166e37545cb402997a200a42ab8132809700a42f8804b176236d42668579154d012e0358b87094e00a431087830eba014c5528bd10c822e5c02584df1c020f6472e85571785012e0358b87094e1fca014c04b177601d45cb806b170e128c4738783246a01fc5d8875b1c4a2dd408983190f1612743c087230bf61124424896b01fe2f442728ea10e4226b42488493057a10640d38028809701ac5c38075172e128c5dd88e70f0648d4712804b16e901fe03a8b9700d62e1c2518bbb11ce1e0c91a8e2508622dd203acbbb00ea2ec4622877d00b901d60358b87094e2eec2e1862116ea1e0c3ae807500a6148462b856f154901d65dd806b170e129c122406b92d22a92026c83d00a5012e3ae874700a6055462440478b023ab2021c431111901062fc865480733ed40218fed007600e40b88047008241e483b83b700b601ac81d80731de23bcc0538201013e3f64383826b030219a48138067145203ac06b8395020e41ac10b81892092013424f4039808e010483c9077076e010c7f680391f6a00ec83d80a71fb2080404f870307ba41d41f7811f08de0fe402584ac808f01ac81d8047035e41dc241907b090a41f4816907720f6121483e806b0a3240ea023c0431fda3ffc020907920ee104483a8fb5008e122c83d4047808e19ac381870721b619a46a78ff280d7070c021814a80c721cc280404180d641f403a902700823f6483d8fb5014a035c83584070d1e41dc03f817100c501fe24280431fda14cc83a846f019a08ca035c0cb00d6008475f406ba0ea108c0218fed00ea409c07580411fb241ec01c809502e21914340806b1dc612c40af809b02ae3ed203ac03900823f64203841d00ea0254010837680eb01047ec807520fa060481d8fb501aa029203ac407098206e43248031223d010683d80431fda010403a903b01a205ec072907d00fe409c83a846f01423ffc084850d0e2501fe03a807f207501d683d80431fda3ed406780ed204e05e403a40ed9f6a41ec83b859d0cca0fbc33083dd0cbe45bc072907d00863fb4260816b20ea120c23783b30cd6198c25683cd08320c22072cfb5019e0292065cef11de6100a052cfb520f6010c7f6803b20ea0dc432f916f046641da03fc0431fda05cc83d807f1f6902060cc806f00b610642dd407f80863fb406a80758e8241d2031c0431fda03ac83a82331dde1912025ce4d0a65010e0219076808b00fc7014043a0f60114025850d0086119c26a82d701e6018c7ff848b0fda1c948b78a8300260804385907d01f241e2031c04b00861c9c2339075008a143401c81391ba240ec8138fb5007e03541b886610cca0f741f085df0e2a0fe40724043808610c40254043a0f641d402280391b323f64031907907f601d47ff8fb5039a1674053865f090a132409c907d0f0a40ec0de804280eb018c83c8411007201146cc8fd920ea0fec83d848b0cd62e1438184b121b61c2c81380f102d9018e01c80451b323f6483d804b0a1a01d47ff848b00c612dc28c903b00fe23bc813407f95621c5203ad07b20ea01147da859d0cbe45bc119907d02ba01d2031c04520f641d4025850d091619ac38190db07de1c2c25790270a6603c44b94045a0ea01147ec81872076060c8138199009605c42868fb5007e03542d381ce808b41d402280cf1f69011683d80631ffe01147da8075a04e012c286859d0cca0f8438a80a4808b) (ReplayFast.packedGroup 6 0x226444d40b3810e0594128855b046a038450085ef016628745138a89151e28f41828379064102ce03582d5113217c402e84391502160453e40878482156c0b280c30c5e17c42e985cf0bde021c28d84f71231021e2ad8245143609f406380b30a82030c2e985cf0aa215f4118844507f237bc7be8ebb1f12021c06a869f1c46104411e8f928463156c061806b04de17cc03585ef0be205e404c8bcd05aa11142d987710a6a0d8c07e86470bd105e644689a682cb03842f885d30b9e17bc17782c1058a2462070c0e105821a12070c685058a173c2e985f10bde16fc48c40c3818609ac16182c10bde05941a285bf1e9e038411889e282cb173c2eb826881870e946ed81e7074a18bc2f885f30c5a09d476680c3045a28944b98e1504fa0e3c0b2859302f23a3213ac1f3074a01ac7ae826f8be217bc2f98099134216e4110888d1abd09ae2df80e084cf32a465285811941094e2f885ef0ffa05ac20242498be217bc2b5406b848e01aa0e0c70703810436086802c83970e941d186fc80d717c40e5822d04a6092412085ef0be6175403582230bb601742cc8de90862137c17b84a71ca501ae0358ecc83970924175801b0482175413380c7039637a2133c249003609042ea8aa105e1094e124825300ba17c443342538bde3e42035c4830baa1bdc09d806a8493092412383888493091c2f7834511d23d3a123c5d5119509162e985cf0fbe1542120c5f10bde16fc2b242318b9e175c1618333014505ee6e78de70a8a37da07ccf23005103ae6d6817b01f203aa0bdcdad185a170c07bc0f702f5063e0c785e684570a5c0164159944a00b2094c833104a04a40ac412d825a13ac23b89cc843705f44084217967208ec50e408985ea0222101c12f0ea107fe2d78b3a83eb18843c48657178e2f0c09985ac829b05345c941e5869e05f20f1c5eb0606223c16941d980a63aa45fe417d83b218742fd91191736188488c81d903c6240430e85fb06c62734423817c83c7187488c85fb03b22e6c1b18969139905f61ad817c83b323440ec41e1894e30b20ecc1d902620cf43be86210c3a17e488c8d290dee375422f8cbd083e26e20ecd11917f901b603683bc83ab01b41f941cf80da21720e6c06d0b75005e0368016838f01b418e41c580da0e320e0c06d0cfd06de0368248836b01b489d417f82fe3d720d7c4270f0d06b65f5824c82a70f0411081530b92172c29c8de508e90576510815c834b160402941a181da15920cfcce91a3233220cccc7b00a5062e5d2835518f906266fe8dfa830f0054723418183020a1c1458f1083033b141418ec882ff005471f40b58da619c204bc355145901ce20f824680e309dc13c80b5012d01be0e384e90a2501b60bf806d2232061a036c06d00de1e0c038818880df17c43c186e700de01cc0c583550be205fc30c80ad087a1e0c1aa80f107fa1b9c037807310ae12ec0c0882c8317229c4598571087a039425d8889115e3702036c78300da01c63ae86cb033101b6036807100a501b63c1818906aa14143ee818b0ff6086c036418b86aa14fc0c583630f69062e04686cd110101c60c5818680db01b4038828c831705fc03980710ad905fe0bf818a833317d4450418b8aa6206c1a98812831322441aa8838830f061c459417f81da05fa0c0c8af0301061e1aa885683030d643d5417f909e0d54456416b82d60e440bf811300ba2b0402e839b1f9905fe02e80e9120e05ae05d896906a60d6c08980f102fe2cfa074c05d02d60604074835b185a170c0784181817643dc0b5805d0302338c2e18cc883030174616816b00ba170c5f980eb06d223243ff84df1b8905ae02e8113015e14c40b58cbb19622b445f680c11956129c8828781217630d41b789ff206a137c6578d95196a12e44ed416b82260d6c0b5417f82fe0d540c085c300ba30da0c0c35b02ff01742e18c1882f72d540b5c353167d03de1aa835b186902be30c80af06c244643c183570e8e03dc056828100a503de5038a4d01ed04be1c1883681bb234487b80dc824f4a4415340dd9362036e05d8840818319b4468845721ee13ec45c86fb0e4e18c474880c1024e04bc16c846910fa18c40b5879b1c9a036c06e416b854e366440a80dc825f18c40b5836b03160a9a060c66d0df61f9c468817b025e04ec09c85bf018227c20bdc66d0e4e1f9c24b841f0cee141a0bad0f710f905ce09c86f682df0cf443e416d81da21f20b5c52d1dfd05a623088ca82cb38fc720863282c3303c2638d68825b120c27584e5025905761258a4b0541056e6a385c708e9055e1bc80268127024c0ea809482a708841e083170db61b7421d847e829b0d54635414b860a181c87f8e77064a111c08e849a822f0d8c5234021803a00841bb81668087045c021814b029a045c021814b0902118c0f980c5016606fc0a98157087a25620abc68902520eb20a9c5e30e6d053624087270b09052e08b804308c621f2021c043029a128c6164043822e0534251814b02a634ac5c08043108e1152021c4a300861b045c081f3180a4464182802d0f02168411683670c261b7c6c14153822e05342518577067a13e4539414d829a333c08b891b03d2135c28d84df02ae0d6c0a9890882af2e6c0a9c43d1d5e20fa0a6c117123607a40a584f9067a15dc6ad843d1b06184c360414b8296246c0a584a314e5)))) (q (q (ReplayFast.packedGroup 6 0x10642418f5f01423d8a07ac01b1c063a9c0588e9e81c7038c3e84061859a006c31682a100c2197c07a8e03003618bc2f885ef0c5a02c475381b1044604341ae40b184b602c2030c01b0c5a0a84166916f01ce018478c8f1d0cc608cc1d987c109063c9c1e88f21037e106403d87c5035e3caa073ced71daa0ecc3e0866304660f4476d84831dc2106403d80a11dc901868b78055003607f40308f3b1e6e0ecc33181c50906122c0738e65065e06ea030c25b01ae0aac13f80610cce1b5480c82e2810f150478d40578bde17c402b85410ac9015e6f38de3000e372c6f7801b1bae016c2f885d30b9e17bc02b8dcf12320b4404382550c79021e33187c1046616e46f58df3087e06fc32e4057800e372c02d801b0be217bc31680570862376c15f83270542021c1a240578bde17c42b280071b9637bc2ea826f00ae1bdc09d8dda8187006c79d823f1df9016e78d8541000e006c2f785f300b63b246e58ed71da23b7c06b8055055e012476a83b3019e3b8407a865f22de1f0433183d11db6120c24584191cb63b942a78ec104b2030c4d0831908620ad207ac01b03ee3b22067c1ab082e0704119405b9e36150400d85cf0baa04940678dd71bbe379c02d8de30766047412a8dcf0a9e37dc20c83d1237a03d46f98495035618d4137850d07e104760678de31e36379c00d8dd7024a150400385f10be6280408e8dcf019a08fc35987070466198c6f984890b7210c428c83ad1b8e43ac4d1819e823b379c6f183b300b6377c2a085cf0baa153c6fb841907a246f407a8df3092a18d42428a6a81eb006c6eb80070baa03d40e68dc70a3209bc0b9805681eb107c003862f0be618b40ce81a70346371c6df8dc301c6433c28c80f50982111402b89210819033e78d8541003600f408e8f3b1ed6096c06b82af00c2197c33391790daa08fc77e854f1f1e0db40678f1d1f1601e41638163075a3ad40e9835c823b00f402a8f1b024a150400d81271ece3cdc157825b01ae018432f916f22f204747bf823f1df2153c7c1841907aa073c2dc85191d6104760d5811c824f00f42a0801b0766049c09b82571e5e3bb42a78f4b08320f4438386691c063a9c09f8e3b11ca005428c84851e8d04de01e85410036019c32f916f22f20f4405584191dda153c7a54127876600f42a085ef0be6096c06b8a0100c2197c8b7823307a20f4c20c848921d613b454741258a82006c6f78f431f1200f412d80d71efa01841d9865f22de45e41e884191f42153c78280ab83f602aa08ec417038d042e00a8e3a81c3006c2f78f431e8e037e02187fc818f031c7a540cf8356106c0e340cd9bc6379c6e584c51b9d031e00d8f371e763b242628eec80d7006c06b80cf1c2101260358de30092372a050c2d1037e1f140d74007800e033201dc86f0459001e2f885ef0baa1594003811d0dee04742a085f1045a2094063801b0c5a00ec0a180df041221bc12582c70632058c48184f10141037e08e814301c6006c2e985cf0bae17bc31685d50aa2108435e833b068a20bc0ef87d70a120a8c481823d097a0924050cf9d125e393a01dc5f1144a08b4412801b0c5e174c2e785d70bde17cc31688dd0d6225cc09f8551024e082c2d1842101be111428d864b0676280a003c5ef0be2031c2b28541045a09f45128825003618bc2e985cf0be618b401d88dd0d6225cc09d813f0aa2397c093820b0b46399472b8421000e037c222851b0732192c736403b8bde17c406385650a8208b413e801b0c5a00ec7228e291c7600fc0708345027a0e4c1d68007014238d2070c01b1c760c6419580c31c6900ee2f785f1018e15942a085d500761bdc73c8e7302860054489841f0a323dda01dc03b0be22894116801b027a042c18c832b01c23be40618f36821709f400d85ef0c5a0d140858393075a120c05080151e0a001c7a140e18076006c18c832b01c23c140618f4281c311bc070410b803617bc1a281bb075903862f980e0819b031c2f885ef0be6379c6f183b3144a15946f78541019a36fc09d8dbb08de005424184851be606f409b80e1867a30b2066c5f1144a08b400d85f30c5a122c00a83d31b761c0c358897321b6049c38581831b85031e7a9801b0be2174c2e785ef0be60dac7978ddb007e15942a08f551eba031c01c855104b22c6c28a865f082245bc7ac8663090626842188424818f006c79780d702ee2e547b140c384b20ab41218b1a816729841e08a54810f176c111406b807e00f476a401b8036030c03580e1067a3aac04383ab0c8639a40cd83190be216fc0d085410a9e3d8c7aa81251eb901ae043823502ca01ac16a85f10bde17cc128824b0f2a1d8c2ad80b3018e0334085816117122e640298099089211c401181dd04461ebc2f7832283bb291412e41618bde0884772835504cd042e06680c70166021c1c0801f0c5a092c0b282510ab61e54061806b0c5e17bc21f84310f4e146c17d81610216137c03981dd01fa08c474985ef21d6099c1aa81a4846317bc2f98d431a2e054c5e940cd8bde17c4043816504a2156c06380c300d618bc6d28c271abe368430480cd0a360ffc6d440cd8be217bc6d085f300d6357c0bc8d89019a36a2063c0b305aa021c11a806b0be62264021861b0f122c0c12e8783246a03842f8805d02ca09442ad85ef018e02b46ae8d2d062a0c6a063c2d500d6) (q (ReplayFast.packedGroup 6 0xcc02e817d0f061d743a3801b02aa066201dcba7006600e601d805c806f00dc01c403b82fa1e0c3a3821d10da2c0411c403780762e9c019805d02fa1e0c3a38d4d18f500ce01b803280772e9c90c91190f12195c16d4037806e2e9c90c91190f12195c01d83550b5a161c2ab8c7880771e2432b92191d46155c5d0403994220d5451840378abe062a019cc7706aa2e7a010c0d90369006e00d83551bd9006e4c783631689005618c80da802702ec4c34007800e10f4009803b037e00dc00a8033000e006c31785f10b9e17bc31685d500ce107c22084330e7e126c01c832902760d141d08f131372008404a88ed1e2a176c111805b105224d201cc01b1bb63cbc2e780370baa126c241803300be3d8c0308038807700ec01b80330bae17bc02488f7010d012600d803b1e6600cc77a82ad1bbe035c03c80070b560e4c05a82e88077001c21e80370066175c47b80370036173c2ea80ab075a0ea409e849a806f175c01b8007087a004c01985cf205a06f419d8096806f004c003843d083e1e1a00ac03700260054003843d0e7500de00980150982173c2ea814f09350056003803b002a0124019805b00c6004c0dc80770b56006c220843d086601cc2db82a9205a120c01b807104fa1d2406340378066016c00385ab003601ac05086ad1e763b5c03d8e1a802b001c01d8063002606e401985ab003617c4942822d1e2a09f401b804f087a40b424180571a8a3c1400a8e34814300cc02d80070b56006c79f8f011db6387c156803d00f70a2c3a440638076001c0198deb1bc6018c02d80cd0b6e37da031c0071bce006c6eb85f1250a08b46db8f1504fa1a9c1fd804f0cde36ec37c811f1bdd015e00d810b1e8500ee00385b7002606e4003801b087a004c20f80330b9e175481685070906126c258803b00be015c7888f2b1dd2018620c853a80af006c01980571ef63cfc7cc8f0104b20aea02fcf8900c2061a02bc01b00660edc10086ff0e0e3d44334859b1e963e0c786803f163500ee0198de71bd6374c6fb817b0ace0f5a019c013000e107c220843d0076379c02b8033037201cc389805f205a141c1678deb1ba6120c2588df70b2a0802019c0070866018c71680330ab6028412740638076379c00d8dd7000e10f4009841f0c5e17442ea8deb02a2018c20883b7032e06fc0d98483079e377c6e391bd055e03642e240578c5e174403b807b0172054201dc0a1000e10cc21e84410026107c00d862f0b9e17bc31685d5012e126c0de87a900be1f6c166855b049e00ec0ae801f005e00cc3878e2d00ae059c0b88df90b260d1470a4097800e10f4009841f00363ddc3c383ad01563dc42f985f10bde05e404c816b012d02ae2f885ef13c605ac4fd40a1800e10f4009855b048e40b40628007086610f42208013083e18bc2e785d5049a207c01981bd1c5a126c0314087868a3d3a030c13b1ea9004e0038433087a021c00d85f10b9e17bc2f985d5092a004c0308179031e019c2ad89a104de02840558f371e663cec7a583c1090a18d469040ab80aa035c12c80ab1dfa3be477a82af019d02ae00d87c9007624dc76a8ed1019e3b5a050c01b1e8e3b8412c8f090f9200ea033c5b7000d018600385b71f3a3e2420b80131ee206ac00d8f43055e021c06b8055000e16ac7d0855b03aa3df42a2803f1e0a071c3e4803b00cd004e2ea85cf092a001c219843d0026021c02a801b00c216dc2ad80a11f3a3d0c7c48fa10836035c15880ab1cf2123c0d481c10cd502ae31785d506521c6418f8252814317cc2f885ef02f202640c7826f07823f241aa80a1094a28b2050c5ef0be6053473e8d1e80c317542e78495000e004c0438f7d087a006c2f785f3134209bc79b82591daa49dc77c4013800e004c7af806101423aac21e8f5d0a1e3d747af85cf0baa3d5424a848519e502860098f5d1ebe04e40bf84851ea901867af801b0c5e17bc2ea83af087a01840f3817f0d323d74241831f01bd004e7af8e69010e001c0a481470866205470a859d0cbe004c7aa40878b9e17546f980871b7e37bc24c8487002a36ec00385f10bde17cc21e843302f202640c78ddb027e371c2878fc91aae054c44340879bb637cc09d8def1b7600542428de680f3006c77a82591e65019e00d834880c3006c09d8139075d016e02d80611b960964760406184b602fa02dc01b1bae3b2412b8eec8077006c2f8862d041200ea02bc01b03023844703827f1c19001e00385d30b9e175c2f785d500b6107420f842d097a125402b80430ffa09bc770405780ae016c20f85cf0bae17542e9841d097a10b424a842101c2035c2f785f30be2001c76f81251f123e4c7d08f9d007a096c40b86ad104613445c6840513c2042202dc0070be217bc02d8edf024a159202dc05700b6001c00d80870092018403c80e30142197c0338ec916363b02033c01b01623bb412b80668143006c31682a122de45e405580a10bde17cc12d80d7016208fc06186671df23ba436a8663046609fc17284831e121d5428c8043160d02ae00d8ec91d823b1412c88d480f303d432f916f22f2039c00d807901433cec7768f370766095c055407984b608fc0618ef907661f04331823307a23c042418f09083201ec0508f0c80c3001c02d8057010e01240308079041e0f9c07180f50cbe45bc75580d51eaa3d4c34f86630466) (ReplayFast.packedGroup 6 0x1d1c91a8015001e00b401a815b17ee084418a801f168500d6016800d01ed00b600a817d0f0648d43a3802d02b60f046a382110b820c54026402d801a00b4006817d0f061d1c007821508f9003e00a800f02fa1e0485d87830eba003401a803d0bee017402f835319721cbc1a38e3280bf0d4c65b405d82fa1e0c1e0826d009900f601a8f9f006a00340be87830e8e14c43f78353033d00d62fa817d0f061d1c00680a6802b003c0be87890cae36e400a82db171500560be87890cae003c6dc835518ca3aa462f400f887a0034007853101d5003e006802d001e00d4179810f14e5003e10a800d02fa1e0c82b83c10e8e156c3b08c4f06aa2dc2006c43302260034007817d0f061d1c00a803d1a9a212a01ec00d001e044c0be87830e8e00d42bd8531118e21b46e4837c807321b44254015801a003c089817d0f061d1c500822110da279a006c00f022605f43c18747006a15ec26e809106aa00343238193002a08544368039013a328a00ac4dd0122064c2bd80391fba26da006c035009e003c089817d0f06024491a853101fa14d410a8015001a01aa00ac1e903ce00541ad8907063630b2007c11302fa1e0c3ae8747006a15ec02982390a4208542b7803d00ba01842c8882b0112098436183d9081210ac02f812f001d01860898053006a15ec0148dc902fa014c01a87830e8e08e410a875d0a4215bc1df405d822605f43c18747047208543ae8053006a14842b7887c807b00d42988128806b02bc173835d00ba05f43c187470a6221b403a80af007a006c1ae805d02fa1e0c3a3886d006a1e0485d85311176018407983550fca156c7374061806a0d7402e817d0f061d1c4368215086e00b201ec03506ba01740be87830e8e21b410a802d0ae601c449e403586ba01740be878121761e0c3ae874706320e4c0578035007a14844368215005a0a242fb85811d5e38cc3978f1f09be06ac10283d90796111c25988e1003500f605782e6806b02bc56583550051009617c801a803f007c30c80dd01d5007e00f84fd1ba9007e27a87e7003e05f43c1853f10fa36b4616881d01ee01f41e08400803f009400a81f310f9005601a8015002604c400f803d00c2177437b4061802604c419688bf00ce433c24b403d8262075c37a4035802600940b74015802a007e012887c802b00540098131004a0cf40f88035003e0c347ca81cb0f92048c049846a806b004c19e80150262009401a8d1b067a14cc2bd808f12160a9c1d18f8c806b004c19e8035006f0c3c7d84035802600dc0988615006a118424d4037802a00940944015802a004c012803709be1f4c00d894b02fa1e0c91a80af007a138c4a98aab15e6040c59a403d815e29044a44037802a004c0be878b093a00940e1894b015e00f45208037148500f64a18949006f129c289401591a2004e012801303e6036a009c0250026030402780a48027009405d81c30026005401b803d17022cc45df85fd211a137c271801b08be37a45db8bbf142a12e45a4403d804a02ec4bf80250176004c00a8037038638bc6a885f7211a0d8c26f84e31262006c22f8de913be12e44c94015817600545fa402583ce00940f480e91b5900960f390f7007a0784012403d83d203ca012c1e703861b8426f81310c2a2ebc00d84e317f9002663780f2800b000c31486270036002400288830542079c08783ad0d5e1afc4dc8ee305bd001600486270036079c0068091004a001468282de804b00240f3800d0122000c40391b50c4e17642f18005028209c41a1822b09321ff2006c62b0c5209cc7ee8190801318ac0f3800903ce18ac313800302e20e4c08783ad0d5e2c540ca89b901220a4c77181eb00d2098c0fc827100ca46648c280590f2e0992004c297001a0642002c6271df61b22001caf909ae10c443180030af213fc4d2872b0bc617842f284c31d2219cc77f812b0c01000e0018af909ae10c4423842d03de10f423180ff10c60024002857702b200b41b58b17006a083410480251fa217640838918804b135c26f80390532489c1b388c910cd002610a802d128a008c11080b2800b251410f88430d2a22f2001c43115f2135c21e850d04fa05c41c9807b004a1a8c35091bd22f6021c00185930cea13fc0048005007a06842a0808b20be01847ef408b8f820f44054808b20c201847f0408b9d2238b425884c106d6057c812408782e214341c9807b004a1a848bd86a3237a2be442384d7086210f411784ff034215047e287c11f8e3a4415a84b109823e9c05b8fac80f707bc7d781ef09ae09f40b883930006164c01c8fd700c20a6c14a9039207e40f4155881880f3117c6f4848d0ded01de2ba8070808f05f43c48657008e3aa464a404791a20d5467c8355008e2efa039cd5f0086011c6b04007800e022a038c007115d01ae003886080cf001c3024063800e3d22030c0070539017e00385bc80b7001c2f64057933a399c4ca404f92d2013c076865b0bc61a342bd893e809f19b4394801b12d210c402789690645013e079811b123501260038627114500ee239861e8073001c319403780ba14aa019c0070aea202c457801b831203b4019801b14d900ce1a9835b1689006e5d392190066017401b81e503162e9c019805d007207b400d4037806e2e9c019805d02fa1e0c3a3803b005a08544368d7d0ab635da01dc03b174e))) (q (ReplayFast.packedGroup 6 0x10f42178441005601042af8061008e00f403b906f00361d4c0148549002a017a01ec057007a0d5402c402b8f96080a014c02b0abe0184179857500ca00a200ac0150896157c030855b00ae1e7c1aa801c80cb138c1b9401580ca0054023406586aa0062008c355002100060008f9680c300044a2405f8002085a02ec0011455016e0008e9280b3000403f40578002160a028c00116cd01360008300808f000419140238002008a021c001145900f600088f2807700042544039800212b201bc00118e100d60008b98806700045bb403180022d42017c001167100b60008b888057000453d402980022a3a010c0011951007e0008c52803b00045f440198002318a009c00117a500460008a3c801f00044b6400d80022872005c001013d00260008bd3034a02b2003c459003500060048557000e25a4000800700120c2c00e400183a2006c008800d02fa1e2c24e878121760c6400380130726002c007893d04fa234402180f318de1f9438687a500de0af40004011801a05f43c090bb000e002c004855f11a204b43c8813306aa015c4cb400d800e004c004800f0c32013c0288215001a00842af80c10022185c10d87830f121b6432b802906c600644f489e5003e27aa014c00509b6078c0c6846902220fa402d4021800e25a4006801d8012157c00e400d8aae0022003c0090aae001c004800f001a00842af821b0f02034c47190bb005221ac58940298ef2160456381151565008600680210012023408b8452801b00840038009001e00342af808d154a007c425400d9d7a157c10d87890f0211e487f802b005a00340148ab70c162c7a016cb19163a2ad434e8ac8805700ac1ab8c9f1e06328a015c21b0f1211e475e800d188e0d5c0154021800e002c00983930012003c2af802080532b3c08c8aac8043086c3c5849d0f12195c008835501a200cc2538363005a008444a8028805b2f9c452802c80431e2432b88fb00423142016c21b0f1612743c4865708f200a4016806d0d6d00b647d802b8232329a014c06d1931004630c821b0f12195c00840218f12195c2d682370b0e247200fc623081e07fa006c00d0c4628e200ec75718b2188c57f4007800e074400f800702fa1e2432b8019954a3aa4425400780260cf40034011815a014c2d68ea91e49001e00380430022117c46540118012002c00380111da601441148018802300240058007003a010c0b48010803b14bc0658227003303cc2538db28023001c02180090016155c0088013035a436409a8507026218544758336802300bc01b4007803e004c0058009003200841878031003a00ac017862709a63db43ce84650022108c0468739000e142450d81da8043004c0b8800b003e05f43c5849d0726008400d40198016007c0098019003605c40be878b093a0e4c010c0f3004200a416a851703860eba014c85102f9008601480f306aa329c0108c608033004c005801f0012155c01680fd0032315c3ab862318b1006626980bd02fa1e0485d87830eba02340288227045218040798019006a00a435b8e8106aa1efc64c403582fa134c3c5849d0f12195c28885170b6a137c0e182d505f202141d383ed025d00b60be87890cae0f0c046802d006736e441185ac805b014410a817d0f12195c3c18619007602b402988fb03e90086253817d0f0242ec3c186e7246a0c6487a8c6f0fca3b641c340138026007e2af800880273114051817d0f12195c0ec80a302fa1e2432b8bfd1d5245d2005c01300160744005800317f9004e0058756801b15fc4b0400b801610f4009800d1095004e4cc8028801b29a443e800b887a002c0018c4500060ae42ac400b801644643c48657001e003475482e6801b1de456f400b887a1eec01440098012003423d4001839244643c48b03001a0d8c1ac837b0dd24af427781b700b20154000800b044a097a004c00d0012014c1aa8c8e8013003c00480130066008400f91190f0242ec0068619006a0d54648802d01dd00d688c87812176003430c80ad01e200b66d5804700e5007e00681ef0006007c2fa8613109900860098021000610c42ed4021801a00b400780331b0a0084647402d801a00cc004800f057200b46484033801a219a016c00d1b0e44643c090bb184a0de418389ff097231bc5e58d9d00f2006a010d1190f0242ec0068c2306f20c1c25c90351432366c00d80791ab5007e0068c8f19221de45624013801a3cc400780090026003407c81210d75004e00480a302fa1e2432b800d19ca3aa46734009801a36b40068009000625e2004c021001207b400f40098aea186400680a3002a0bcc038801b005a05e400983ad10ce0d9c004402d814615d4038801b002a00b401980f2805b00346148da3192a34c4183844b118a156c6cf4021801a25e200fc00d1b59003e006801f1d2a007c07d800f12d2007c01084a714ad0086010855f14010086007801f0c421e243c58657093a0d543ec8a3f06c216b42da85170a22139c274858d06b6008200fc01f12d21fda00fc00d142a003c28689c5143e44143c48657003e28047518557123d007e50f800f0a1a27143f5892700662362007cf5b001e03c446c8a0700060b22007cf5b06aa236407d800301c900362bb817d0f061d1c006800f003e14ca007c969001d007e10a8038802b00142d2400f8aee0034298817d0f06) (q (ReplayFast.packedGroup 5 0x26c2318033003612fc6cc80c9018a01a47b98075007601142798ff51fee40448048081202d01d61a685a91259011601d872507de2a0c332870b1f56146c25f9023008a40c2039c04d00de0034038800105b901c602780290056020c28e406f88c6000a036c0150c6e00da00ac35b002900e601c8587005621a201cc58f0b0e00ac01c40018276000201ac13f0001009e0138000806725a449e4001800200d2010c021155e010200ac3550065001600a800480d7005426c4069802a0bfa033c01506d1019600a888480c700546d64061802a311202fc01506b9017600a89fa80b7005443d4059802a2ff2000c5430001015e306800080a30054483404d802a0e22024c01516c1011e00a8a08808700545af4041802a2da201cc01519e100de00a8b24806b0a440004033802a2f52018c015167900be00a8c3e805b0054620402786820002012c0151eb5008600a8f691ead007e1b887430071007600a89b3000e224a00ccc2d002b03b40004013829a302c6aa8d59004e2992008c55d0001003626d80028017158400040058b7e27c2001c16d000300044b4804680030134002804706aa002c00080fd00a20134001800d01ca008400c8043006e01740f38647003e14441ef873d00ae48d4712855700c1002e00080fd001a01440268355004200640f38647003e00440308523001500461aa8051000203f400c81e7020a040401080110626004c00e8603090600342ab80570b0e08ec2d68afb0ee6149c2948589002d004e028833d028900060088051009a000c1aa800101ca0084009804300ba00dc87e875a80270134006835500420004009806102a6007c025800a8027014400180e5001a155c02b85870bfe43ac2d684df09c61dc400a80130eba00941ec85b1001500a687b804701da05d200dc51b0f4e006a011c41d1ac9006e258850a802b134c00d401388be006a007c60721dd003600a805a80131c9c00d4005800a005405640058026001400d804700a2000c00780f0800b00140248032800b16ac1fc8005008e0144004800301e2004c2aa802d001a00d422f80131bd2232c26f8eb7005d00362508338800b0014030801300ae011c028800301e222c434184e50046030401a4005802600c40028015008e0144056800301e2155c02b85ff0b0e00a4020878f08be1bc4017815700190106078803501320f7a014c5870bfe43dc01a84e521d5001600a801b0af2004c056800f01e2011c028800500c5003e0058717006601040468029001d01060308717006600c41ac804b001d00f684a902b096a4262015c563002b01440268015001500a61ac8030802b156c02b857505e6) (ReplayFast.packedGroup 4 0x60d6c001800106aa00440164001800a002c000800306aa00ba002c35b000500060008019000600140138014800b000c012851f0f3e08ec22480050a6e1d141ad805100ae052a002c79f08921134227823b0442181c182851f078a11b46fa87ad0a6a1b5c02a86b50dc61d4c12e800f0e3a0c9400b8adb0a96035c8cd81a7040e106431f4003804a002c031805f0056018402c8053000a012c0014005800e016402985810a42001488187710eba15a41ec8e3304c200ac3b9858b128e08641a9827d0022167c00487750c9a151c3f4837504ae0e74362870504661ee2004c0010309001e02c800500a616043f787b722050016020800b000a004402440058086011c01c8027006e2b6c3ac82130c1600c2000c027000200d400682dc8003004c00080290a1a18ec0044001801a013c009850d009a00a4000801b00560b5c0028a37000e116c22e84e309c2008c01e8d6714d60b84028401b8002004c014806509c2139400e4001801200440058013009a00a4000806500ba016c228802100d61e7c0364001801a143423390af20863f0c06a82dd2152000401f8071003d004e009806f00cd004e008804d00e600a40158013087e003416e800105ae001c0278467006a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38209 : (runProg 6 (evenMask 217) (s38209,get4 s38209 0) p38209).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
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
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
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
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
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
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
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
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h64 h76 h84 h90 h93 h100 h104 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u116 (R u104 (R u100 Z1850 100) 104) 116)
  have u98 := (R u116 (R u104 (R u100 Z1856 100) 104) 116)
  have u108 := (R u116 (R u104 (R u100 Z1861 100) 104) 116)
  have u68 := (R u116 (R u104 (R u100 Z1863 100) 104) 116)
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s38209 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4229,Z7218,(R u1 Z3 1)⟩,⟨(R u1 Z825 1),(R (R Z5069 u84 84) u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z5461,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z3030 57),Z6040,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z269,(R Z4379 u93 93),(R Z7598 u99 99),Z269⟩,⟨(R u30 Z1078 30),(R (R Z5182 u84 84) u127 127),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R (R Z2188 u98 98) u108 108),(R (R Z5565 u93 93) u127 127),(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨Z3412,Z6234,Z3412,Z3412⟩⟩,⟨⟨Z450,Z4662,Z450,Z450⟩,⟨(R Z1234 u84 84),(R Z5288 u117 117),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R Z2448 u127 127),Z5715,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3645,Z6426,Z3645,Z3645⟩⟩,⟨⟨Z680,Z4961,Z680,Z680⟩,⟨Z1579,(R Z5376 u90 90),Z1579,Z1579⟩,⟨Z2827,(R Z5836 u127 127),Z2827,Z2827⟩,⟨Z3858,(R Z6620 u98 98),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4274 u90 90),Z7293,(R u65 Z23 65)⟩,⟨Z879,(R (R Z5088 u84 84) u93 93),Z879,Z879⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5493 u127 127),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6080,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4407 u93 93) u117 117),(R (R Z7737 u28 28) u108 108),(R u7 Z308 7)⟩,⟨(R Z1124 u94 94),(R Z5202 u90 90),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2243,(R (R Z5582 u93 93) u117 117),Z2243,Z2243⟩,⟨Z3470,Z6296,Z3470,Z3470⟩⟩,⟨⟨(R Z515 u12 12),(R Z4726 u127 127),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1363 u28 28),(R Z5312 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2512 57),(R Z5760 u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3713,Z6470,Z3713,Z3713⟩⟩,⟨⟨(R u7 Z716 7),Z4981,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1638,(R Z5392 u90 90),Z1638,Z1638⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z5858 u117 117),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨Z3886,(R Z6698 u108 108),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4298 u90 90) u117 117),(R Z7457 u108 108),(R u1 Z40 1)⟩,⟨Z941,(R Z5116 u84 84),Z941,Z941⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z5516 u93 93),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨Z3318,(R Z6132 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z328 71),Z4444,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1161 71),(R Z5227 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2336,Z5611,Z2336,Z2336⟩,⟨Z3521,Z6350,Z3521,Z3521⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),Z4926,(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨(R u76 Z1430 76),(R (R Z5330 u90 90) u93 93),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2613,(R Z5787 u127 127),Z2613,Z2613⟩,⟨Z3762,Z6512,Z3762,Z3762⟩⟩,⟨⟨Z754,Z5019,Z754,Z754⟩,⟨Z1729,(R (R Z5408 u90 90) u117 117),Z1729,Z1729⟩,⟨(R u57 Z2939 57),(R Z5964 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4114,(R (R Z6852 u68 68) u108 108),Z4114,Z4114⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4334,(R Z7540 u98 98),(R Z162 u12 12)⟩,⟨Z1023,(R Z5155 u84 84),Z1023,Z1023⟩,⟨(R u121 Z2123 121),(R Z5548 u93 93),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3352,Z6184,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z368 71),Z4590,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1200,(R Z5246 u127 127),Z1200,Z1200⟩,⟨Z2402,Z5633,Z2402,Z2402⟩,⟨Z3572,Z6390,Z3572,Z3572⟩⟩,⟨⟨Z623,(R Z4944 u90 90),Z623,Z623⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5347 u90 90),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u116 (R u100 Z2706 100) 116),(R Z5806 u127 127),(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩,⟨Z3806,(R Z6560 u28 28),Z3806,Z3806⟩⟩,⟨⟨(R u76 Z791 76),Z5045,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1885,(R Z5425 u93 93),Z1885,Z1885⟩,⟨(R u121 Z2958 121),(R Z5996 u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4138 u84 84),(R Z7010 u98 98),(R Z4138 u84 84),(R Z4138 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4242,Z7239,(R u1 Z7 1)⟩,⟨(R u65 Z840 65),(R (R Z5075 u84 84) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 Z1965 104),(R Z5472 u127 127),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u57 Z3034 57),Z6048,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z289,(R Z4391 u93 93),(R Z7615 u99 99),Z289⟩,⟨(R u30 Z1087 30),(R (R Z5188 u84 84) u117 117),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2197,(R Z5569 u93 93),Z2197,Z2197⟩,⟨Z3422,Z6248,Z3422,Z3422⟩⟩,⟨⟨(R Z462 u12 12),Z4686,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u57 Z1250 57),(R Z5297 u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2452 u127 127),Z5727,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3661,Z6438,Z3661,Z3661⟩⟩,⟨⟨Z693,(R Z4968 u93 93),Z693,Z693⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5380 u90 90),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2831,Z5841,Z2831,Z2831⟩,⟨Z3862,(R (R Z6638 u99 99) u108 108),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4280 u90 90),(R Z7325 u99 99),(R u65 Z27 65)⟩,⟨Z909,(R (R Z5101 u84 84) u127 127),Z909,Z909⟩,⟨(R u104 (R u100 Z2057 100) 104),(R Z5498 u127 127),(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨(R u126 Z3197 126),Z6102,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4412 u93 93),(R Z7773 u98 98),(R u7 Z315 7)⟩,⟨Z1129,(R Z5206 u90 90),Z1129,Z1129⟩,⟨(R Z2263 u36 36),(R (R Z5586 u93 93) u127 127),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3491,Z6308,Z3491,Z3491⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4907 u84 84) u93 93),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1373,(R Z5317 u90 90),Z1373,Z1373⟩,⟨(R u57 Z2522 57),(R Z5773 u127 127),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3729,Z6484,Z3729,Z3729⟩⟩,⟨⟨(R u7 Z723 7),Z4985,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5396 u90 90) u127 127),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z5862 u127 127),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R Z4058 u90 90),(R Z6761 u68 68),(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4303 u90 90),(R Z7491 u28 28),(R u1 Z45 1)⟩,⟨Z958,(R Z5121 u84 84),Z958,Z958⟩,⟨(R u57 Z2086 57),(R (R Z5520 u93 93) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3322,(R Z6144 u99 99),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z332 71),Z4464,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1169 71),(R (R Z5231 u93 93) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2345,(R Z5616 u127 127),Z2345,Z2345⟩,⟨Z3528,Z6358,Z3528,Z3528⟩⟩,⟨⟨(R (R u76 (R Z597 u68 68) 76) u108 108),Z4930,(R (R u76 (R Z597 u68 68) 76) u108 108),(R (R u76 (R Z597 u68 68) 76) u108 108)⟩,⟨(R u30 Z1450 30),(R (R Z5334 u90 90) u93 93),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R Z2635 u52 52),(R Z5792 u117 117),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3778,Z6524,Z3778,Z3778⟩⟩,⟨⟨Z773,(R Z5025 u117 117),Z773,Z773⟩,⟨(R Z1734 u36 36),(R (R Z5412 u90 90) u117 117),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u57 Z2946 57),(R Z5972 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4121 u84 84),(R (R Z6866 u68 68) u99 99),(R Z4121 u84 84),(R Z4121 u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z4352,Z7577,(R (R Z166 u12 12) u36 36)⟩,⟨Z1038,(R Z5163 u84 84),Z1038,Z1038⟩,⟨Z2138,(R Z5552 u93 93),Z2138,Z2138⟩,⟨Z3359,(R Z6194 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u1 Z389 1),Z4603,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1207,Z5270,Z1207,Z1207⟩,⟨Z2411,(R Z5642 u127 127),Z2411,Z2411⟩,⟨Z3609,Z6402,Z3609,Z3609⟩⟩,⟨⟨Z647,(R (R Z4948 u90 90) u117 117),Z647,Z647⟩,⟨Z1554,(R (R Z5351 u90 90) u127 127),Z1554,Z1554⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5816 u127 127),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3823,(R Z6572 u98 98),Z3823,Z3823⟩⟩,⟨⟨(R u76 Z797 76),(R (R Z5053 u117 117) u127 127),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1897,(R Z5429 u93 93),Z1897,Z1897⟩,⟨(R u121 Z2962 121),(R (R Z6004 u68 68) u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4171 u84 84),Z7068,(R Z4171 u84 84),(R Z4171 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4258 u90 90) u93 93),(R Z7258 u99 99),(R u1 Z15 1)⟩,⟨(R u65 Z851 65),(R (R Z5080 u84 84) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1990 7),(R Z5480 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3058 121),Z6058,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z293,(R Z4399 u93 93),(R (R Z7648 u28 28) u108 108),Z293⟩,⟨Z1105,(R Z5193 u90 90),Z1105,Z1105⟩,⟨Z2210,(R Z5574 u93 93),Z2210,Z2210⟩,⟨Z3428,Z6260,Z3428,Z3428⟩⟩,⟨⟨Z473,Z4702,Z473,Z473⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5303 u117 117),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z5748 u117 117),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3668,Z6450,Z3668,Z3668⟩⟩,⟨⟨(R Z702 u94 94),(R Z4972 u93 93),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5384 u90 90),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2837,(R Z5847 u117 117),Z2837,Z2837⟩,⟨Z3868,(R Z6652 u99 99),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4286 u90 90),(R Z7362 u98 98),(R u65 Z32 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5107 u84 84) u93 93),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u104 (R u100 Z2067 100) 104),(R (R Z5505 u117 117) u127 127),(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R u126 Z3207 126),Z6114,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4418 u93 93) u127 127),(R (R Z7827 u99 99) u108 108),(R u71 Z319 71)⟩,⟨(R u7 Z1139 7),Z5216,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2295,Z5601,Z2295,Z2295⟩,⟨Z3505,(R Z6318 u98 98),Z3505,Z3505⟩⟩,⟨⟨(R u76 Z529 76),(R Z4915 u84 84),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1388,(R Z5321 u90 90),Z1388,Z1388⟩,⟨Z2560,(R Z5778 u127 127),Z2560,Z2560⟩,⟨Z3737,(R Z6496 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R u71 Z739 71),Z4989,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1659,(R Z5400 u90 90),Z1659,Z1659⟩,⟨(R (R (R Z2901 u40 40) u52 52) u54 54),(R Z5869 u117 117),(R (R (R Z2901 u40 40) u52 52) u54 54),(R (R (R Z2901 u40 40) u52 52) u54 54)⟩,⟨(R Z4065 u93 93),(R (R Z6796 u28 28) u68 68),(R Z4065 u93 93),(R Z4065 u93 93)⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),(R Z4308 u90 90),Z7501,(R (R Z87 u68 68) u98 98)⟩,⟨(R Z968 u84 84),(R (R Z5144 u84 84) u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u57 Z2095 57),(R (R Z5538 u93 93) u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3326,Z6160,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z336 7),Z4554,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1175 71),Z5236,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u126 Z2382 126),Z5622,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3547,Z6366,Z3547,Z3547⟩⟩,⟨⟨Z603,Z4934,Z603,Z603⟩,⟨Z1461,(R (R Z5338 u90 90) u93 93),Z1461,Z1461⟩,⟨(R Z2665 u99 99),Z5797,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3784,(R Z6536 u28 28),Z3784,Z3784⟩⟩,⟨⟨(R Z781 u12 12),(R Z5032 u117 117),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R Z1788 u36 36),(R (R Z5416 u90 90) u127 127),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u121 Z2950 121),(R Z5980 u68 68),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R (R Z4126 u84 84) u90 90),Z6887,(R (R Z4126 u84 84) u90 90),(R (R Z4126 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4360,(R Z7584 u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1047,(R Z5169 u84 84),Z1047,Z1047⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5557 u93 93),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3376,(R Z6204 u98 98),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z418 65),(R Z4618 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1222,Z5275,Z1222,Z1222⟩,⟨Z2426,(R Z5647 u117 117),Z2426,Z2426⟩,⟨Z3616,(R Z6410 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z652,(R Z4952 u93 93),Z652,Z652⟩,⟨Z1558,(R Z5368 u90 90),Z1558,Z1558⟩,⟨(R u126 Z2809 126),Z5820,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3827,(R Z6586 u108 108),Z3827,Z3827⟩⟩,⟨⟨(R u76 Z801 76),(R (R Z5059 u84 84) u93 93),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R Z1920 u117 117),Z5435,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6016 u68 68) u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R (R Z4186 u84 84) u127 127),(R Z7167 u108 108),(R (R Z4186 u84 84) u127 127),(R (R Z4186 u84 84) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4262 u90 90),(R Z7269 u98 98),(R u65 Z19 65)⟩,⟨Z868,(R (R (R Z5084 u84 84) u90 90) u117 117),Z868,Z868⟩,⟨(R u7 Z1996 7),(R Z5487 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3071,Z6068,Z3071,Z3071⟩⟩,⟨⟨Z298,(R Z4403 u93 93),Z7702,Z298⟩,⟨Z1115,(R Z5198 u90 90),Z1115,Z1115⟩,⟨(R Z2238 u108 108),(R Z5578 u93 93),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3445,(R Z6280 u108 108),Z3445,Z3445⟩⟩,⟨⟨Z484,(R Z4712 u117 117),Z484,Z484⟩,⟨Z1341,(R Z5307 u117 117),Z1341,Z1341⟩,⟨(R u104 Z2489 104),Z5754,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3707,(R Z6462 u98 98),Z3707,Z3707⟩⟩,⟨⟨(R u7 Z707 7),(R Z4976 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1614,(R Z5388 u90 90),Z1614,Z1614⟩,⟨Z2848,(R Z5852 u127 127),Z2848,Z2848⟩,⟨Z3882,Z6670,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4291 u90 90),(R Z7403 u98 98),(R u1 Z36 1)⟩,⟨Z922,(R (R (R Z5111 u84 84) u93 93) u117 117),Z922,Z922⟩,⟨(R u104 Z2071 104),(R Z5512 u93 93),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6124,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),Z4432,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1146 7),(R Z5221 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5605,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3512,Z6328,Z3512,Z3512⟩⟩,⟨⟨(R u76 Z573 76),(R Z4921 u90 90),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1392,(R Z5325 u90 90),Z1392,Z1392⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5783 u117 117),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3756,(R Z6504 u98 98),Z3756,Z3756⟩⟩,⟨⟨(R u71 Z746 71),Z5014,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1703 65),(R (R Z5404 u90 90) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2911 116),(R Z5956 u68 68),(R u116 Z2911 116),(R u116 Z2911 116)⟩,⟨Z4069,(R (R Z6825 u68 68) u108 108),Z4069,Z4069⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4316 u93 93),Z7513,(R u7 (R u1 Z100 1) 7)⟩,⟨Z976,(R Z5150 u84 84),Z976,Z976⟩,⟨(R u121 Z2115 121),(R Z5544 u93 93),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3337,Z6176,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z342 7),Z4578,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1193,Z5240,Z1193,Z1193⟩,⟨(R u126 Z2391 126),(R Z5628 u117 117),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3564,(R Z6376 u99 99),Z3564,Z3564⟩⟩,⟨⟨Z615,(R Z4939 u90 90),Z615,Z615⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5343 u90 90),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u116 Z2697 116),(R Z5801 u127 127),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3792,(R Z6546 u28 28),Z3792,Z3792⟩⟩,⟨⟨(R u76 Z785 76),(R Z5038 u117 117),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1871,(R Z5421 u93 93),Z1871,Z1871⟩,⟨(R u121 Z2954 121),(R Z5988 u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R (R Z4133 u84 84) u93 93),(R Z6961 u28 28),(R (R Z4133 u84 84) u93 93),(R (R Z4133 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4369 u93 93),(R Z7591 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5175 u84 84),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R (R Z2183 u98 98) u108 108),(R Z5561 u93 93),(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨Z3385,(R Z6218 u108 108),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z431 65),(R Z4636 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1229 u84 84),Z5279,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2431,(R Z5652 u127 127),Z2431,Z2431⟩,⟨Z3635,(R Z6418 u98 98),Z3635,Z3635⟩⟩,⟨⟨Z657,Z4957,Z657,Z657⟩,⟨Z1566,(R (R Z5372 u90 90) u127 127),Z1566,Z1566⟩,⟨(R u126 Z2816 126),Z5829,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3831,(R (R Z6602 u98 98) u99 99),Z3831,Z3831⟩⟩,⟨⟨Z811,(R Z5065 u84 84),Z811,Z811⟩,⟨Z1924,(R Z5439 u117 117),Z1924,Z1924⟩,⟨(R u57 Z3020 57),(R Z6028 u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨Z4194,Z7202,Z4194,Z4194⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4230,(R Z7220 u99 99),(R u1 Z4 1)⟩,⟨(R u1 Z827 1),(R Z5071 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u104 Z1952 104),(R Z5463 u127 127),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u57 Z3031 57),Z6042,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z270,(R Z4382 u93 93),(R Z7601 u108 108),Z270⟩,⟨Z1079,(R (R Z5183 u84 84) u117 117),Z1079,Z1079⟩,⟨Z2189,(R Z5566 u93 93),Z2189,Z2189⟩,⟨Z3413,Z6236,Z3413,Z3413⟩⟩,⟨⟨Z459,Z4666,Z459,Z459⟩,⟨Z1235,Z5290,Z1235,Z1235⟩,⟨Z2449,Z5718,Z2449,Z2449⟩,⟨Z3647,Z6428,Z3647,Z3647⟩⟩,⟨⟨Z683,(R Z4962 u117 117),Z683,Z683⟩,⟨Z1584,(R Z5377 u90 90),Z1584,Z1584⟩,⟨Z2828,(R Z5837 u127 127),Z2828,Z2828⟩,⟨Z3859,(R Z6626 u98 98),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4275 u90 90),Z7298,(R u65 Z24 65)⟩,⟨Z882,(R Z5089 u84 84),Z882,Z882⟩,⟨(R u71 Z2018 71),(R Z5495 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u116 Z3106 116),(R Z6086 u108 108),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4408 u93 93) u117 117),(R (R Z7751 u28 28) u99 99),(R u7 Z309 7)⟩,⟨(R Z1126 u94 94),(R Z5203 u90 90),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2245,(R (R (R Z5583 u93 93) u117 117) u127 127),Z2245,Z2245⟩,⟨Z3471,Z6300,Z3471,Z3471⟩⟩,⟨⟨(R Z517 u12 12),(R Z4730 u127 127),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R Z1364 u28 28),(R (R Z5313 u90 90) u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2515 57),Z5765,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3716,Z6472,Z3716,Z3716⟩⟩,⟨⟨(R u7 Z719 7),Z4982,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1640,(R (R Z5393 u90 90) u117 117),Z1640,Z1640⟩,⟨(R Z2874 u117 117),(R (R Z5859 u117 117) u127 127),(R Z2874 u117 117),(R Z2874 u117 117)⟩,⟨Z3939,(R Z6700 u108 108),Z3939,Z3939⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4299 u90 90) u117 117),Z7458,(R u1 Z41 1)⟩,⟨Z942,(R Z5117 u84 84),Z942,Z942⟩,⟨(R u104 Z2076 104),(R (R Z5517 u93 93) u117 117),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3319,Z6136,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z329 71),Z4446,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1163 71),(R Z5228 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2339,Z5612,Z2339,Z2339⟩,⟨Z3522,Z6352,Z3522,Z3522⟩⟩,⟨⟨(R (R u76 (R Z594 u68 68) 76) u108 108),Z4927,(R (R u76 (R Z594 u68 68) 76) u108 108),(R (R u76 (R Z594 u68 68) 76) u108 108)⟩,⟨(R u76 Z1439 76),(R (R Z5331 u90 90) u93 93),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2625,(R Z5788 u127 127),Z2625,Z2625⟩,⟨Z3763,(R Z6518 u108 108),Z3763,Z3763⟩⟩,⟨⟨Z758,Z5021,Z758,Z758⟩,⟨Z1730,(R Z5409 u90 90),Z1730,Z1730⟩,⟨(R u57 Z2940 57),(R Z5966 u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4117 u127 127),(R Z6853 u68 68),(R Z4117 u127 127),(R Z4117 u127 127)⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4344,(R (R Z7542 u98 98) u108 108),(R (R Z163 u12 12) u36 36)⟩,⟨Z1027,(R (R Z5156 u84 84) u127 127),Z1027,Z1027⟩,⟨(R u121 Z2126 121),(R Z5549 u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3353,Z6188,Z3353,Z3353⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4594,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1203,Z5265,Z1203,Z1203⟩,⟨Z2404,(R Z5637 u127 127),Z2404,Z2404⟩,⟨Z3574,Z6392,Z3574,Z3574⟩⟩,⟨⟨Z625,(R Z4945 u90 90),Z625,Z625⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5348 u90 90) u117 117),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u116 (R u100 Z2709 100) 116),(R Z5810 u127 127),(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩,⟨Z3808,(R Z6566 u28 28),Z3808,Z3808⟩⟩,⟨⟨Z794,(R Z5046 u127 127),Z794,Z794⟩,⟨Z1893,(R Z5426 u93 93),Z1893,Z1893⟩,⟨(R u121 Z2959 121),(R (R Z5998 u68 68) u98 98),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4154 u84 84),(R Z7031 u108 108),(R Z4154 u84 84),(R Z4154 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4246,(R Z7244 u108 108),(R u1 Z10 1)⟩,⟨(R u65 Z843 65),(R (R Z5077 u84 84) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u104 Z1966 104),Z5474,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u121 Z3046 121),Z6052,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z290,(R Z4392 u93 93),(R Z7627 u108 108),Z290⟩,⟨Z1088,(R (R (R Z5189 u84 84) u117 117) u127 127),Z1088,Z1088⟩,⟨Z2198,(R Z5570 u93 93),Z2198,Z2198⟩,⟨Z3424,Z6252,Z3424,Z3424⟩⟩,⟨⟨(R Z466 u12 12),(R Z4690 u127 127),(R Z466 u12 12),(R Z466 u12 12)⟩,⟨(R u57 Z1251 57),Z5300,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2453 u127 127),(R Z5728 u117 117),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3663,Z6440,Z3663,Z3663⟩⟩,⟨⟨Z696,(R Z4969 u93 93),Z696,Z696⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5381 u90 90) u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2833,(R Z5842 u127 127),Z2833,Z2833⟩,⟨Z3863,(R Z6642 u99 99),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4282 u90 90),Z7344,(R u65 Z28 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5102 u84 84) u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u104 Z2059 104),(R Z5499 u117 117),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u126 Z3198 126),Z6104,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4414 u93 93),(R (R Z7778 u99 99) u108 108),(R u7 Z316 7)⟩,⟨(R u7 Z1132 7),(R (R Z5207 u90 90) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2264 u12 12) u36 36),Z5598,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z3498,(R Z6310 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u76 Z523 76),(R Z4908 u84 84),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1375,(R Z5318 u90 90),Z1375,Z1375⟩,⟨(R u121 Z2535 121),(R Z5775 u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3732,Z6490,Z3732,Z3732⟩⟩,⟨⟨(R u7 Z725 7),Z4986,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5397 u90 90),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2878,(R Z5864 u117 117),Z2878,Z2878⟩,⟨(R Z4059 u90 90),(R Z6770 u68 68),(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4304 u90 90),(R Z7494 u99 99),(R u65 Z66 65)⟩,⟨(R Z964 u84 84),(R (R Z5123 u84 84) u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u57 Z2089 57),(R Z5532 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3323,Z6148,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z333 71),(R Z4466 u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1171 71),(R Z5232 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2346,Z5618,Z2346,Z2346⟩,⟨Z3534,Z6360,Z3534,Z3534⟩⟩,⟨⟨(R (R u76 (R Z598 u68 68) 76) u108 108),Z4931,(R (R u76 (R Z598 u68 68) 76) u108 108),(R (R u76 (R Z598 u68 68) 76) u108 108)⟩,⟨(R u30 Z1452 30),(R (R Z5335 u90 90) u93 93),(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R Z2637 u52 52),Z5794,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3780,Z6530,Z3780,Z3780⟩⟩,⟨⟨Z774,Z5027,Z774,Z774⟩,⟨(R Z1735 u36 36),(R (R Z5413 u90 90) u117 117),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u57 Z2947 57),(R Z5974 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4122 u84 84),(R (R Z6870 u68 68) u108 108),(R Z4122 u84 84),(R Z4122 u84 84)⟩⟩⟩,⟨⟨⟨Z194,(R Z4354 u117 117),(R Z7578 u28 28),Z194⟩,⟨Z1041,(R (R Z5164 u84 84) u127 127),Z1041,Z1041⟩,⟨Z2140,(R Z5554 u93 93),Z2140,Z2140⟩,⟨Z3372,(R Z6196 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u1 Z392 1),(R Z4608 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1210,Z5271,Z1210,Z1210⟩,⟨Z2413,(R Z5643 u117 117),Z2413,Z2413⟩,⟨Z3610,Z6404,Z3610,Z3610⟩⟩,⟨⟨(R Z649 u93 93),(R Z4949 u90 90),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1555,(R Z5363 u90 90),Z1555,Z1555⟩,⟨(R (R Z2741 u54 54) u61 61),Z5817,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3824,(R Z6574 u99 99),Z3824,Z3824⟩⟩,⟨⟨Z798,(R Z5055 u127 127),Z798,Z798⟩,⟨Z1902,(R (R Z5430 u93 93) u127 127),Z1902,Z1902⟩,⟨(R u121 Z2963 121),(R Z6006 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4180 u84 84),Z7096,(R Z4180 u84 84),(R Z4180 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4259 u90 90) u93 93),(R Z7261 u108 108),(R u1 Z16 1)⟩,⟨(R u65 Z853 65),(R (R Z5081 u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1992 7),Z5481,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3059 121),Z6060,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z294,(R Z4400 u93 93),(R Z7674 u108 108),Z294⟩,⟨Z1108,(R (R Z5194 u90 90) u93 93),Z1108,Z1108⟩,⟨Z2212,(R Z5575 u93 93),Z2212,Z2212⟩,⟨Z3430,(R Z6264 u98 98),Z3430,Z3430⟩⟩,⟨⟨(R u76 Z477 76),Z4704,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u30 Z1294 30),Z5304,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z5749 u117 117) u127 127),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3671,Z6452,Z3671,Z3671⟩⟩,⟨⟨(R Z703 u94 94),(R Z4973 u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1606,(R Z5385 u90 90),Z1606,Z1606⟩,⟨Z2839,(R (R Z5849 u117 117) u127 127),Z2839,Z2839⟩,⟨Z3875,(R Z6658 u108 108),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4288 u90 90),(R Z7366 u108 108),(R u65 Z33 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5108 u84 84) u93 93),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u104 (R u100 Z2068 100) 104),(R Z5508 u127 127),(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6116,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4419 u93 93) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1141 7),Z5217,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2306,Z5602,Z2306,Z2306⟩,⟨Z3506,(R Z6320 u98 98),Z3506,Z3506⟩⟩,⟨⟨Z535,(R (R Z4917 u84 84) u117 117),Z535,Z535⟩,⟨Z1389,(R Z5322 u90 90),Z1389,Z1389⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5779 u117 117),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3738,Z6498,Z3738,Z3738⟩⟩,⟨⟨(R u71 Z740 71),(R Z4990 u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1663 1),(R Z5401 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2903 u40 40) u52 52) u64 64),(R (R Z5871 u117 117) u127 127),(R (R (R Z2903 u40 40) u52 52) u64 64),(R (R (R Z2903 u40 40) u52 52) u64 64)⟩,⟨(R Z4066 u93 93),(R (R Z6802 u68 68) u108 108),(R Z4066 u93 93),(R Z4066 u93 93)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4309 u90 90) u127 127),(R Z7502 u28 28),Z88⟩,⟨Z969,(R Z5145 u84 84),Z969,Z969⟩,⟨(R u57 Z2100 57),(R Z5540 u93 93),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3331,Z6168,Z3331,Z3331⟩⟩,⟨⟨(R u7 Z337 7),Z4562,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1177,Z5237,Z1177,Z1177⟩,⟨(R u126 Z2384 126),Z5623,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3548,Z6368,Z3548,Z3548⟩⟩,⟨⟨Z605,(R Z4936 u127 127),Z605,Z605⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R (R Z5339 u90 90) u93 93) u127 127),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u116 Z2693 116),(R Z5798 u117 117),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3786,(R (R Z6538 u28 28) u98 98),Z3786,Z3786⟩⟩,⟨⟨Z782,(R Z5035 u127 127),Z782,Z782⟩,⟨(R Z1789 u36 36),(R (R Z5417 u90 90) u127 127),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u121 Z2951 121),(R Z5982 u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R Z4127 u84 84) u90 90),Z6918,(R (R Z4127 u84 84) u90 90),(R (R Z4127 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4362,(R Z7588 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1049,(R (R Z5171 u84 84) u127 127),Z1049,Z1049⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5558 u93 93) u127 127),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3378,(R Z6206 u99 99),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z422 65),(R Z4620 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1223,(R Z5276 u127 127),Z1223,Z1223⟩,⟨Z2427,(R Z5648 u117 117),Z2427,Z2427⟩,⟨Z3620,(R Z6412 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z653,Z4953,Z653,Z653⟩,⟨Z1560,(R (R Z5369 u90 90) u117 117),Z1560,Z1560⟩,⟨(R u126 Z2812 126),Z5821,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3828,(R Z6588 u108 108),Z3828,Z3828⟩⟩,⟨⟨(R u76 Z803 76),(R Z5062 u84 84),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R Z1921 u117 117),Z5436,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6018 u68 68),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R Z4190 u90 90),Z7175,(R Z4190 u90 90),(R Z4190 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4263 u90 90),(R Z7275 u99 99),(R u65 Z20 65)⟩,⟨Z875,(R (R Z5085 u84 84) u90 90),Z875,Z875⟩,⟨(R u7 Z1997 7),Z5488,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6074 u99 99),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4404 u93 93),(R (R Z7714 u99 99) u108 108),(R u7 Z304 7)⟩,⟨Z1118,(R Z5199 u90 90),Z1118,Z1118⟩,⟨(R (R Z2239 u99 99) u108 108),(R Z5579 u93 93),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3446,Z6284,Z3446,Z3446⟩⟩,⟨⟨(R Z491 u90 90),(R Z4716 u117 117),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1352,(R Z5308 u117 117),Z1352,Z1352⟩,⟨(R (R Z2503 u108 108) u128 128),Z5755,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3708,(R Z6464 u98 98),Z3708,Z3708⟩⟩,⟨⟨(R u7 Z710 7),(R Z4977 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u30 Z1620 30),(R (R Z5389 u90 90) u127 127),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2849,(R Z5853 u117 117),Z2849,Z2849⟩,⟨Z3883,Z6672,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4294 u90 90),(R Z7413 u28 28),(R u1 Z37 1)⟩,⟨Z926,(R (R Z5112 u84 84) u93 93),Z926,Z926⟩,⟨(R u104 Z2072 104),(R Z5513 u93 93),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6126,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),Z4434,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1148 7),(R Z5222 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5607 u127 127),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3515,(R Z6334 u108 108),Z3515,Z3515⟩⟩,⟨⟨(R u76 Z575 76),Z4922,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1393,(R (R Z5326 u90 90) u127 127),Z1393,Z1393⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z5784 u117 117),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3758,(R Z6506 u99 99),Z3758,Z3758⟩⟩,⟨⟨(R u71 Z748 71),Z5015,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1706 u98 98) u99 99),(R Z5405 u90 90),(R (R Z1706 u98 98) u99 99),(R (R Z1706 u98 98) u99 99)⟩,⟨(R u104 Z2914 104),(R Z5958 u68 68),(R u104 Z2914 104),(R u104 Z2914 104)⟩,⟨Z4082,(R (R Z6829 u28 28) u68 68),Z4082,Z4082⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4318,(R Z7518 u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨Z982,(R Z5151 u84 84),Z982,Z982⟩,⟨(R u121 Z2117 121),(R Z5545 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3339,Z6178,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z362 71),Z4579,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1195,Z5241,Z1195,Z1195⟩,⟨(R u126 Z2393 126),Z5629,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3568,Z6378,Z3568,Z3568⟩⟩,⟨⟨Z618,(R Z4941 u90 90),Z618,Z618⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5344 u90 90),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u116 (R u100 Z2698 100) 116),(R Z5803 u117 117),(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩,⟨Z3801,(R Z6548 u28 28),Z3801,Z3801⟩⟩,⟨⟨Z787,Z5040,Z787,Z787⟩,⟨Z1876,(R Z5422 u93 93),Z1876,Z1876⟩,⟨(R u121 Z2955 121),(R (R Z5990 u28 28) u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R (R Z4134 u84 84) u93 93),(R (R Z6997 u28 28) u108 108),(R (R Z4134 u84 84) u93 93),(R (R Z4134 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4370 u93 93),(R (R Z7593 u28 28) u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5176 u84 84),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z2185 u108 108),(R (R Z5562 u93 93) u117 117),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3386,Z6222,Z3386,Z3386⟩⟩,⟨⟨Z436,Z4642,Z436,Z436⟩,⟨(R Z1231 u84 84),Z5280,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2432,Z5708,Z2432,Z2432⟩,⟨Z3641,(R Z6420 u98 98),Z3641,Z3641⟩⟩,⟨⟨Z663,Z4958,Z663,Z663⟩,⟨Z1574,(R Z5373 u90 90),Z1574,Z1574⟩,⟨(R u126 Z2818 126),(R Z5831 u127 127),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3833,(R Z6606 u98 98),Z3833,Z3833⟩⟩,⟨⟨(R u1 Z814 1),(R Z5066 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1931,Z5441,Z1931,Z1931⟩,⟨(R u57 Z3021 57),Z6032,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4199 u93 93),Z7212,(R Z4199 u93 93),(R Z4199 u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4231,(R Z7223 u108 108),(R u1 Z5 1)⟩,⟨(R u1 Z828 1),(R (R Z5072 u84 84) u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u104 Z1953 104),Z5467,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u57 Z3032 57),Z6044,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z287,(R Z4384 u93 93),Z7604,Z287⟩,⟨(R u30 Z1081 30),(R (R Z5186 u84 84) u127 127),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2194,(R Z5567 u93 93),Z2194,Z2194⟩,⟨Z3415,Z6240,Z3415,Z3415⟩⟩,⟨⟨Z460,(R Z4670 u127 127),Z460,Z460⟩,⟨(R u57 Z1239 57),Z5292,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2450 u127 127),Z5719,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3649,(R Z6434 u108 108),Z3649,Z3649⟩⟩,⟨⟨Z687,(R Z4965 u127 127),Z687,Z687⟩,⟨Z1585,(R (R Z5378 u90 90) u117 117),Z1585,Z1585⟩,⟨Z2829,(R Z5839 u117 117),Z2829,Z2829⟩,⟨Z3860,(R Z6628 u98 98),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4276 u90 90),(R Z7312 u98 98),(R u65 Z25 65)⟩,⟨Z889,(R Z5094 u84 84),Z889,Z889⟩,⟨(R u71 Z2019 71),Z5496,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3120 u108 108) u128 128),Z6092,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4409 u93 93),(R (R Z7763 u28 28) u108 108),(R u7 Z311 7)⟩,⟨(R Z1127 u94 94),(R (R Z5204 u90 90) u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2248,(R Z5584 u93 93),Z2248,Z2248⟩,⟨Z3472,Z6304,Z3472,Z3472⟩⟩,⟨⟨(R Z518 u12 12),(R Z4904 u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1365 u28 28),(R Z5314 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u57 Z2518 57),Z5768,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3725,(R Z6480 u108 108),Z3725,Z3725⟩⟩,⟨⟨(R u7 Z720 7),Z4983,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1649,(R Z5394 u90 90),Z1649,Z1649⟩,⟨(R (R Z2875 u117 117) u127 127),Z5860,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,⟨Z3967,Z6708,Z3967,Z3967⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4300 u90 90) u117 117),(R Z7483 u108 108),(R u1 Z42 1)⟩,⟨Z943,(R Z5119 u84 84),Z943,Z943⟩,⟨(R u104 Z2080 104),(R Z5518 u93 93),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z3320,(R Z6138 u98 98),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z330 71),Z4450,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1165 71),(R Z5229 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2342,(R Z5613 u117 117),Z2342,Z2342⟩,⟨Z3524,Z6354,Z3524,Z3524⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),Z4928,(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5332 u90 90) u93 93),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2632,Z5790,Z2632,Z2632⟩,⟨Z3775,(R Z6520 u108 108),Z3775,Z3775⟩⟩,⟨⟨Z761,Z5022,Z761,Z761⟩,⟨Z1732,(R Z5410 u90 90),Z1732,Z1732⟩,⟨(R u57 Z2941 57),(R Z5968 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4118 u127 127),(R (R (R Z6856 u68 68) u98 98) u99 99),(R Z4118 u127 127),(R Z4118 u127 127)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4346,(R Z7561 u108 108),(R Z164 u36 36)⟩,⟨Z1032,(R Z5158 u84 84),Z1032,Z1032⟩,⟨(R u121 Z2128 121),(R (R Z5550 u93 93) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3355,Z6190,Z3355,Z3355⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4598,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1205,(R Z5267 u127 127),Z1205,Z1205⟩,⟨Z2407,(R Z5639 u117 117),Z2407,Z2407⟩,⟨Z3575,Z6398,Z3575,Z3575⟩⟩,⟨⟨Z632,(R Z4946 u90 90),Z632,Z632⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5349 u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u116 (R Z2714 u84 84) 116),Z5814,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,⟨Z3809,(R Z6568 u28 28),Z3809,Z3809⟩⟩,⟨⟨(R u76 Z795 76),(R Z5050 u127 127),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1894,(R (R Z5427 u93 93) u117 117),Z1894,Z1894⟩,⟨(R u121 Z2960 121),(R (R Z6000 u68 68) u98 98),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4162 u84 84),Z7050,(R Z4162 u84 84),(R Z4162 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4254 u90 90),Z7245,(R u1 Z11 1)⟩,⟨(R u65 Z847 65),(R (R Z5078 u84 84) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1975 u98 98),Z5476,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u121 Z3047 121),Z6054,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z291,(R Z4394 u93 93),Z7631,Z291⟩,⟨(R Z1099 u54 54),(R (R Z5191 u84 84) u127 127),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z2204,(R (R Z5571 u93 93) u127 127),Z2204,Z2204⟩,⟨Z3425,(R Z6254 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u76 Z467 76),Z4698,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 Z1276 121),Z5301,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2454,Z5735,Z2454,Z2454⟩,⟨Z3665,Z6446,Z3665,Z3665⟩⟩,⟨⟨(R Z699 u94 94),(R Z4970 u93 93),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5382 u90 90),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2834,Z5844,Z2834,Z2834⟩,⟨Z3864,(R Z6644 u99 99),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4283 u90 90),(R Z7353 u28 28),(R u65 Z29 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5104 u84 84) u93 93),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z5500,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u126 Z3204 126),Z6108,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4415 u93 93),(R Z7779 u99 99),(R u7 Z317 7)⟩,⟨(R u7 Z1135 7),(R Z5208 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2266 u12 12) u36 36),Z5599,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨Z3501,(R Z6312 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u76 Z525 76),(R Z4912 u84 84),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1378,(R Z5319 u90 90),Z1378,Z1378⟩,⟨(R u121 Z2541 121),Z5776,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3733,Z6492,Z3733,Z3733⟩⟩,⟨⟨(R u71 Z733 71),(R Z4987 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5398 u90 90),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),Z5866,(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩,⟨(R Z4060 u90 90),(R (R Z6771 u68 68) u98 98),(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4306 u90 90),Z7495,(R u65 Z67 65)⟩,⟨(R Z966 u84 84),(R Z5124 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u57 Z2091 57),(R Z5535 u93 93),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3324,(R Z6156 u108 108),Z3324,Z3324⟩⟩,⟨⟨Z334,(R Z4467 u127 127),Z334,Z334⟩,⟨(R u71 Z1172 71),(R Z5233 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u126 Z2377 126),Z5619,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3545,(R Z6362 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z599,Z4932,Z599,Z599⟩,⟨(R u30 Z1455 30),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u116 Z2643 116),(R Z5795 u127 127),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3782,Z6532,Z3782,Z3782⟩⟩,⟨⟨(R Z779 u12 12),(R Z5028 u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1736 u36 36),(R (R (R Z5414 u90 90) u117 117) u127 127),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5976 u68 68),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4123 u84 84),(R (R Z6878 u68 68) u108 108),(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4356 u117 117),(R Z7580 u98 98),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1044,(R Z5167 u84 84),Z1044,Z1044⟩,⟨Z2145,(R (R Z5555 u93 93) u117 117),Z2145,Z2145⟩,⟨Z3373,Z6198,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z398 1),Z4610,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1212,Z5272,Z1212,Z1212⟩,⟨Z2415,Z5644,Z2415,Z2415⟩,⟨Z3611,Z6406,Z3611,Z3611⟩⟩,⟨⟨(R Z650 u93 93),(R Z4950 u90 90),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1556,(R Z5364 u90 90),Z1556,Z1556⟩,⟨(R (R Z2743 u54 54) u61 61),Z5818,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3825,(R Z6576 u99 99),Z3825,Z3825⟩⟩,⟨⟨Z799,(R Z5056 u127 127),Z799,Z799⟩,⟨Z1908,Z5432,Z1908,Z1908⟩,⟨(R u121 Z2964 121),(R Z6008 u68 68),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4182 u84 84),(R Z7097 u28 28),(R Z4182 u84 84),(R Z4182 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4260 u90 90) u93 93),Z7262,(R u1 Z17 1)⟩,⟨Z864,(R (R Z5082 u84 84) u90 90),Z864,Z864⟩,⟨(R u7 Z1993 7),(R Z5484 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3060 121),(R Z6062 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z295,(R Z4401 u93 93),Z7699,Z295⟩,⟨Z1112,(R Z5195 u90 90),Z1112,Z1112⟩,⟨(R (R Z2236 u99 99) u108 108),(R (R Z5576 u93 93) u127 127),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3441,(R Z6268 u99 99),Z3441,Z3441⟩⟩,⟨⟨(R u76 Z479 76),(R Z4706 u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u30 Z1305 30),Z5305,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z5750,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3672,(R Z6456 u28 28),Z3672,Z3672⟩⟩,⟨⟨(R Z704 u94 94),(R Z4974 u93 93),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u30 Z1608 30),(R (R Z5386 u90 90) u117 117),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2840,Z5850,Z2840,Z2840⟩,⟨Z3880,(R Z6660 u108 108),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4289 u90 90),(R Z7384 u108 108),(R u65 Z34 65)⟩,⟨Z917,(R (R Z5109 u84 84) u93 93),Z917,Z917⟩,⟨(R u104 (R u100 Z2069 100) 104),(R Z5510 u93 93),(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨Z3231,Z6118,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4420 u93 93) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1143 7),(R Z5218 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2310,Z5603,Z2310,Z2310⟩,⟨Z3509,(R Z6322 u99 99),Z3509,Z3509⟩⟩,⟨⟨Z538,(R Z4919 u84 84),Z538,Z538⟩,⟨Z1390,(R (R Z5323 u90 90) u117 117),Z1390,Z1390⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z5780,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3739,Z6500,Z3739,Z3739⟩⟩,⟨⟨(R u71 Z742 71),Z5007,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1666 1),(R (R Z5402 u90 90) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R Z5872 u127 127),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩,⟨(R Z4067 u93 93),(R (R Z6808 u28 28) u68 68),(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4310 u90 90) u127 127),Z7503,(R u7 (R u1 Z89 1) 7)⟩,⟨Z971,(R Z5146 u84 84),Z971,Z971⟩,⟨(R u57 Z2102 57),(R (R Z5541 u93 93) u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3333,Z6172,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z339 7),Z4566,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1182,Z5238,Z1182,Z1182⟩,⟨(R u126 Z2386 126),(R Z5624 u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3550,(R Z6370 u98 98),Z3550,Z3550⟩⟩,⟨⟨Z606,(R Z4937 u90 90),Z606,Z606⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5341 u90 90),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u116 Z2694 116),Z5799,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3787,(R (R Z6542 u28 28) u99 99),Z3787,Z3787⟩⟩,⟨⟨(R Z783 u12 12),Z5036,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1790 u36 36),(R Z5418 u93 93),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u121 Z2952 121),(R Z5984 u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R (R Z4128 u84 84) u90 90),Z6932,(R (R Z4128 u84 84) u90 90),(R (R Z4128 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4364,(R (R Z7589 u28 28) u98 98),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1072 u117 117),(R Z5172 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5559 u93 93),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3382,(R Z6208 u99 99),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z424 65),Z4630,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1224,Z5277,Z1224,Z1224⟩,⟨Z2428,(R (R Z5649 u117 117) u127 127),Z2428,Z2428⟩,⟨Z3632,Z6414,Z3632,Z3632⟩⟩,⟨⟨Z654,Z4955,Z654,Z654⟩,⟨Z1562,(R Z5370 u90 90),Z1562,Z1562⟩,⟨(R u126 Z2813 126),(R Z5827 u127 127),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3829,Z6592,Z3829,Z3829⟩⟩,⟨⟨Z804,(R Z5063 u84 84),Z804,Z804⟩,⟨(R Z1922 u117 117),Z5437,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z3018,(R Z6020 u68 68),Z3018,Z3018⟩,⟨(R Z4191 u90 90),Z7179,(R Z4191 u90 90),(R Z4191 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4271 u90 90),(R Z7287 u108 108),(R u65 Z21 65)⟩,⟨Z877,(R (R Z5086 u84 84) u90 90),Z877,Z877⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5490 u117 117),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6076 u99 99),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4405 u93 93) u117 117),(R Z7715 u99 99),(R u7 Z305 7)⟩,⟨Z1121,(R Z5200 u90 90),Z1121,Z1121⟩,⟨(R (R Z2240 u99 99) u108 108),(R (R Z5580 u93 93) u127 127),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3447,Z6292,Z3447,Z3447⟩⟩,⟨⟨Z493,(R (R Z4717 u117 117) u127 127),Z493,Z493⟩,⟨Z1358,(R (R Z5309 u117 117) u127 127),Z1358,Z1358⟩,⟨Z2507,Z5758,Z2507,Z2507⟩,⟨Z3710,(R Z6466 u99 99),Z3710,Z3710⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4978 u93 93) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5390 u90 90),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2850,Z5854,Z2850,Z2850⟩,⟨Z3884,(R Z6690 u108 108),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4295 u90 90),(R Z7426 u98 98),(R u1 Z38 1)⟩,⟨Z938,(R (R Z5113 u84 84) u93 93),Z938,Z938⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z5514 u93 93),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6128,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),Z4440,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1149 7),(R Z5224 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5608,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3517,Z6340,Z3517,Z3517⟩⟩,⟨⟨(R u76 Z578 76),(R Z4923 u93 93),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u76 Z1426 76),(R (R Z5327 u90 90) u93 93),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u116 Z2590 116),(R (R Z5785 u117 117) u127 127),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3759,(R Z6508 u99 99),Z3759,Z3759⟩⟩,⟨⟨(R u71 Z749 71),(R Z5017 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1718,(R Z5406 u90 90),Z1718,Z1718⟩,⟨(R u116 (R u104 Z2916 104) 116),(R Z5960 u68 68),(R u116 (R u104 Z2916 104) 116),(R u116 (R u104 Z2916 104) 116)⟩,⟨Z4086,(R (R Z6835 u68 68) u108 108),Z4086,Z4086⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4319,(R Z7525 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5153 u84 84) u117 117),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u121 Z2119 121),(R Z5546 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3341,Z6180,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z363 71),Z4582,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1197,(R Z5243 u117 117),Z1197,Z1197⟩,⟨(R u126 Z2394 126),(R Z5631 u127 127),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3569,Z6380,Z3569,Z3569⟩⟩,⟨⟨Z620,(R Z4942 u90 90),Z620,Z620⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5345 u90 90),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u116 (R u100 Z2700 100) 116),Z5804,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩,⟨Z3803,(R (R Z6554 u28 28) u108 108),Z3803,Z3803⟩⟩,⟨⟨Z788,(R Z5041 u127 127),Z788,Z788⟩,⟨Z1877,(R Z5423 u93 93),Z1877,Z1877⟩,⟨(R u121 Z2956 121),(R (R Z5992 u28 28) u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R (R Z4135 u84 84) u93 93),(R Z7005 u108 108),(R (R Z4135 u84 84) u93 93),(R (R Z4135 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨Z247,(R Z4371 u93 93),(R Z7594 u28 28),Z247⟩,⟨Z1076,(R (R Z5179 u84 84) u117 117),Z1076,Z1076⟩,⟨(R (R Z2186 u98 98) u108 108),(R Z5563 u93 93),(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨Z3388,Z6224,Z3388,Z3388⟩⟩,⟨⟨Z440,(R Z4646 u127 127),Z440,Z440⟩,⟨Z1232,(R Z5284 u127 127),Z1232,Z1232⟩,⟨Z2434,Z5710,Z2434,Z2434⟩,⟨Z3642,(R Z6422 u99 99),Z3642,Z3642⟩⟩,⟨⟨(R u30 Z669 30),Z4959,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1577,(R Z5374 u90 90),Z1577,Z1577⟩,⟨Z2825,(R Z5832 u117 117),Z2825,Z2825⟩,⟨Z3835,(R (R Z6614 u98 98) u108 108),Z3835,Z3835⟩⟩,⟨⟨(R u1 Z817 1),(R Z5067 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z5442 u127 127),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z3022 57),Z6036,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R Z4200 u93 93),Z7216,(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4240 u117 117),Z7224,(R u1 Z6 1)⟩,⟨Z833,(R (R (R Z5074 u84 84) u90 90) u93 93),Z833,Z833⟩,⟨(R u104 Z1954 104),(R Z5469 u117 117),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u57 Z3033 57),Z6046,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z288,(R Z4386 u93 93),(R (R Z7614 u99 99) u108 108),Z288⟩,⟨Z1082,(R (R Z5187 u84 84) u117 117),Z1082,Z1082⟩,⟨Z2196,(R (R Z5568 u93 93) u117 117),Z2196,Z2196⟩,⟨Z3417,Z6244,Z3417,Z3417⟩⟩,⟨⟨(R Z461 u12 12),Z4682,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u57 Z1248 57),Z5296,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2451 u127 127),Z5723,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3651,(R Z6436 u108 108),Z3651,Z3651⟩⟩,⟨⟨Z689,(R Z4966 u93 93),Z689,Z689⟩,⟨(R Z1600 u93 93),(R Z5379 u90 90),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2830,Z5840,Z2830,Z2830⟩,⟨Z3861,(R Z6632 u99 99),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4278 u90 90),(R Z7322 u28 28),(R u65 Z26 65)⟩,⟨Z897,(R Z5100 u84 84),Z897,Z897⟩,⟨(R u71 Z2023 71),Z5497,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6100,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4411 u93 93),(R (R Z7765 u28 28) u108 108),(R u7 Z314 7)⟩,⟨(R Z1128 u94 94),(R Z5205 u90 90),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2254,(R (R Z5585 u93 93) u127 127),Z2254,Z2254⟩,⟨Z3477,Z6306,Z3477,Z3477⟩⟩,⟨⟨Z519,(R (R Z4905 u84 84) u90 90),Z519,Z519⟩,⟨Z1372,(R Z5316 u90 90),Z1372,Z1372⟩,⟨(R u57 Z2521 57),Z5771,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3727,Z6482,Z3727,Z3727⟩⟩,⟨⟨(R u7 Z722 7),Z4984,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1653 u94 94),(R Z5395 u90 90),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R Z2876 u127 127),(R Z5861 u127 127),(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨(R Z4057 u90 90),(R (R Z6756 u68 68) u98 98),(R Z4057 u90 90),(R Z4057 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4302 u90 90),Z7490,(R u1 Z44 1)⟩,⟨Z954,(R Z5120 u84 84),Z954,Z954⟩,⟨Z2083,(R Z5519 u93 93),Z2083,Z2083⟩,⟨Z3321,(R Z6142 u99 99),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z331 71),Z4458,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1167 71),(R Z5230 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2344,Z5614,Z2344,Z2344⟩,⟨Z3525,Z6356,Z3525,Z3525⟩⟩,⟨⟨(R (R u76 (R Z596 u68 68) 76) u108 108),Z4929,(R (R u76 (R Z596 u68 68) 76) u108 108),(R (R u76 (R Z596 u68 68) 76) u108 108)⟩,⟨(R u30 Z1449 30),(R (R Z5333 u90 90) u93 93),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R Z2634 u52 52),Z5791,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3776,Z6522,Z3776,Z3776⟩⟩,⟨⟨Z762,Z5023,Z762,Z762⟩,⟨(R Z1733 u36 36),(R (R Z5411 u90 90) u127 127),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u57 Z2945 57),(R Z5970 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4119 u127 127),(R (R Z6857 u68 68) u98 98),(R Z4119 u127 127),(R Z4119 u127 127)⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4350,(R Z7568 u28 28),(R (R Z165 u12 12) u36 36)⟩,⟨Z1034,(R Z5159 u84 84),Z1034,Z1034⟩,⟨Z2136,(R Z5551 u93 93),Z2136,Z2136⟩,⟨Z3357,Z6192,Z3357,Z3357⟩⟩,⟨⟨Z387,Z4602,Z387,Z387⟩,⟨Z1206,Z5268,Z1206,Z1206⟩,⟨Z2409,Z5640,Z2409,Z2409⟩,⟨Z3579,Z6400,Z3579,Z3579⟩⟩,⟨⟨(R Z646 u93 93),(R Z4947 u90 90),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1553,(R Z5350 u90 90),Z1553,Z1553⟩,⟨Z2735,(R Z5815 u127 127),Z2735,Z2735⟩,⟨Z3821,(R Z6570 u98 98),Z3821,Z3821⟩⟩,⟨⟨(R u76 Z796 76),(R Z5051 u117 117),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1895,(R Z5428 u93 93),Z1895,Z1895⟩,⟨(R u121 Z2961 121),(R (R Z6002 u68 68) u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4166 u84 84),Z7054,(R Z4166 u84 84),(R Z4166 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4256 u90 90),(R Z7254 u28 28),(R u1 Z13 1)⟩,⟨(R u65 Z849 65),(R (R Z5079 u84 84) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1977,Z5479,Z1977,Z1977⟩,⟨(R u121 Z3048 121),Z6056,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z292,(R Z4396 u93 93),(R Z7643 u28 28),Z292⟩,⟨Z1103,(R (R Z5192 u84 84) u127 127),Z1103,Z1103⟩,⟨Z2207,(R (R Z5573 u93 93) u117 117),Z2207,Z2207⟩,⟨Z3427,(R Z6256 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u76 Z470 76),Z4700,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 Z1277 121),(R Z5302 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2461,Z5736,Z2461,Z2461⟩,⟨Z3666,Z6448,Z3666,Z3666⟩⟩,⟨⟨(R Z701 u94 94),(R Z4971 u93 93),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1604 u127 127),(R Z5383 u90 90),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2836,(R Z5846 u127 127),Z2836,Z2836⟩,⟨Z3866,(R Z6650 u99 99),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4284 u90 90),(R (R Z7358 u28 28) u108 108),(R u65 Z31 65)⟩,⟨(R Z913 u84 84),(R (R Z5105 u84 84) u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z5502 u127 127),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u126 Z3205 126),Z6112,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4416 u93 93),(R Z7791 u108 108),(R u71 Z318 71)⟩,⟨(R u7 Z1137 7),Z5213,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2267 u12 12) u36 36),Z5600,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨Z3503,Z6316,Z3503,Z3503⟩⟩,⟨⟨(R u76 Z526 76),(R Z4914 u84 84),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1384,(R Z5320 u90 90),Z1384,Z1384⟩,⟨(R u121 Z2542 121),Z5777,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3735,(R Z6494 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R u71 Z736 71),Z4988,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5399 u90 90) u117 117),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z5868 u127 127),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨Z4062,(R (R Z6785 u68 68) u98 98),Z4062,Z4062⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4307 u90 90),(R Z7497 u108 108),(R u65 Z69 65)⟩,⟨(R Z967 u84 84),(R (R Z5126 u84 84) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u57 Z2093 57),(R Z5537 u93 93),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3325,Z6158,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z335 7),(R Z4539 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1174 71),(R (R Z5234 u93 93) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u126 Z2380 126),(R Z5621 u117 117),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3546,(R Z6364 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z602,(R Z4933 u117 117),Z602,Z602⟩,⟨Z1458,(R (R Z5337 u90 90) u93 93),Z1458,Z1458⟩,⟨(R u116 Z2646 116),Z5796,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3783,(R Z6534 u28 28),Z3783,Z3783⟩⟩,⟨⟨(R Z780 u12 12),Z5029,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1787 u36 36),(R Z5415 u90 90),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 Z2949 121),(R Z5978 u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4124 u84 84),(R (R Z6880 u68 68) u108 108),(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4358,(R Z7581 u99 99),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1046,(R (R Z5168 u84 84) u117 117),Z1046,Z1046⟩,⟨Z2151,(R Z5556 u93 93),Z2151,Z2151⟩,⟨Z3375,Z6200,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z415 65),Z4614,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1217,Z5274,Z1217,Z1217⟩,⟨Z2417,(R Z5646 u127 127),Z2417,Z2417⟩,⟨Z3613,Z6408,Z3613,Z3613⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4951 u90 90) u127 127),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1557,(R Z5366 u90 90),Z1557,Z1557⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z5819 u117 117),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3826,Z6580,Z3826,Z3826⟩⟩,⟨⟨Z800,(R (R Z5057 u84 84) u90 90),Z800,Z800⟩,⟨Z1919,Z5434,Z1919,Z1919⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6014 u68 68) u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4184 u84 84),(R Z7155 u99 99),(R Z4184 u84 84),(R Z4184 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4261 u90 90),Z7264,(R u1 Z18 1)⟩,⟨Z866,(R (R Z5083 u84 84) u90 90),Z866,Z866⟩,⟨(R u7 Z1995 7),Z5485,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3069 u127 127),(R Z6064 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z296,(R Z4402 u93 93),(R Z7701 u108 108),Z296⟩,⟨Z1114,(R Z5197 u90 90),Z1114,Z1114⟩,⟨(R (R Z2237 u99 99) u108 108),(R (R Z5577 u93 93) u117 117),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3443,Z6272,Z3443,Z3443⟩⟩,⟨⟨(R u76 Z481 76),(R Z4707 u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5306 u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z5752 u127 127),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3677,Z6460,Z3677,Z3677⟩⟩,⟨⟨Z705,(R (R Z4975 u93 93) u117 117),Z705,Z705⟩,⟨(R u30 Z1609 30),(R Z5387 u90 90),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2842,(R Z5851 u127 127),Z2842,Z2842⟩,⟨Z3881,Z6664,Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z35,(R Z4290 u90 90),(R Z7392 u108 108),Z35⟩,⟨Z919,(R (R Z5110 u84 84) u93 93),Z919,Z919⟩,⟨(R u104 Z2070 104),(R Z5511 u93 93),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6120,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),Z4430,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1145 7),Z5219,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5604 u117 117),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3510,(R Z6324 u99 99),Z3510,Z3510⟩⟩,⟨⟨Z545,(R (R Z4920 u84 84) u127 127),Z545,Z545⟩,⟨Z1391,(R Z5324 u90 90),Z1391,Z1391⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z5782 u127 127),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3754,(R Z6502 u98 98),Z3754,Z3754⟩⟩,⟨⟨(R u71 Z745 71),Z5012,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1672 1),(R Z5403 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 (R u104 Z2910 104) 116),(R Z5954 u68 68),(R u116 (R u104 Z2910 104) 116),(R u116 (R u104 Z2910 104) 116)⟩,⟨(R Z4068 u93 93),(R (R Z6814 u68 68) u108 108),(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4311 u90 90) u127 127),(R Z7512 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z973,(R Z5148 u84 84),Z973,Z973⟩,⟨(R u121 Z2112 121),(R Z5542 u93 93),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3335,Z6174,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z340 7),(R Z4575 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1187,Z5239,Z1187,Z1187⟩,⟨(R u126 Z2390 126),Z5625,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3563,(R Z6374 u99 99),Z3563,Z3563⟩⟩,⟨⟨Z609,(R (R Z4938 u90 90) u93 93),Z609,Z609⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5342 u90 90),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u116 (R u100 Z2695 100) 116),Z5800,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩,⟨Z3789,(R (R Z6544 u28 28) u99 99),Z3789,Z3789⟩⟩,⟨⟨(R Z784 u12 12),Z5037,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1791,(R Z5420 u93 93),Z1791,Z1791⟩,⟨(R u121 Z2953 121),(R Z5986 u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4130 u84 84),(R Z6938 u98 98),(R Z4130 u84 84),(R Z4130 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4366 u127 127),(R (R Z7590 u28 28) u99 99),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5174 u84 84) u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5560 u93 93),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3384,Z6212,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z428 65),Z4632,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1228,Z5278,Z1228,Z1228⟩,⟨Z2429,(R Z5651 u127 127),Z2429,Z2429⟩,⟨Z3633,Z6416,Z3633,Z3633⟩⟩,⟨⟨(R u30 Z655 30),Z4956,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1564,(R Z5371 u90 90),Z1564,Z1564⟩,⟨(R u126 Z2815 126),(R Z5828 u117 117),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3830,Z6600,Z3830,Z3830⟩⟩,⟨⟨Z808,(R Z5064 u84 84),Z808,Z808⟩,⟨(R Z1923 u117 117),Z5438,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z3019 57),(R Z6026 u68 68),(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R Z4192 u90 90),Z7193,(R Z4192 u90 90),(R Z4192 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4272 u90 90),Z7291,(R u65 Z22 65)⟩,⟨Z878,(R (R (R Z5087 u84 84) u90 90) u127 127),Z878,Z878⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5492,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6078,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4406 u93 93) u117 117),(R Z7727 u108 108),(R u7 Z306 7)⟩,⟨(R Z1123 u94 94),(R Z5201 u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2241 u99 99),(R (R Z5581 u93 93) u117 117),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3469,Z6294,Z3469,Z3469⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4720 u117 117) u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1359,(R Z5311 u127 127),Z1359,Z1359⟩,⟨(R u57 Z2509 57),Z5759,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3712,(R Z6468 u99 99),Z3712,Z3712⟩⟩,⟨⟨(R u7 Z714 7),Z4980,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1637,(R Z5391 u90 90),Z1637,Z1637⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z5856 u127 127),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨Z3885,(R Z6692 u108 108),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4296 u90 90),(R Z7436 u98 98),(R u1 Z39 1)⟩,⟨Z940,(R (R (R Z5114 u84 84) u93 93) u127 127),Z940,Z940⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z5515 u93 93),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨Z3317,(R Z6130 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z327 71),Z4442,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1158 71),(R Z5225 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2334,Z5610,Z2334,Z2334⟩,⟨Z3519,Z6348,Z3519,Z3519⟩⟩,⟨⟨(R u76 Z584 76),Z4924,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1427,(R (R Z5329 u90 90) u93 93),Z1427,Z1427⟩,⟨(R Z2611 u98 98),Z5786,(R Z2611 u98 98),(R Z2611 u98 98)⟩,⟨Z3760,Z6510,Z3760,Z3760⟩⟩,⟨⟨(R u71 Z751 71),Z5018,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1720,(R (R Z5407 u90 90) u127 127),Z1720,Z1720⟩,⟨(R u116 (R u104 Z2923 104) 116),(R Z5962 u68 68),(R u116 (R u104 Z2923 104) 116),(R u116 (R u104 Z2923 104) 116)⟩,⟨Z4092,(R (R (R Z6844 u28 28) u68 68) u108 108),Z4092,Z4092⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4332,(R (R Z7539 u98 98) u99 99),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5154 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u121 Z2121 121),(R (R Z5547 u93 93) u117 117),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3351,Z6182,Z3351,Z3351⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4586 u127 127),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1199,Z5244,Z1199,Z1199⟩,⟨Z2401,Z5632,Z2401,Z2401⟩,⟨Z3570,(R Z6386 u108 108),Z3570,Z3570⟩⟩,⟨⟨Z621,(R Z4943 u90 90),Z621,Z621⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5346 u90 90),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u116 (R u100 Z2704 100) 116),Z5805,(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩,⟨Z3805,(R Z6558 u28 28),Z3805,Z3805⟩⟩,⟨⟨(R u76 Z790 76),Z5042,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1879,(R Z5424 u93 93),Z1879,Z1879⟩,⟨(R u121 Z2957 121),(R Z5994 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R (R Z4136 u84 84) u93 93),(R (R Z7009 u98 98) u99 99),(R (R Z4136 u84 84) u93 93),(R (R Z4136 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨Z268,(R Z4372 u93 93),(R Z7596 u28 28),Z268⟩,⟨Z1077,(R Z5181 u84 84),Z1077,Z1077⟩,⟨(R Z2187 u98 98),(R Z5564 u93 93),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3390,Z6232,Z3390,Z3390⟩⟩,⟨⟨Z447,(R Z4648 u127 127),Z447,Z447⟩,⟨(R Z1233 u84 84),Z5287,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2438,Z5714,Z2438,Z2438⟩,⟨Z3644,(R Z6424 u99 99),Z3644,Z3644⟩⟩,⟨⟨Z679,Z4960,Z679,Z679⟩,⟨Z1578,(R Z5375 u90 90),Z1578,Z1578⟩,⟨Z2826,(R (R Z5834 u117 117) u127 127),Z2826,Z2826⟩,⟨Z3854,(R Z6618 u98 98),Z3854,Z3854⟩⟩,⟨⟨(R u1 Z823 1),(R Z5068 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5460 u117 117),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z3029 57),Z6038,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨Z4221,(R Z7217 u28 28),Z4221,Z4221⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38209 ok38209)
