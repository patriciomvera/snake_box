import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s20799 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 126453166194790) (lf 155653) (lf 155653)) (node (lf 11208532131) (lf 7010528436916257636364) (lf 11208532131) (lf 11208532131)) (lf 125908377215173) (lf 197919610052680)) (node (node (lf 42334217805837) (lf 125358554284104) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055131685) (lf 972858890352525332) (lf 26941055131685) (lf 26941055131685)) (lf 42336231399437) (lf 16577847519)) (node (node (lf 14295408787) (lf 6124949611188743929864) (lf 14295408787) (lf 14295408787)) (node (lf 12550856883) (lf 7010528450110397169700) (lf 12550856883) (lf 12550856883)) (lf 8855446076609906966672) (lf 3260711)) (node (node (lf 18143888187405) (lf 765686710423339016) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685107373) (lf 936856486981271620) (lf 12685107373) (lf 12685107373)) (lf 52232909938767) (lf 3219847))) (node (node (node (lf 1204363) (lf 136354743943196) (lf 1204363) (lf 1204363)) (node (lf 12148056197) (lf 7305793435686459179020) (lf 12148056197) (lf 12148056197)) (lf 98531217821735768159698950) (lf 13503521126143398363182)) (node (node (lf 1187975) (lf 16644866260) (lf 1187975) (lf 1187975)) (node (lf 6936768500368374268044) (lf 7305793441184017317910) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 8117504253868195217548) (lf 17248952545)) (node (node (lf 10256777031044682629126) (lf 7674512142180183867400) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1499191) (lf 101166210678822) (lf 1499191) (lf 1499191)) (lf 972894631594852500) (lf 3506491)) (node (node (lf 8117414157133615939724) (lf 7305766411889671651336) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12953575607) (lf 130854232637544) (lf 12953575607) (lf 12953575607)) (lf 1585320401457250336) (lf 837764098019508268))) (node (node (node (lf 10000375941) (lf 1080976072835465292) (lf 10000375941) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 693635713455046676) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 48933166964745) (lf 141303419117745)) (node (node (lf 3288473613) (lf 108860778528776) (lf 3288473613) (lf 3288473613)) (node (lf 11745452199) (lf 7453250302382673575962) (lf 11745452199) (lf 11745452199)) (lf 16040730831) (lf 3244301)) (node (node (lf 12416458889) (lf 7010456377123196321800) (lf 12416458889) (lf 12416458889)) (node (lf 136902151184567) (lf 7453277332776530870314) (lf 136902151184567) (lf 136902151184567)) (lf 136904298930377) (lf 3457357)) (node (node (lf 12819112095) (lf 8191291192222633558024) (lf 12819112095) (lf 12819112095)) (node (lf 106115691323553) (lf 8191327254005001420868) (lf 106115691323553) (lf 106115691323553)) (lf 9445746397716005126304) (lf 102263910383674))) (node (node (node (lf 1188959098322862084) (lf 136353670414390) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 32438747504683) (lf 972878684514615316) (lf 32438747504683) (lf 32438747504683)) (lf 972891882211819656) (lf 16712130743)) (node (node (lf 1812127763) (lf 111062083518506) (lf 1812127763) (lf 1812127763)) (node (lf 16174686383) (lf 7305676353091263610912) (lf 16174686383) (lf 16174686383)) (lf 132505178595533) (lf 3293463)) (node (node (lf 102814874558611) (lf 738665112659066888) (lf 102814874558611) (lf 102814874558611)) (node (lf 172627486793770) (lf 909828291610361904) (lf 172627486793770) (lf 172627486793770)) (lf 999920078253867162) (lf 3342697)) (node (node (lf 15100813471) (lf 7010456379322219577356) (lf 15100813471) (lf 15100813471)) (node (lf 14161584323) (lf 972891875701358672) (lf 14161584323) (lf 14161584323)) (lf 1892455) (lf 16644735115)))) (node (node (node (node (lf 286739) (lf 16644137066) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 828759097855049740) (lf 11476983971) (lf 11476983971)) (lf 117111747289221) (lf 1630363545428901930)) (node (node (lf 81000834017453136398098442) (lf 136354744303688) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1351106279510458404) (lf 7305604289999667413014) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 121510062301387) (lf 140753999085790)) (node (node (lf 10537312389) (lf 7010393326728413020168) (lf 10537312389) (lf 10537312389)) (node (lf 12550824083) (lf 7674737337554715590692) (lf 12550824083) (lf 12550824083)) (lf 14295916739) (lf 3195179)) (node (node (lf 88521223397525) (lf 7305703361494888349704) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953559197) (lf 936857586492899398) (lf 12953559197) (lf 12953559197)) (lf 15101321435) (lf 123154362793995))) (node (node (node (lf 1597587) (lf 1116998272247398444) (lf 1597587) (lf 1597587)) (node (lf 125905692565637) (lf 8191246158425383026700) (lf 125905692565637) (lf 125905692565637)) (lf 1035937878814244998) (lf 16175194287)) (node (node (lf 1302667) (lf 136354072313942) (lf 1302667) (lf 1302667)) (node (lf 8707709974640019669132) (lf 8191246163922941165590) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 8707854109071898083468) (lf 3227907)) (node (node (lf 12282159251) (lf 8781316786604770230280) (lf 12282159251) (lf 12282159251)) (node (lf 105015642841255) (lf 7453376409769309945894) (lf 105015642841255) (lf 105015642841255)) (lf 52232775720983) (lf 3375425)) (node (node (lf 2214846491) (lf 7305793433487435923464) (lf 2214846491) (lf 2214846491)) (node (lf 12819325103) (lf 7674737351848366751806) (lf 12819325103) (lf 12819325103)) (lf 123710025179297) (lf 1035922481355735084))) (node (node (node (lf 13221666949) (lf 16644735156) (lf 13221666949) (lf 13221666949)) (node (lf 12416589991) (lf 7305631310497920057364) (lf 12416589991) (lf 12416589991)) (lf 44535120437257) (lf 9445818464107209818288)) (node (node (lf 3288604689) (lf 87970325725196) (lf 3288604689) (lf 3288604689)) (node (lf 16040452263) (lf 936849887898239002) (lf 16040452263) (lf 16040452263)) (lf 14966972615) (lf 3211535)) (node (node (lf 828750302433935496) (lf 6493974564656153624584) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12953526453) (lf 909828291207708714) (lf 12953526453) (lf 12953526453)) (lf 1117015867454554312) (lf 3391835)) (node (node (lf 14966579355) (lf 8781623031379431981064) (lf 14966579355) (lf 14966579355)) (node (lf 106115288670369) (lf 7969903275824812474438) (lf 106115288670369) (lf 106115288670369)) (lf 15369789635) (lf 136352327852096))) (node (node (node (lf 1646729) (lf 1117024661197946934) (lf 1646729) (lf 1646729)) (node (lf 58827831861283) (lf 7305793440084505690132) (lf 58827831861283) (lf 58827831861283)) (lf 99739700883462732043010058) (lf 140754200477912)) (node (node (lf 14161191059) (lf 13960151120) (lf 14161191059) (lf 14161191059)) (node (lf 106114751766673) (lf 999900283084193824) (lf 106114751766673) (lf 106114751766673)) (lf 123709085556937) (lf 3277083)) (node (node (lf 120407194820755) (lf 7010510420318724866056) (lf 120407194820755) (lf 120407194820755)) (node (lf 105016045559963) (lf 7453340386469849055280) (lf 105016045559963) (lf 105016045559963)) (lf 14832853205) (lf 3506539)) (node (node (lf 15100813469) (lf 7969687071156861091852) (lf 15100813469) (lf 15100813469)) (lf 15235342531) (lf 61029808136231) (lf 131950455947350)))) (node (node (node (node (lf 1138821) (lf 136351522717724) (lf 1138821) (lf 1138821)) (node (lf 1351717) (lf 855785093665898508) (lf 1351717) (lf 1351717)) (lf 7822338331541218279556) (lf 16175177901)) (node (node (lf 112711552966797) (lf 136353132757068) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915728511147) (lf 7305676347593705472022) (lf 103915728511147) (lf 103915728511147)) (lf 112713566560397) (lf 135255903944894)) (node (node (lf 14295408773) (lf 5534689829625983565832) (lf 14295408773) (lf 14295408773)) (node (lf 103916265447573) (lf 972867686445547556) (lf 103916265447573) (lf 103916265447573)) (lf 981901281160872082) (lf 3522861)) (node (node (lf 103914386186389) (lf 855785093397463048) (lf 103914386186389) (lf 103914386186389)) (node (lf 7084401006900703232156) (lf 1071965575314260038) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 14967070927) (lf 116558702632988))) (node (node (node (lf 1409359877) (lf 1117024660526858284) (lf 1409359877) (lf 1409359877)) (node (lf 10846928735012479320070) (lf 972854492306014220) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 44535120453701) (lf 1974385)) (node (node (lf 1433735) (lf 1117024663613866074) (lf 1433735) (lf 1433735)) (node (lf 3154468903) (lf 7010483408616565243930) (lf 3154468903) (lf 3154468903)) (lf 6375989323) (lf 3178761)) (node (node (lf 14563860629) (lf 7010438362724686807048) (lf 14563860629) (lf 14563860629)) (node (lf 9076653869361651925158) (lf 891803992664358950) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1777753) (lf 3211591)) (node (node (lf 2080595991) (lf 7674737322161552801800) (lf 2080595991) (lf 2080595991)) (node (lf 7084410014100092207262) (lf 7453376426261984362564) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 123709890961569) (lf 14228553739))) (node (node (node (lf 188423) (lf 136354073051226) (lf 188423) (lf 188423)) (node (lf 11879620745) (lf 747678908983590932) (lf 11879620745) (lf 11879620745)) (lf 57730333810761) (lf 2023635)) (node (node (lf 11879456909) (lf 118756651761676) (lf 11879456909) (lf 11879456909)) (node (lf 62126769446957) (lf 7305793443383040573466) (lf 62126769446957) (lf 62126769446957)) (lf 53331750412361) (lf 3326223)) (node (node (lf 972878685320429704) (lf 7969714090555602108424) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 16711622837) (lf 7969876238833885413418) (lf 16711622837) (lf 16711622837)) (lf 190221820583962) (lf 3277151)) (node (node (lf 1318945) (lf 7010429357724455305228) (lf 1318945) (lf 1318945)) (node (lf 9445602264933595545760) (lf 936857581124190278) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 1035953273856082082) (lf 981896878281670732))) (node (node (node (lf 352267) (lf 136354744188986) (lf 352267) (lf 352267)) (node (lf 102816082665643) (lf 7674737328758622568468) (lf 102816082665643) (lf 102816082665643)) (lf 120410416439491) (lf 2105581)) (node (node (lf 12013756563) (lf 114362497499206) (lf 12013756563) (lf 12013756563)) (node (lf 16174817457) (lf 882793494874718240) (lf 16174817457) (lf 16174817457)) (lf 132505178579089) (lf 3178785)) (node (node (lf 8043492070650799079562) (lf 6494019600652427411464) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015911211163) (lf 7969885249331675054128) (lf 105015911211163) (lf 105015911211163)) (lf 15101305037) (lf 3342703)) (node (node (lf 12953329809) (lf 7305631306099873546252) (lf 12953329809) (lf 12953329809)) (lf 112713432342723) (lf 135805189808295) (lf 125358956404826)))) (node (node (node (node (lf 1138823) (lf 1117004868243521564) (lf 1138823) (lf 1138823)) (node (lf 125905692565667) (lf 936849886958714892) (lf 125905692565667) (lf 125905692565667)) (lf 8412670172896167501956) (lf 1080994217999302828)) (node (node (lf 7527046286980976582794) (lf 16644735062) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 97318390243469) (lf 891813891356016662) (lf 97318390243469) (lf 97318390243469)) (lf 121510062301325) (lf 2105537)) (node (node (lf 117110136348821) (lf 828743704423596040) (lf 117110136348821) (lf 117110136348821)) (node (lf 846777897163571348) (lf 8781415882289246978086) (lf 846777897163571348) (lf 846777897163571348)) (lf 119311307415701) (lf 3309873)) (node (node (lf 121506840682637) (lf 936849886690279432) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738356244511) (lf 114361558171728) (lf 35738356244511) (lf 35738356244511)) (lf 53332690018337) (lf 136349911932956))) (node (node (node (lf 4630618117) (lf 918844287226576968) (lf 4630618117) (lf 4630618117)) (node (lf 12282355879) (lf 7010456383720266088468) (lf 12282355879) (lf 12282355879)) (lf 48933703852103) (lf 1657386792259289136)) (node (node (lf 1695919) (lf 16644866154) (lf 1695919) (lf 1695919)) (node (lf 11879702699) (lf 7305649328194964455450) (lf 11879702699) (lf 11879702699)) (lf 7449862223) (lf 3293449)) (node (node (lf 12416458901) (lf 5903651732698609958920) (lf 12416458901) (lf 12416458901)) (node (lf 106115288719541) (lf 972868785957175334) (lf 106115288719541) (lf 106115288719541)) (lf 15101272277) (lf 3195211)) (node (node (lf 6375596055) (lf 8781541966586139164680) (lf 6375596055) (lf 6375596055)) (node (lf 1441187619047604256) (lf 891820485338775620) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 141302345375905) (lf 16644472971))) (node (node (node (lf 1237127) (lf 136354878357606) (lf 1237127) (lf 1237127)) (node (lf 96768164659336) (lf 7305703368091958116372) (lf 96768164659336) (lf 96768164659336)) (lf 114912455614661) (lf 1728691)) (node (node (lf 11879587985) (lf 96767761055776) (lf 11879587985) (lf 11879587985)) (node (lf 11879702701) (lf 8191246166121964421146) (lf 11879702701) (lf 11879702701)) (lf 62128917192777) (lf 3162391)) (node (node (lf 85231410240267290920763402) (lf 6493992579054663139336) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711688377) (lf 8781541985277836836906) (lf 16711688377) (lf 16711688377)) (lf 122610245066907) (lf 3440993)) (node (node (lf 87046201075363972919820304) (lf 828744804203675660) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5033730115) (lf 999907975907491910) (lf 5033730115) (lf 5033730115)) (lf 129757741858980) (lf 136353133191244))) (node (node (node (lf 1400971) (lf 1117012567240949824) (lf 1400971) (lf 1400971)) (node (lf 837765199746654346) (lf 8781541973183208931348) (lf 837765199746654346) (lf 837765199746654346)) (lf 981896882577490058) (lf 1941693)) (node (node (lf 1243008891726479364) (lf 5460866824533992112136) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 12282405043) (lf 891800694129475616) (lf 12282405043) (lf 12282405043)) (lf 132506252353681) (lf 3195173)) (node (node (lf 1286173) (lf 7453250292487068925960) (lf 1286173) (lf 1286173)) (node (lf 846779546229620890) (lf 891817192172601406) (lf 846779546229620890) (lf 846779546229620890)) (lf 14832738461) (lf 3482023)) (node (node (lf 8265006124671624773776) (lf 738667311682322444) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 125907840311491) (lf 1108012517094375590) (lf 136354475335776))))) (node (node (node (node (node (lf 286725) (lf 1080990363466727526) (lf 286725) (lf 286725)) (node (lf 11476967587) (lf 7305676342096147333132) (lf 11476967587) (lf 11476967587)) (lf 117111478853765) (lf 61030076604459)) (node (node (lf 80999653353768227677749252) (lf 136353670561864) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055131661) (lf 999880488116797460) (lf 26941055131661) (lf 26941055131661)) (lf 1495239061920104516) (lf 16577847487)) (node (node (lf 99516339626131) (lf 6272523563778688778248) (lf 99516339626131) (lf 99516339626131)) (node (lf 12282388643) (lf 765702103586127908) (lf 12282388643) (lf 12282388643)) (lf 8855446076609906933904) (lf 3309863)) (node (node (lf 1279039888305635348) (lf 8781415865796572561416) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12685107357) (lf 972885284000301124) (lf 12685107357) (lf 12685107357)) (lf 12913153249393488019486) (lf 3416479))) (node (node (node (lf 1335435) (lf 136349911695388) (lf 1335435) (lf 1335435)) (node (lf 15369412773) (lf 7453376395475658784780) (lf 15369412773) (lf 15369412773)) (lf 127007083520195) (lf 16175194343)) (node (node (lf 1302673) (lf 136354878619750) (lf 1302673) (lf 1302673)) (node (lf 8707709976289488486564) (lf 7969876227838769135638) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8707800064226900869260) (lf 17248952513)) (node (node (lf 10256777044239291965446) (lf 7969660047360073564168) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 34638307581975) (lf 1071957877524906022) (lf 34638307581975) (lf 34638307581975)) (lf 990909030104334484) (lf 3522875)) (node (node (lf 8117414155484147122316) (lf 7453340364479616499720) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953575599) (lf 7305793463174249873470) (lf 12953575599) (lf 12953575599)) (lf 1585320401054597152) (lf 864785695783780396))) (node (node (node (lf 11074117765) (lf 136353133527116) (lf 11074117765) (lf 11074117765)) (node (lf 11879637157) (lf 828750302298767380) (lf 11879637157) (lf 11879637157)) (lf 57729259986953) (lf 1153054011731837136)) (node (node (lf 5435957261) (lf 114358336749576) (lf 5435957261) (lf 5435957261)) (node (lf 12819226795) (lf 7010555466210603302938) (lf 12819226795) (lf 12819226795)) (lf 13893198023) (lf 3260685)) (node (node (lf 14563942537) (lf 7305604282303086018568) (lf 14563942537) (lf 14563942537)) (node (lf 1515703) (lf 792726999885283370) (lf 1515703) (lf 1515703)) (lf 15101272265) (lf 3539277)) (node (node (lf 14966595743) (lf 936823496263729160) (lf 14966595743) (lf 14966595743)) (node (lf 106115557171377) (lf 972885278631592004) (lf 106115557171377) (lf 106115557171377)) (lf 9445746397715736690848) (lf 136351925231674))) (node (node (node (lf 9740205138888510980100) (lf 136351656362038) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 32438613270563) (lf 101165002719252) (lf 32438613270563) (lf 32438613270563)) (lf 972891882211803272) (lf 2023655)) (node (node (lf 10134659219) (lf 114360618450986) (lf 10134659219) (lf 10134659219)) (node (lf 132504104607919) (lf 882806692772347936) (lf 132504104607919) (lf 132504104607919)) (lf 123709085573321) (lf 3326231)) (node (node (lf 120407060603027) (lf 6272640657369000624136) (lf 120407060603027) (lf 120407060603027)) (node (lf 172627486793754) (lf 936849889374634032) (lf 172627486793754) (lf 172627486793754)) (lf 999920078253801626) (lf 3359083)) (node (node (lf 123708011454623) (lf 7231817308207136849932) (lf 123708011454623) (lf 123708011454623)) (node (lf 15235326147) (lf 999913473465630800) (lf 15235326147) (lf 15235326147)) (lf 61029942616135) (lf 119855827861590)))) (node (node (node (node (lf 548883) (lf 136355549077616) (lf 548883) (lf 548883)) (node (lf 12013887651) (lf 7010555458514021908492) (lf 12013887651) (lf 12013887651)) (lf 125907840311429) (lf 199018785882154)) (node (node (lf 95118293082253) (lf 136352864485448) (lf 95118293082253) (lf 95118293082253)) (node (lf 1351106279510458380) (lf 8191048005539336503318) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 130306155323595) (lf 140753999085758)) (node (node (lf 12147990677) (lf 7305541231908302716936) (lf 12147990677) (lf 12147990677)) (node (lf 103915996995733) (lf 7969885242734605287460) (lf 103915996995733) (lf 103915996995733)) (lf 14295916691) (lf 3244331)) (node (node (lf 88521223397517) (lf 7453277314084833198088) (lf 88521223397517) (lf 88521223397517)) (node (lf 12685058221) (lf 972886383511928902) (lf 12685058221) (lf 12685058221)) (lf 123710025195679) (lf 126452897726475))) (node (node (node (lf 1597603) (lf 1117002670293975084) (lf 1597603) (lf 1597603)) (node (lf 125906229436549) (lf 891789699013197836) (lf 125906229436549) (lf 125906229436549)) (lf 1035941177416278150) (lf 16040911055)) (node (node (lf 1433739) (lf 16644866134) (lf 1433739) (lf 1433739)) (node (lf 8707709976289488437388) (lf 891795196571336726) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 5436465227) (lf 3318163)) (node (node (lf 12282224791) (lf 6272568599774962565128) (lf 12282224791) (lf 12282224791)) (node (lf 105015642841239) (lf 7674737338654227218470) (lf 105015642841239) (lf 105015642841239)) (lf 48934106488855) (lf 3522881)) (node (node (lf 2214846487) (lf 7674728314962298044424) (lf 2214846487) (lf 2214846487)) (node (lf 12819325087) (lf 7969885257028256448574) (lf 12819325087) (lf 12819325087)) (lf 141302345490641) (lf 1035922481624170540))) (node (node (node (lf 13221798021) (lf 131953475846230) (lf 13221798021) (lf 13221798021)) (node (lf 11879637129) (lf 7969714097152671875092) (lf 11879637129) (lf 11879637129)) (lf 57730333745221) (lf 1153054011731607728)) (node (node (lf 5436219409) (lf 96766418878476) (lf 5436219409) (lf 5436219409)) (node (lf 16040583343) (lf 999900282681540634) (lf 16040583343) (lf 16040583343)) (lf 16040714439) (lf 3244303)) (node (node (lf 972865490509791368) (lf 828750301493461000) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12953526453) (lf 101166479114282) (lf 12953526453) (lf 12953526453)) (lf 1794139) (lf 3473755)) (node (node (lf 12819095703) (lf 999873891047030792) (lf 12819095703) (lf 12819095703)) (node (lf 141300197695665) (lf 909835983359918150) (lf 141300197695665) (lf 141300197695665)) (lf 15369789603) (lf 136352327884864))) (node (node (node (lf 1138699) (lf 1116998273186922554) (lf 1138699) (lf 1138699)) (node (lf 90067113590792198824411146) (lf 7969876226739257507860) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 113813212455107) (lf 140754200477880)) (node (node (lf 10403111059) (lf 14497022040) (lf 10403111059) (lf 10403111059)) (node (lf 132504104607917) (lf 101165808025632) (lf 132504104607917) (lf 132504104607917)) (lf 132505178579145) (lf 3375389)) (node (node (lf 120409073901723) (lf 7305658325498614562824) (lf 120409073901723) (lf 120409073901723)) (node (lf 103916399648923) (lf 7969876242132420296752) (lf 103916399648923) (lf 103916399648923)) (lf 14832853197) (lf 3539307)) (node (node (lf 106113677893777) (lf 828750301761896460) (lf 106113677893777) (lf 106113677893777)) (lf 14161633475) (lf 1612349146718330950) (lf 16644104278)))) (node (node (node (node (lf 1204357) (lf 1116994972638724124) (lf 1204357) (lf 1204357)) (node (lf 1315075282931302404) (lf 882806691430170636) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 8412634141899923931268) (lf 15906676941)) (node (node (lf 6346382602072256233604) (lf 1117015866581188684) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318390292621) (lf 7010555464011580047382) (lf 97318390292621) (lf 97318390292621)) (lf 121510062301381) (lf 2105593)) (node (node (lf 14295670933) (lf 5682263782215928414216) (lf 14295670933) (lf 14295670933)) (node (lf 101716973625493) (lf 828755801064947750) (lf 101716973625493) (lf 101716973625493)) (lf 119311307530437) (lf 3178801)) (node (node (lf 103914386186381) (lf 882806691161735176) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564735) (lf 936859785516154954) (lf 1564735) (lf 1564735)) (lf 14967070879) (lf 85770967367708))) (node (node (node (lf 2483101701) (lf 136351657132086) (lf 2483101701) (lf 2483101701)) (node (lf 10847144907794593103878) (lf 7305586274501646270484) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 48933166964805) (lf 62129856913457)) (node (node (lf 1695879) (lf 136354744500320) (lf 1695879) (lf 1695879)) (node (lf 7449468971) (lf 7231844337501482516506) (lf 7449468971) (lf 7449468971)) (lf 7449731147) (lf 3211529)) (node (node (lf 10805764233) (lf 7305586267904576503816) (lf 10805764233) (lf 10805764233)) (node (lf 9076653869361651925142) (lf 8781541983078813581350) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 53332287348809) (lf 3227975)) (node (node (lf 4228112411) (lf 7969885227341442498568) (lf 4228112411) (lf 4228112411)) (node (lf 1581121) (lf 7674737355146901635140) (lf 1581121) (lf 1581121)) (lf 123709890896033) (lf 126455917895782))) (node (node (node (lf 319495) (lf 136354475704416) (lf 319495) (lf 319495)) (node (lf 12416491657) (lf 828755799856988180) (lf 12416491657) (lf 12416491657)) (lf 48933703852041) (lf 2023603)) (node (node (lf 14026940557) (lf 114359276273686) (lf 14026940557) (lf 14026940557)) (node (lf 62125695672337) (lf 7969876230037792391194) (lf 62125695672337) (lf 62125695672337)) (lf 53331750395977) (lf 3195157)) (node (node (lf 972878685320413320) (lf 720650714149552136) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 16711622837) (lf 7453376411968333201450) (lf 16711622837) (lf 16711622837)) (lf 1558297154224209946) (lf 3318163)) (node (node (lf 53330676293661) (lf 7305577262904345001996) (lf 53330676293661) (lf 53330676293661)) (node (lf 9445602264933595480224) (lf 8191327255104513048646) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 125909316706469) (lf 1035940073541779532))) (node (node (node (lf 614411) (lf 1117024661466382394) (lf 614411) (lf 614411)) (node (lf 102815948431523) (lf 7969885233938512265236) (lf 102815948431523) (lf 102815948431523)) (lf 8043708269824413548682) (lf 2105565)) (node (node (lf 14161240211) (lf 13288407110) (lf 14161240211) (lf 14161240211)) (node (lf 16174686353) (lf 7453376406470775062560) (lf 16174686353) (lf 16174686353)) (lf 132506252353737) (lf 3211553)) (node (node (lf 8043618172539944263818) (lf 828755799051681800) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 855787295844221098) (lf 8191246178216592326704) (lf 855787295844221098) (lf 855787295844221098)) (lf 15101304989) (lf 3375473)) (node (node (lf 15100813457) (lf 7674566187574735667212) (lf 15100813457) (lf 15100813457)) (lf 117111478853827) (lf 1108016365720846534) (lf 136354072715354)))) (node (node (node (node (lf 1204359) (lf 136353670201372) (lf 1204359) (lf 1204359)) (node (lf 125906229436579) (lf 999900281742016524) (lf 125906229436579) (lf 125906229436579)) (lf 47834058006599) (lf 1957999)) (node (node (lf 7527046286980775231620) (lf 136354073313370) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 103915728511117) (lf 936849887629803542) (lf 103915728511117) (lf 103915728511117)) (lf 130306155323533) (lf 17249018097)) (node (node (lf 117110136283269) (lf 7231790284410349322248) (lf 117110136283269) (lf 117110136283269)) (node (lf 828761849185206420) (lf 7453277330577507614758) (lf 828761849185206420) (lf 828761849185206420)) (lf 121510330671253) (lf 3359035)) (node (node (lf 6936696433977169445004) (lf 972878683709308936) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 96111964126363120197550110) (lf 999917876880851032) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 53332689952801) (lf 136349911965724))) (node (node (node (lf 9463472261) (lf 109963243077704) (lf 9463472261) (lf 9463472261)) (node (lf 15503581351) (lf 7231817312605183361044) (lf 15503581351) (lf 15503581351)) (lf 57729796874311) (lf 141303419363537)) (node (node (lf 7600842271574581133446) (lf 136355549839472) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879702695) (lf 7305658335394219212826) (lf 11879702695) (lf 11879702695)) (lf 14027448523) (lf 3326217)) (node (node (lf 14563942549) (lf 6272586614173472079880) (lf 14563942549) (lf 14563942549)) (node (lf 12416639157) (lf 828759099868315690) (lf 12416639157) (lf 12416639157)) (lf 136903762026697) (lf 3342667)) (node (node (lf 6375858207) (lf 7969903241739952013320) (lf 6375858207) (lf 6375858207)) (node (lf 106115691421881) (lf 8781541999571487998020) (lf 106115691421881) (lf 106115691421881)) (lf 9445746397716005191888) (lf 1035927979182309430))) (node (node (node (lf 1368199) (lf 131953475846250) (lf 1368199) (lf 1368199)) (node (lf 101166211170440) (lf 792714905257377812) (lf 101166211170440) (lf 101166211170440)) (lf 119311039013061) (lf 135255098540210)) (node (node (lf 14027071633) (lf 108862389141536) (lf 14027071633) (lf 14027071633)) (node (lf 106114751783085) (lf 891797395594592282) (lf 106114751783085) (lf 106114751783085)) (lf 53331750363153) (lf 3211543)) (node (node (lf 85232590831888008332066826) (lf 828752500516749320) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 2039993) (lf 972870984980430890) (lf 2039993) (lf 2039993)) (lf 122610245001371) (lf 3514795)) (node (node (lf 10805829789) (lf 7305586270103599759372) (lf 10805829789) (lf 10805829789)) (node (lf 5033746499) (lf 1071965570348154950) (lf 5033746499) (lf 5033746499)) (lf 125909249589412) (lf 14228185174))) (node (node (node (lf 1663115) (lf 136354744238144) (lf 1663115) (lf 1663115)) (node (lf 837764100167843978) (lf 909808495569223700) (lf 837764100167843978) (lf 837764100167843978)) (lf 981897982089117834) (lf 1810621)) (node (node (lf 1243008891726479364) (lf 5682227753418909384712) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 12550840499) (lf 972865487422292000) (lf 12550840499) (lf 12550840499)) (lf 8855446076609906966728) (lf 3162407)) (node (node (lf 18143888236565) (lf 7674611221371986198536) (lf 18143888236565) (lf 18143888236565)) (node (lf 855786745484361882) (lf 909831590682116158) (lf 855786745484361882) (lf 855786745484361882)) (lf 8265136760400524181660) (lf 3252619)) (node (node (lf 1335331) (lf 828753600296828940) (lf 1335331) (lf 1335331)) (lf 125908377182403) (lf 1108016365720617126) (lf 136354475368544))))) (node (node (node (node (node (lf 155659) (lf 136354877988966) (lf 155659) (lf 155659)) (node (lf 12013838499) (lf 7453250294686092181516) (lf 12013838499) (lf 12013838499)) (lf 125907571875973) (lf 199018987479114)) (node (node (lf 81000833945388945089052676) (lf 1117012567777820744) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 24741897609229) (lf 1071938082557460500) (lf 24741897609229) (lf 24741897609229)) (lf 1495239061920055308) (lf 16577716415)) (node (node (lf 117108525670547) (lf 6493884492663606050824) (lf 117108525670547) (lf 117108525670547)) (node (lf 12282388627) (lf 7010555471708161441828) (lf 12282388627) (lf 12282388627)) (lf 8855446076609772716176) (lf 3326247)) (node (node (lf 1279039888305635340) (lf 828759097586614280) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12953559221) (lf 107764488405060) (lf 12953559221) (lf 12953559221)) (lf 12913148743045081579550) (lf 3383707))) (node (node (node (lf 1597579) (lf 1117024659453116444) (lf 1597579) (lf 1597579)) (node (lf 15369281669) (lf 7674737324360576057356) (lf 15369281669) (lf 15369281669)) (lf 927851487757353094) (lf 132507192058031)) (node (node (lf 1433745) (lf 16644735082) (lf 1433745) (lf 1433745)) (node (lf 8707655931444491223180) (lf 7674737329858134196246) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 8707854109071898132620) (lf 17248821441)) (node (node (lf 84023517546408279781031942) (lf 8191020976244990836744) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015777091763) (lf 7305793449980110340134) (lf 105015777091763) (lf 105015777091763)) (lf 990910679573102740) (lf 3309887)) (node (node (lf 8117414157133615890572) (lf 7969849198544423469064) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12953575583) (lf 7969876249829001691198) (lf 12953575583) (lf 12953575583)) (lf 123710025212113) (lf 94567060389932))) (node (node (node (lf 13221601413) (lf 15302557876) (lf 13221601413) (lf 13221601413)) (node (lf 12416508069) (lf 7010483405318030360596) (lf 12416508069) (lf 12416508069)) (lf 48933703852101) (lf 1153054011731837104)) (node (node (lf 2214731785) (lf 81373255860236) (lf 2214731785) (lf 2214731785)) (node (lf 16040452267) (lf 891813891624452122) (lf 16040452267) (lf 16040452267)) (lf 14966972619) (lf 3293453)) (node (node (lf 14564139169) (lf 7969687068957837836296) (lf 14564139169) (lf 14564139169)) (node (lf 16711622839) (lf 882806693443436586) (lf 16711622839) (lf 16711622839)) (lf 16711950553) (lf 3178833)) (node (node (lf 10671579287) (lf 8191327221019652587528) (lf 10671579287) (lf 10671579287)) (node (lf 106115557171361) (lf 8781623064364780814404) (lf 106115557171361) (lf 106115557171361)) (lf 9445746396616225063072) (lf 1035933476472012864))) (node (node (node (lf 13490004101) (lf 136354744156214) (lf 13490004101) (lf 13490004101)) (node (lf 58827831877675) (lf 7305766418486741418004) (lf 58827831877675) (lf 58827831877675)) (lf 1663051) (lf 2023607)) (node (node (lf 10403094675) (lf 104465416306736) (lf 10403094675) (lf 10403094675)) (node (lf 12953460909) (lf 891813892027105312) (lf 12953460909) (lf 12953460909)) (lf 132505178595529) (lf 3162395)) (node (node (lf 120409073885339) (lf 6494001586253917896712) (lf 120409073885339) (lf 120409073885339)) (node (lf 172627285327898) (lf 101166881767472) (lf 172627285327898) (lf 172627285327898)) (lf 990912328639266970) (lf 3391851)) (node (node (lf 10805813393) (lf 7305604284502109274124) (lf 10805813393) (lf 10805813393)) (node (lf 13624729795) (lf 999917871512141912) (lf 13624729795) (lf 13624729795)) (lf 61029942616103) (lf 123154362794070)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136355549110384) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 7305703363693911605260) (lf 15235113123) (lf 15235113123)) (lf 125908377182341) (lf 16175177957)) (node (node (lf 112711552868493) (lf 1117024662405906504) (lf 112711552868493) (lf 112711552868493)) (node (lf 1351104630041640972) (lf 7305649325995941199894) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 114912724082829) (lf 140753998954686)) (node (node (lf 14295474325) (lf 7969624018563054534664) (lf 14295474325) (lf 14295474325)) (node (lf 99517816152213) (lf 8191246171619522560036) (lf 99517816152213) (lf 99517816152213)) (lf 14698569923) (lf 3309867)) (node (node (lf 103914654638235) (lf 7969786148149640167432) (lf 103914654638235) (lf 103914654638235)) (node (lf 12685058205) (lf 999907981276201030) (lf 12685058205) (lf 12685058205)) (lf 15101321423) (lf 131950455947275))) (node (node (node (lf 7158066364012550996100) (lf 136353670332460) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412526040113556504708) (lf 8781541968785162420236) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1035941177349128326) (lf 16040911023)) (node (node (lf 1695883) (lf 16643866710) (lf 1695883) (lf 1695883)) (node (lf 3288719399) (lf 972859989864153110) (lf 3288719399) (lf 3288719399)) (lf 6376005711) (lf 3482023)) (node (node (lf 819742003734659206) (lf 6493929528659879837704) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015642742935) (lf 7969885243834116915238) (lf 105015642742935) (lf 105015642742935)) (lf 52232641372183) (lf 3547567)) (node (node (lf 4228128799) (lf 7969876220142187741192) (lf 4228128799) (lf 4228128799)) (node (lf 12819292335) (lf 891817186803892286) (lf 12819292335) (lf 12819292335)) (lf 123710025113761) (lf 136350985707564))) (node (node (node (lf 1105927) (lf 16644472918) (lf 1105927) (lf 1105927)) (node (lf 12416508041) (lf 720657311219318804) (lf 12416508041) (lf 12416508041)) (lf 48933166948361) (lf 1153054011597390000)) (node (node (lf 9731940489) (lf 108861046964236) (lf 9731940489) (lf 9731940489)) (node (lf 8781505959783715651750) (lf 101165405372442) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 16040845519) (lf 3260687)) (node (node (lf 972878685320429716) (lf 7231844327605877866504) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 136902151184565) (lf 7305766430581369323562) (lf 136902151184565) (lf 136902151184565)) (lf 52232909840411) (lf 3490139)) (node (node (lf 14966579351) (lf 1071931485487693832) (lf 14966579351) (lf 14966579351)) (node (lf 7121298999747529801888) (lf 8781560015069509140550) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 15504007363) (lf 136352864723016))) (node (node (node (lf 106507) (lf 1117002671233499194) (lf 106507) (lf 106507)) (node (lf 90068884478223274941366282) (lf 882786897804951572) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 120410416455883) (lf 1153058410315055288)) (node (node (lf 12013723795) (lf 12751536190) (lf 12013723795) (lf 12013723795)) (node (lf 132503030833297) (lf 7305793446681575456800) (lf 132503030833297) (lf 132503030833297)) (lf 132506252353741) (lf 3473693)) (node (node (lf 120409073868947) (lf 7969741112153366380552) (lf 120409073868947) (lf 120409073868947)) (node (lf 103916399583387) (lf 7453376415266868084784) (lf 103916399583387) (lf 103916399583387)) (lf 14832853149) (lf 3285391)) (node (node (lf 123705863938193) (lf 7010483400919983849484) (lf 123705863938193) (lf 123705863938193)) (lf 15235375299) (lf 127008828350631) (lf 16644137046)))) (node (node (node (node (lf 1335429) (lf 1116998271173656604) (lf 1335429) (lf 1335429)) (node (lf 12148056227) (lf 891813890684928012) (lf 12148056227) (lf 12148056227)) (lf 8412670170696942895236) (lf 15906676909)) (node (node (lf 7526974222789667537028) (lf 136354744336460) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 103915460059301) (lf 7305703369191469744150) (lf 103915460059301) (lf 103915460059301)) (lf 130306155323589) (lf 2105585)) (node (node (lf 99516339626117) (lf 5903624711100845686792) (lf 99516339626117) (lf 99516339626117)) (node (lf 103915996881045) (lf 7305676356389798494246) (lf 103915996881045) (lf 103915996881045)) (lf 117112149942421) (lf 3211569)) (node (node (lf 88521223348365) (lf 891813890416492552) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738356244535) (lf 111063023288394) (lf 35738356244535) (lf 35738356244535)) (lf 1008928926708908190) (lf 1008892087498440732))) (node (node (node (lf 1409392645) (lf 136351925567546) (lf 1409392645) (lf 1409392645)) (node (lf 12282290339) (lf 675621314945531924) (lf 12282290339) (lf 12282290339)) (lf 57729259987013) (lf 1657386792662138960)) (node (node (lf 1433759) (lf 1117024664016519264) (lf 1433759) (lf 1433759)) (node (lf 4228243495) (lf 7305631313796454940698) (lf 4228243495) (lf 4228243495)) (lf 6375989319) (lf 3227913)) (node (node (lf 14563860617) (lf 7969669054559328321544) (lf 14563860617) (lf 14563860617)) (node (lf 9076626847213796245654) (lf 909818391173873702) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 123709622493385) (lf 3260743)) (node (node (lf 6375596059) (lf 8191246156226359771144) (lf 6375596059) (lf 6375596059)) (node (lf 35738356162593) (lf 7969885260326791331908) (lf 35738356162593) (lf 35738356162593)) (lf 141302345441489) (lf 16644472967))) (node (node (node (lf 581639) (lf 15302295658) (lf 581639) (lf 581639)) (node (lf 12416589961) (lf 765693307493105684) (lf 12416589961) (lf 12416589961)) (lf 57729796874249) (lf 1859795)) (node (node (lf 11879456905) (lf 93468823470106) (lf 11879456905) (lf 11879456905)) (node (lf 11216124826914795126800) (lf 7453376403172240179226) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 62127843418185) (lf 3227925)) (node (node (lf 1269787) (lf 6125057697579801018376) (lf 1269787) (lf 1269787)) (node (lf 1581241) (lf 7674737340853250474026) (lf 1581241) (lf 1581241)) (lf 190221619118106) (lf 3342687)) (node (node (lf 10625612834976808796176) (lf 7969660049559096819724) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 9445602264933327044768) (lf 972886378143219782) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 130307497435301) (lf 1080976069815566412))) (node (node (node (lf 1155211) (lf 1117004870659440704) (lf 1155211) (lf 1155211)) (node (lf 6862972516324592599178) (lf 8191246162823429537812) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 927853687049044106) (lf 2105533)) (node (node (lf 7748434236364146507923) (lf 122059347443786) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132504104607889) (lf 7969885240535582031904) (lf 132504104607889) (lf 132504104607889)) (lf 123709085524113) (lf 3244321)) (node (node (lf 8043618171440365453450) (lf 7010528434717234380808) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 855787295844221082) (lf 891809490222497840) (lf 855787295844221082) (lf 855787295844221082)) (lf 14832804045) (lf 3408241)) (node (node (lf 15101075617) (lf 7969714092754625363980) (lf 15101075617) (lf 15101075617)) (lf 125907571876035) (lf 1108016365720846502) (lf 1035951068658057312)))) (node (node (node (node (lf 1335431) (lf 1117012564825030684) (lf 1335431) (lf 1335431)) (node (lf 12148121765) (lf 101164465848332) (lf 12148121765) (lf 12148121765)) (lf 56630687899719) (lf 62129856929895)) (node (node (lf 81605370723245044590002182) (lf 136354475966560) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 130304007577741) (lf 101165136936982) (lf 130304007577741) (lf 130304007577741)) (lf 121509793800333) (lf 17249018081)) (node (node (lf 7822230220957683957892) (lf 7305577260705321746440) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 846776247694688404) (lf 855785095410728998) (lf 846776247694688404) (lf 846776247694688404)) (lf 990910679573217476) (lf 3391803)) (node (node (lf 8117288054694580748428) (lf 999900281473581064) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115691405495) (lf 118759604682840) (lf 106115691405495) (lf 106115691405495)) (lf 53332287299617) (lf 819749699241558060))) (node (node (node (lf 11074084997) (lf 1080973873812209736) (lf 11074084997) (lf 11074084997)) (node (lf 15503646887) (lf 7305604288900155785236) (lf 15503646887) (lf 15503646887)) (lf 44535120453641) (lf 132507191877809)) (node (node (lf 1140957193) (lf 136355548889194) (lf 1140957193) (lf 1140957193)) (node (lf 12819243183) (lf 6494019610548032061466) (lf 12819243183) (lf 12819243183)) (lf 14027448519) (lf 3178765)) (node (node (lf 14563844233) (lf 6493947543058389352456) (lf 14563844233) (lf 14563844233)) (node (lf 12416639157) (lf 7010555475006696325162) (lf 12416639157) (lf 12416639157)) (lf 14564368585) (lf 3375437)) (node (node (lf 10805829787) (lf 909801898499457032) (lf 10805829787) (lf 10805829787)) (node (lf 106115691421873) (lf 7969930296323065118788) (lf 106115691421873) (lf 106115691421873)) (lf 8302034753247350751392) (lf 136351656796214))) (node (node (node (lf 1630343) (lf 16644472938) (lf 1630343) (lf 1630343)) (node (lf 101166882275464) (lf 882806691967041556) (lf 101166882275464) (lf 101166882275464)) (lf 936859236700815496) (lf 2040055)) (node (node (lf 14027202705) (lf 12349390886) (lf 14027202705) (lf 14027202705)) (node (lf 132503030849709) (lf 972862188887408666) (lf 132503030849709) (lf 132503030849709)) (lf 101553901283135817486237712) (lf 3227927)) (node (node (lf 87421711769747) (lf 7305649318299359805448) (lf 87421711769747) (lf 87421711769747)) (node (lf 1531963) (lf 882806693846089776) (lf 1531963) (lf 1531963)) (lf 120410684874907) (lf 3359079)) (node (node (lf 123705863954589) (lf 6272586616372495335436) (lf 123705863954589) (lf 123705863954589)) (node (lf 13356277955) (lf 972888577166475338) (lf 13356277955) (lf 13356277955)) (lf 1062975421309026468) (lf 119860995612762))) (node (node (node (lf 1155085) (lf 136352327614528) (lf 1155085) (lf 1155085)) (node (lf 837765199679471754) (lf 7969930269934786052116) (lf 837765199679471754) (lf 837765199679471754)) (lf 1679437) (lf 140753327849660)) (node (node (lf 10537312403) (lf 5903588682303826657288) (lf 10537312403) (lf 10537312403)) (node (lf 12148170915) (lf 7305658340891777351716) (lf 12148170915) (lf 12148170915)) (lf 8265082710607389065360) (lf 3211559)) (node (node (lf 18143888236557) (lf 7969759126551875895304) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953559227) (lf 104465953521726) (lf 12953559227) (lf 12953559227)) (lf 1826911) (lf 3449251)) (node (node (lf 2617548835) (lf 7305658327697637818380) (lf 2617548835) (lf 2617548835)) (lf 117111747322053) (lf 9076870067985174806694) (lf 16644866183))))) (node (node (node (node (node (lf 286731) (lf 136354878021734) (lf 286731) (lf 286731)) (node (lf 15235063971) (lf 765688909446594572) (lf 15235063971) (lf 15235063971)) (lf 125908377247941) (lf 199018987479082)) (node (node (lf 81000834017446539126980612) (lf 1117015866312753224) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055082509) (lf 7010456384819777716246) (lf 26941055082509) (lf 26941055082509)) (lf 114912724082885) (lf 16040845503)) (node (node (lf 117110136283283) (lf 828739306377019400) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550824099) (lf 792723701350400036) (lf 12550824099) (lf 12550824099)) (lf 14698586323) (lf 3162411)) (node (node (lf 1279038238836817932) (lf 7010555456314998652936) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12953559213) (lf 909835988728627270) (lf 12953559213) (lf 12953559213)) (lf 123710025195727) (lf 9060401163))) (node (node (node (lf 1335443) (lf 136351522848812) (lf 1335443) (lf 1335443)) (node (lf 125906229502117) (lf 7969885229540465754124) (lf 125906229502117) (lf 125906229502117)) (lf 8486430125394151096454) (lf 16175194319)) (node (node (lf 1695889) (lf 136355549708400) (lf 1695889) (lf 1695889)) (node (lf 8707709976289488486540) (lf 7969885235038023893014) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 8707854107422429315212) (lf 3195139)) (node (node (lf 10671546515) (lf 666607518621007880) (lf 10671546515) (lf 10671546515)) (node (lf 105015777091751) (lf 7969876236634862157862) (lf 105015777091751) (lf 105015777091751)) (lf 52232775721031) (lf 3350935)) (node (node (lf 1302559) (lf 855758702970912776) (lf 1302559) (lf 1302559)) (node (lf 12819325111) (lf 7453376422963449479230) (lf 12819325111) (lf 12819325111)) (lf 123710025179345) (lf 1008900883591462956))) (node (node (node (lf 11074183301) (lf 14228553834) (lf 11074183301) (lf 11074183301)) (node (lf 11208532105) (lf 7231844334202947633172) (lf 11208532105) (lf 11208532105)) (lf 57729796874309) (lf 1085498367919390896)) (node (node (lf 3288473609) (lf 84671790792716) (lf 3288473609) (lf 3288473609)) (node (lf 12819226791) (lf 909828290133966874) (lf 12819226791) (lf 12819226791)) (lf 16040714443) (lf 3162383)) (node (node (lf 14564139145) (lf 693629116385280008) (lf 14564139145) (lf 14564139145)) (node (lf 16711622839) (lf 891813892698193962) (lf 16711622839) (lf 16711622839)) (lf 16711885001) (lf 3424599)) (node (node (lf 12819095707) (lf 972852293282758664) (lf 12819095707) (lf 12819095707)) (node (lf 106115557105825) (lf 999906876395864132) (lf 106115557105825) (lf 106115557105825)) (lf 15504023779) (lf 1035933476740448320))) (node (node (node (lf 1187977) (lf 136351656525878) (lf 1187977) (lf 1187977)) (node (lf 58827831894059) (lf 855765300040679444) (lf 58827831894059) (lf 58827831894059)) (lf 58829979623499) (lf 16577781943)) (node (node (lf 12013707411) (lf 114361021104176) (lf 12013707411) (lf 12013707411)) (node (lf 16174686381) (lf 936849888300892192) (lf 16174686381) (lf 16174686381)) (lf 132506252353743) (lf 3244315)) (node (node (lf 102815008776339) (lf 828753600028393480) (lf 102815008776339) (lf 102815008776339)) (node (lf 105016045559979) (lf 7305766433879904206896) (lf 105016045559979) (lf 105016045559979)) (lf 15101305051) (lf 3457387)) (node (node (lf 12953329821) (lf 7674539165976971395084) (lf 12953329821) (lf 12953329821)) (node (lf 14161600707) (lf 1071975465952804952) (lf 14161600707) (lf 14161600707)) (lf 57731273252903) (lf 126452897726550)))) (node (node (node (node (lf 1106053) (lf 1116987276057215004) (lf 1106053) (lf 1106053)) (node (lf 8338730055520019054755) (lf 792710507210866700) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 8412670172896167502018) (lf 16175177933)) (node (node (lf 112711552835717) (lf 136353670594636) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390292645) (lf 7305658333195195957270) (lf 97318390292645) (lf 97318390292645)) (lf 121509793849541) (lf 140753462083774)) (node (node (lf 12147925125) (lf 630578721601978376) (lf 12147925125) (lf 12147925125)) (node (lf 103916265447589) (lf 891802893152731172) (lf 103916265447589) (lf 103916265447589)) (lf 14698569875) (lf 3375405)) (node (node (lf 86322065875085) (lf 792708308187611144) (lf 86322065875085) (lf 86322065875085)) (node (lf 12684992669) (lf 108864000032838) (lf 12684992669) (lf 12684992669)) (lf 15101321375) (lf 16644136967))) (node (node (node (lf 872488965) (lf 136354744074284) (lf 872488965) (lf 872488965)) (node (lf 30239724199971) (lf 909804097522712588) (lf 30239724199971) (lf 30239724199971)) (lf 1646665) (lf 1080995317645164718)) (node (node (lf 1302663) (lf 136354744451162) (lf 1302663) (lf 1302663)) (node (lf 4228259887) (lf 828750302701420570) (lf 4228259887) (lf 4228259887)) (lf 5302214727) (lf 3383707)) (node (node (lf 10134659209) (lf 828744803935240200) (lf 10134659209) (lf 10134659209)) (node (lf 7010591510958326464662) (lf 8191246172719034187814) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1540282755513507910) (lf 3162439)) (node (node (lf 6375612447) (lf 882780300735184904) (lf 6375612447) (lf 6375612447)) (node (lf 12819292319) (lf 972881980096708670) (lf 12819292319) (lf 12819292319)) (lf 123709890961617) (lf 14228553863))) (node (node (node (lf 73735) (lf 1080983769416859738) (lf 73735) (lf 73735)) (node (lf 12416589989) (lf 7305658332095684329492) (lf 12416589989) (lf 12416589989)) (lf 57729259970569) (lf 2023651)) (node (node (lf 10805715085) (lf 114358605185036) (lf 10805715085) (lf 10805715085)) (node (lf 1450033) (lf 8191210137324945391642) (lf 1450033) (lf 1450033)) (lf 1712209) (lf 3293455)) (node (node (lf 972878684649324680) (lf 7305631303900850290696) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1515701) (lf 7453340383171314171946) (lf 1515701) (lf 1515701)) (lf 190221820584010) (lf 3539291)) (node (node (lf 14966841503) (lf 828743704692031500) (lf 14966841503) (lf 14966841503)) (node (lf 9445602264933595545776) (lf 7969930297422576746566) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 15504007331) (lf 136352864755784))) (node (node (node (lf 221195) (lf 136353670447162) (lf 221195) (lf 221195)) (node (lf 90068884532267569981440010) (lf 7453376399873705295892) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 120410282221763) (lf 140754200232120)) (node (node (lf 14161207443) (lf 108864805060676) (lf 14161207443) (lf 14161207443)) (node (lf 12953460881) (lf 7969876233336327274528) (lf 12953460881) (lf 12953460881)) (lf 123709085556881) (lf 3522845)) (node (node (lf 6862900449933387776138) (lf 747672311913824264) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015911276699) (lf 7674737344151785357360) (lf 105015911276699) (lf 105015911276699)) (lf 15101305045) (lf 3309935)) (node (node (lf 123708011454621) (lf 7231844329804901122060) (lf 123708011454621) (lf 123708011454621)) (lf 1613893) (lf 131407143297191) (lf 1008926172358901850)))) (node (node (node (node (lf 1597573) (lf 1117002669220233244) (lf 1597573) (lf 1597573)) (node (lf 15369281699) (lf 909828289194442764) (lf 15369281699) (lf 15369281699)) (lf 8412670172895966150788) (lf 15906480301)) (node (node (lf 7527046280383705464964) (lf 1117024662674341964) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915460059277) (lf 7453277321781414592534) (lf 103915460059277) (lf 103915460059277)) (lf 114912724033677) (lf 2105569)) (node (node (lf 117108525670533) (lf 6124985639985762959368) (lf 117108525670533) (lf 117108525670533)) (node (lf 846777897163571364) (lf 7453250308979743342630) (lf 846777897163571364) (lf 846777897163571364)) (lf 121510599237829) (lf 3260721)) (node (node (lf 103914654638221) (lf 909828288926007304) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738356244527) (lf 972891881070067792) (lf 35738356244527) (lf 35738356244527)) (lf 1843297) (lf 1035913685262712860))) (node (node (node (lf 2483134469) (lf 136352328220736) (lf 2483134469) (lf 2483134469)) (node (lf 15503515811) (lf 828747003763834900) (lf 15503515811) (lf 15503515811)) (lf 40136939708425) (lf 1657386792661942320)) (node (node (lf 1695903) (lf 136354878750822) (lf 1695903) (lf 1695903)) (node (lf 7449468967) (lf 7969714100451206758426) (lf 7449468967) (lf 7449468967)) (lf 7449731143) (lf 3260681)) (node (node (lf 10805747849) (lf 675614717875765256) (lf 10805747849) (lf 10805747849)) (node (lf 9076653869361651826838) (lf 8781559997477323096102) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 136904298930389) (lf 3293511)) (node (node (lf 4228112407) (lf 891787499989942280) (lf 4228112407) (lf 4228112407)) (node (lf 175926223028272) (lf 8191246189211708604484) (lf 175926223028272) (lf 175926223028272)) (lf 123709622460577) (lf 16644472843))) (node (node (node (lf 1122439) (lf 16644866228) (lf 1122439) (lf 1122439)) (node (lf 828759099600830600) (lf 828759098391920660) (lf 828759099600830600) (lf 828759099600830600)) (lf 57730333745161) (lf 1859763)) (node (node (lf 14026940553) (lf 108861986488346) (lf 14026940553) (lf 14026940553)) (node (lf 11216124835161333678096) (lf 7674737332057157451802) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 62128917192781) (lf 3277077)) (node (node (lf 50031738724379) (lf 6272631650169745866760) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711688377) (lf 891806191687614506) (lf 16711688377) (lf 16711688377)) (lf 121510733373595) (lf 3408225)) (node (node (lf 10625756950164884652048) (lf 666609717644263436) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 9445602263833815416992) (lf 8781623065464292442182) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 129757741859012) (lf 136353133158476))) (node (node (node (lf 1269899) (lf 136353670496320) (lf 1269899) (lf 1269899)) (node (lf 783720904639398026) (lf 891794097059708948) (lf 783720904639398026) (lf 783720904639398026)) (lf 981897982156300426) (lf 1941725)) (node (node (lf 1220629) (lf 118761215164496) (lf 1220629) (lf 1220629)) (node (lf 8855301943827497320592) (lf 8191246169420499304480) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 132505178546321) (lf 3277089)) (node (node (lf 8043618172539877081226) (lf 7305676339897124077576) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 855787295844155546) (lf 972874283515314224) (lf 855787295844155546) (lf 855787295844155546)) (lf 14832803997) (lf 3457393)) (node (node (lf 123708011454609) (lf 7010501415318493364236) (lf 123708011454609) (lf 123708011454609)) (lf 117111747289283) (lf 1071983720075411622) (lf 136354475016199)))) (node (node (node (node (lf 1597575) (lf 1117015863359963164) (lf 1597575) (lf 1597575)) (node (lf 15369347237) (lf 7305766414088694906892) (lf 15369347237) (lf 15369347237)) (lf 98531217785703672605851654) (lf 110620845065368920025317422)) (node (node (lf 1187979) (lf 15302557802) (lf 1187979) (lf 1187979)) (node (lf 103915460010125) (lf 8191210135125922136086) (lf 103915460010125) (lf 103915460010125)) (lf 8707854109071898132676) (lf 17249018049)) (node (node (lf 10256632915856606773254) (lf 7453151213295266594824) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 846777897163456660) (lf 891813892429758502) (lf 846777897163456660) (lf 846777897163456660)) (lf 990910679573217428) (lf 3473723)) (node (node (lf 8117414157133615939732) (lf 101164197412872) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12953575611) (lf 122058139566174) (lf 12953575611) (lf 12953575611)) (lf 1585320401457315920) (lf 819749699509993516))) (node (node (node (lf 13221568645) (lf 136352865091656) (lf 13221568645) (lf 13221568645)) (node (lf 127005875298467) (lf 7969687075554907602964) (lf 127005875298467) (lf 127005875298467)) (lf 57730333745223) (lf 132507057660081)) (node (node (lf 2214731789) (lf 91268592222216) (lf 2214731789) (lf 2214731789)) (node (lf 16040468655) (lf 7305676349792728727578) (lf 16040468655) (lf 16040468655)) (lf 14966989007) (lf 3195149)) (node (node (lf 14564139157) (lf 828747002958528520) (lf 14564139157) (lf 14564139157)) (node (lf 12953526455) (lf 7305703380186586021930) (lf 12953526455) (lf 12953526455)) (lf 16711885013) (lf 3391821)) (node (node (lf 10805829783) (lf 7969930263337716285448) (lf 10805829783) (lf 10805829783)) (node (lf 106115691389089) (lf 936856481612562500) (lf 106115691389089) (lf 106115691389089)) (lf 9445746397716005191840) (lf 1035930178205564986))) (node (node (node (lf 1122313) (lf 136355549446256) (lf 1122313) (lf 1122313)) (node (lf 101166882259080) (lf 891813891221798932) (lf 101166882259080) (lf 101166882259080)) (lf 972888033719779464) (lf 16712130791)) (node (node (lf 1543675923) (lf 96768432144426) (lf 1543675923) (lf 1543675923)) (node (lf 12953460911) (lf 828755800662294560) (lf 12953460911) (lf 12953460911)) (lf 123709085573325) (lf 3277079)) (node (node (lf 120407194837147) (lf 7969732104954111623176) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638576050203) (lf 891813893100847152) (lf 34638576050203) (lf 34638576050203)) (lf 999920078253867210) (lf 3408231)) (node (node (lf 12953329823) (lf 828747003226963980) (lf 12953329823) (lf 12953329823)) (node (lf 13624713411) (lf 1071967769371410506) (lf 13624713411) (lf 13624713411)) (lf 129757741613220) (lf 16644735111))) (node (node (node (lf 42333143932933) (lf 1117004871196311624) (lf 42333143932933) (lf 42333143932933)) (node (lf 1417261) (lf 936830093333495828) (lf 1417261) (lf 1417261)) (lf 44535388921869) (lf 17248805055)) (node (node (lf 12147925139) (lf 6051162634893771505672) (lf 12147925139) (lf 12147925139)) (node (lf 12148170899) (lf 828755800930730020) (lf 12148170899) (lf 12148170899)) (lf 8855378520966094717072) (lf 3227943)) (node (node (lf 15944730714125) (lf 8191120055436793167880) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685107381) (lf 891820490707484740) (lf 12685107381) (lf 12685107381)) (lf 53332690034775) (lf 3187075)) (node (node (lf 2886000675) (lf 828755799320117260) (lf 2886000675) (lf 2886000675)) (lf 125907840344261) (lf 62129454243913) (lf 16644866187))))))
set_option maxRecDepth 524288 in
private def p20799 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b0435e86c30dba1b9437b811f02b20754190835d07660ec23c1c6c10d6b1ad464b4061835205ec01880608f03034c24b80968eff15c40fc477d87c60f8432d477b8d26300a369c6d3192d0cde06d84fc865f0cbc32983368d8b01b4362477980da31f2381c0530e051dc605f8c808edf06ac63642d7855e0b5a3b6c4b118ed1d9e0d58ca28dc306ac370474580da1d12136c2b104d91d6e2298c1a80c7013c031415980de0562118c0530461021e036808682b701bc0ad441f80aa107a041c06d0105108602a8420824b0144092412180a20482091c0510245047e028811e88d301cc234408580da0212044c06d01111d1e26b848284df01c4137473f8efa1d1a396c7830e7d00363bd800c8dab1dec36a46c78efe1b1a395c72d0e551c8e39687228e231cb438846ef8e5a1bba3a6c75b0e991d8e3bc87668e831de43a047618f0a1d8a3aec7850eb91c9e39387708eab1c9c3b047538e4e1d523a8c7530edd1be63b687508def1db437b46a78f021a9a354c7810df10036354800c8d4f1a9c0064061818a013c0304c9580a63252624c5771891310e1bf8c42987701e461d4c3780f230da615c079185511ce03d8472813701d404d409780ea025a23ac07b08e911e603d84788483016c120427d80f209f213ac07904e909de03c827684f301e413c420980f2082213dc07904f5109e02e8426825b0164096409580ea0252049c0750125026603a809882e301dc0b8416f80ee05ba0bac07702e910a602e8428885701742154c1587ca30525f6c05b17d9324634b867c98f30b2c6444061992201820cec0c718f1066e0ce867b033532360d9805306463232606c5ad181910b602e842c8e4b036c27f43d58ea61c921e6c3d50cea0f3239dc7270e753186275849e8dcb1dfc37246c5855a030463082830d89328e06f811e994300a420b4c9f81ca00b25fbc12901e91b3603c8bf68467014c119409d8d9a0272373c0530dcd327606e8c9b897e02ea63ecc7d010d0b7e16f80ba99330b8405d46d78eda1b5a397c72f0d6100060008c97809e018264ac2b118c11ce63c0873888ef01ec23b42ed85da02ea3bbc09d0eee048223dc07b08f531d619180028e8b00bc043470b8d6a1c2a26ec74509b91b46368809c98cb0fe42ee46c78d8e0272381cc650465002619180088d8b020c362870298d7013c01980608dc30314156800285af0ed416b4009856a000e02786e10ea61c0c1188009000631aa370c04f0d721b8463a46e781c206c4038835f0646056464686dd0dcd1c06006809d0e021a9a386c7530e1931f663e809c8d931b2404e4c93857e190a369c6d301f1324664381d4991f1ad43604c8d81c2047a2a8c57f0aa109ae038826a8e3b1e0c38e46c58ea61b1237ec07501a20a6437e47498f061d22367c6cf01391c6e1db86af8d5e1c6a645c355079d065606781948da71b4c3c086b29913130405d4c7b819a31ea383c77f0e0d1bfe3bd86fe990f1bd435ac77b0d6931e60298c78990b1e1438d4c798062018235fc7810d7d317e62f82d48dfb010c049426d80e2014c0ff8c7904da1bf4384c7810e11320e0f783d6990306a40be8c7f813a021463ec6c70efe1af263dc0750076024a365c6cb01391cce3bd873298f307fc1194c7787b614b42104c7580c2000408f47158d7e1e0438a4c7380f631c625d80ba98df1ddc04e47198e32027236ec77b0db91dde36e877b0d951c663668c19023d1aae3558718832b01d40ca87768db31dfc36c4c6d80a200cc0628c5d80c2027462e86b08dd31db437446fb8efe1bea397c77f0e5d1c063c086c88de31bec3bf86f082e701dc0b946df8dbe1db43804c6b823e018436c877f0d6131a63c086d298c701e46314c1380f6304a633c6ab0e051d963c1876498cb1c0c04e86ab0d9d318e161827882ef01dc0bb4c6183fe08c20bbc0eb02ed317e04e871318bb1dfc3634c5b87be175a3bbc04101250d161a2866a8d5b1ab43bb4c598446309a62bc07702ed315634a86230d15314e32e8c5186ae30c2627c2f90631313634d86688e53081401646af8d5e1ca2625c353063131260f2810d033d311e1bf834f18853116034846098870bec0898318988315ac33e47218e9a1d6c3904c3f86ea0ddc183827685c70bd417180ba987b009c01485d098770834162827698730e2433e4c37858609d2282c5750c26101c24f44fb89f6029c2824c358bae30ce33b851c98631a4c3354c2f802600a42084c2d86ea0de403c8203058609da615c203052a09d2614c39f06e9309e1a48385062d308e61189bf087626ca612c69d0cdd308e60d89c3087e26c2610c38106f1307e05180a70b29307634c83870cf9306e2288439136d109602e842498331db436f4c1786fe0bec18b4207815a02cc0164205840a081c32d4c1580ba130c2124c13898a11ea608c6430c9a0afc26680ba981f15c42524c0d897e302e0e1859498131a7c3374c078ae212a2602c0a1015e07e2601c65d0cd90f1e1e380d905ed30062dc85b30cf92ffe2d585a50cf92ff611185de97f701ec1ef8487097611ca115c22b043600b25fcc5790cf92fde16282788413082413a460988ce18225fac61717e715c433e44f588ce1552271c4e309ea02ea1a3c69d068e15143364bf18a12142c0164bef872a0d825f6c209058209025f5c57f0a9d2fa626a84d91125) (ReplayFast.packedGroup 6 0x272602e8057139217a44d94d9f8cba36763498668988302cc05084fd1882366e05980a10a06183c27e4091871e02426ccc56d02ca067a6cbc2cf04b1365602e805b0c4617ea5fcc38d17f1364e30a82271a1e0c5a618c65d06b630c26c8c65d1861001e15680069b1f07f415b8232884f132c2134cbb8d2a32ea239c3df08e5363606c83c103f216a40a74d8b8cca1a2a382c55918ad192e04980970c8f0e0c5fc461f87da196a169c6470ce2192a077c0ef025909b62f480730c0607fc381823304da1c1416987270c3d36260c88d1883ef07dc27785c09b0f0e3c0d0872f01ca315a6c2c4c707da11d26c1c1dd1af136063048d7f8ec61d2a691c37d1a4535f63118d7b8cc61a22601c45f1806118a6bcc5730b8134a619e8d2893db19941d089ec9aef171c2eb440585fe041c18e43f587ea10140164ca1802632826bac5391a1935ce022809a9adf35bc46a4d7180ea01e430a8227055135be03a807905ca08741504d6d843a0c7a6b5c69f0a7e19b246ac8d518a61f0a6afcb4b143a0a0c5b248d586aa01ec03c8c530f5a35ac52287f311aa1f646af880891ab20242ba8a450fe61eb403a807704ca23540ab879b0f720e2408c81a29ad7314c3f04c558cc631526b4c28713fd359e03d80770ada158a6b2c69f0cd5356e2b88d5a9ac707d41eb4d6183ea0f426afc26508ce2d2251bc5950d1d273e5218a3702fa273a6acc5671ab1356e3078d5a9abb14d428e4d57843e0a824f3c38700ea01e417589e68ea30e2403a80771aad1b3e25986210ea21b3a582c2850502282a4fbc9f705062c126adc07b00ea13b42524d5980f601dc2c485629aaf15cc0f781a09aab119c3024ab188ce153a522c07b00ee15a4283856493db1a6434648d580f201dc46a49e78c220a9a38fc7630e3d278604089e6883f12bc20f49d193c22744522817f13d927864f08ab09aa709441eb4d518a06129251cc021015204b24f0ca39030227824e8c17b02fa27424fac17f13e9353e02280968417082c106865a9a9b344c1c780948a0303742804d4b89660f6c2f484209a9303840284d4780e612c436349c18182032447e459d8b3216744e04d45821e0c7a6a1c1c706e205ba6a0c0d91a7f070405d4d3d81b234e60e180ba9a672bd45d58b711a7207046994d3b83820af41e083b09a730f241df8b669a6f287401a8a629a6b1ddc05d807706f100e6141803882b306c407081589a670af41d84641817a00bc24085ad09fa05e4320477780f20b0c05d405180a21dda385c70b04d534c60ff826a9a5f012c0164d2d8d2e1a22695c5cd0cce196a38ac71505a931be0e280eb0259048e0d58c6f024534a617c838d0631349e0e3837105860ec261bc371186d0a7614e8d2581a2025a691c39d06020dca048c57901220692690c54518490d5e1ab8c089a3f042c18c4d1d843a0c5a68dc11306960c6268cc0e502dd345e32a85d69a2b141c28e44198c1a1932207c40f002e1062689c0d3012d3446334864f0bb1343e32b85dc9a1b15a4283851e9a170bec1bc4d098a0e148a683c2230635341635182f10c89340e20085249a031a8433e4cff80d2054a1f0c6550bb2175c02583e1082133f610b802c99f70be418d4cf9880e177267bc1ef07a133ce2b68cf28e7b1d8439e4cf58eae167a679c1650ac133c62e5802c99df01a42314ced8d460bc41eb4ceb822e148a674c5cb0b9200b2673c5070abd3396328855e85db0d541e642dd85ba0bb2671c3810cf9338631486270176077427c85c099bf18a405d41dd83da077405d4cdd8a7216ea66dc11906393366086851e99af0da433e4c4d86fa19f23a0c7410e9514ee29d8c4c9967080c13b4c9b86920c7a633c2e5079d2b3e3428374830b074c0c24a9f897e13e405d4737898e18ba003c0530e6e1ccc63386cb000e08ca545c07309661b1a543c6790cf6127a3bcc56b0ac906ee0228094836b11dc23d83df180d06ce0d981b1036906ce0d98a8703722b3a0d9c1b7036606ec545448181b632ca0dac1b503662a7a20fc3db0886107a1eac1c301b6326a1cdc2af076a1b3c1ea839a8073030424080390ef11cbe2b981a4883f107c397806296d710dc2208b6a99ab0afc31e8cd3898218ba2e1c5430b7b170c33985bc8de7020c37981d699a303c417d816e999f302461281f8999b06dc191811e999703940de818902dd33260b7817301e6157a663c5770cf9331615e82f69987199434443e987d20f9c32d4cc1871a0c5a64ac571093d066624c819901291b7e19180df192a1b7c08f4cbf8efa104265ec4bd084d32ee31386889973193c3354cb785f20c5a386c059039602ea37fc3c30cf908c615881ff00e2014c36586cf0dfe1c34118464188fa021231fc6410c7e19f2651c0bd194532d606c84fd09fe18fc6004cb38b5a07e2658c1cf076132be2ba867c993b0af40e78c9c995b038c0964c798396016463c4cab83ae0214379c6bf0de532a63be84148dab132421640f981f21b543604c87990e075a653c3dd09921092652c3210761328e0178c9699031ac40ce4c7d8056104a63bc17901f10496296812489bb1b1c26e4c1b98360ec2137c3dd085908c6118826f06420d741d84c6d89960f742134c1b85961a22601c4bd08590a96279864c85430a9433c82a08f0b13ac32646c38086033c14f8197832e024a0eac0e10352)) (q (ReplayFast.packedGroup 6 0x11545ea47f5979e115c5e845fb80ba015c2fd891d0fea29c4402c45514ed1fd62fd82d500ae017448e8a7514ee115c53985a70f8b30c43fc45fb85aa10bc05980a100b601642fd843d086e110c2208a8114fe29b45318a51146a2a0c2d387890a0613f4243849714f6275c2578727005e02f43fa85e90f8a2a123c1c17d0dad1b3e4918439124117ee02b892500b2244448c82d50bf624540a28923087214ac49085ad0fc917ee02b892500b207440a585fb0b4e1b3a2fdc057124a0b5421780b3015e30c43c487e50b2a152420e85070ad21fd429185fb0d9f36bc49045fb80b2015c48881ab00b6245c05980a1009a140c27e86310c46121c24b8929123e23e415b80bf0d9d0b5621780b30142015c2cb80fb0bf630c416a89210f06140a002c7350e663064365800502411e0e02b805b122e017448e8805124d0b563c185970bf6017402b82d5132a04fc4d942d5986224e416a4ab5886a26aa16ac5fb00ae2ad416a899e956b17ec07d842f186202cc050805b00ae04fc4df896d156a140c402c5e70e4e201255ac5fb00ae271a16ac42f00ae17ec4cd8c31086a0b544c94a798b8e17623b8c0370ee128a62bc88fc93e3015c12c47e9827e26623e4ca8b0d611aae039876e8bf717ec35580fb085e30c43e48a29027e1fa449c89f08fd310bc05980a108821fa45f04a29885e115c221813f13e302cc050805d179e1fa639385028f9317ec35580fb00ba1f243f4845713e204fc09c8af493e304fc062844f08ae10bc61880b3014201745da8bcf09fa11f424b8a27005e325c35986bf010a05e400d800f101623f61a7811c9017044c3da47e9986224e46d547d78d4631323e4c5fb0d5610dc22184410f9204fc5e147c98882110c2fd86ab027e1f2409c8afa8f931104618842f0d5617ec09f84430166028407d8be109fa125c51880bd090e2f74257807300b62ce45f280590f920134402841d0bd2048c5f38687175d1f2609f8aac8bf71aac07d842f186202cc050805b0bf610dc221844114fe2944536850309fa121c24b8a7b13ae01cc257802f017a1c9c3e48a850bd220123e4ca8100b228d402d8a510f8b18f452d82ad0f8a051452647c5809a06ac62e45fb8d5603ec2178c310166028402e8a7114ea29dc28184fd1b36115c227847d14e629a4243849714de274c01780bd0bf629e431e8a5900ba05141aa8a490f921a1c1da8a648bf701cc02e8a7700b228cc02d8a4f009a186c15b85e5096617dc68281450f8a29240e981ab18fd17de2fd864f0bed1aae02e86ab0fab297c2218a628d571aac09d879980ba1ae23c1cc3112711ae635c845708822e3a355c05900ae1aac0a846b99716110c5ce46ab885e30c402e85490a321886310844f086e2e3a310cb7f08862e1226dcb89086e2e02268c63f04b9062e057801b001e06446c4837f023903ee2178c3100ba015c31080fb132a114c6d38b8b0316297c16ac5190a91062e07d805d0c42015c4ca8da7171a016454c805b163e134426984db09b202bc07b803101be1e0c35886b30d721b6435f8c690d5633345bc8799142a062c0a48c771b19062e02c805d1532015c07b805b163e0284026800f16be0ab416a827f012e024c2488b8700e61b1c0d8814903162b123ccc05700ba265401880f7015e016400e80850e8a05e40c0817f04fe2b945628c371b1a2d1c1418b5e8f07015c02e89950062325a07dc62100ba01646d680fb14661e6455440fb8c421fa46d6845500ba03ec53b46d7805e1e0c04240fb885e30c426d84d30c421fa46d98549028a112405780a100ba006c007803101be1e6457b8bb70a26145c07c8a2901f605e40bd809515b212442af817081f7016c02e8b2f006203ec36b86b718d60674586824f16e503e60c080f88f331fa42178c3109b2134c3108dad1b6615240a284cf016602bc2ca85070ad2148c3cc87d51b2a19f434a880a8fab007c00787d508261a546d147998fae19e428385690a4602840078db50f321244049838111f91e6602e84a50ab61e644f2c9e5156a05fc4f849e5830205ec4f24db58cf20e0c47e855b0922066a6d9c45508a601745ea4dad8fd2115422986211b57017409f8bd49b4719f4309860d0fa93656307880a82470c8c15a8122927314cc3f547e98c421e3602b805d11811c6634a86468c43136438c843b087210f426884db00ae368c4cf89c71b5a04fc49380df00ae10ec02d843d12de36b421c89c70f1a01740a287e91b5610740d588030c42198c2fd82b512711c6621e843b09a2134c26d80571b461c644cf49398d0e269a3c5c01f001e183c30684128e33015c21d805b087a25bc6d68439138e133c34a813f028a249c6d580df03561c9c38c89a70d0e273432185e90c1e1f4a38cc04d06460ad438c8db3083a1e2a393c6631b29188602b805b12de013438c86d106461c9c4d386210d0e2732323c0af003605c43238c5691fb15ac057801b0ef212940c9816e91f723ec48a88f902fa244a47dc8fb11fa05fc49c48fb830205ec47d40f981f202126d9c78700a136c602e8057132a10ec4cf4daf80ba015c493843b123936b602e805900ae24dc21d89329b57017402b89530876253a6ccc3831b3136a630685d69b4f10f42248b7e9b4b185460e43418cc20d046b24da380ba015c6d18bd908aa26d26d1c43d0876272a6d0c6150cf9) (q (ReplayFast.packedGroup 6 0x17402c8057129e26cc2ce89330a521f92109c05d00ae084c3ad82310f3a26c2118c43f0882270a109c21304621e72109c05d00ae308c4e34005885e0b542fd87c509b60014109843d086e110c22083bb04da2f84217843d086e11041dd84430b5601745e184950cfa1e5c35c80b1015e028402d80590786093c5888afb16722ab401980c50356325c35886b70df61bdc0eb829b05ee18f45f385e91b1d0a6e1c0829b1b1228c40be8adc8777106c5e085a5177909b60028213088210f42fd87c509b616ac1368b9702721712136c5fb0f8a136c00282130d52110421b85ab016202bc02d80590f2e16fc1368aef17062a8c5938b6b018a06ac37082ad18ea0c845d283bb07621a1c1b48367178a2b4c5a884b70bd201bc0ff870284db17ec3e284db000a16ac10984410d521e5c2df8443016202bc02e805b00b21ae457d8b39155a2ddc06281ab0dc20ab463a8321175e0eec1d885890d0e0d9c5fd8be716b62f7425b826c8f2f16b409c8b9a8d5316ac3198441088610dc217867d092a2f0a319c4410463110c21e8be08427136c002805d0fea1f1426d80050f2e16ac217805d00b601642d285ad04622e2c5538b2d15ea03140d58bd5089e2ed424a867d04262dc41568c7517561a1c32285f717ae17943198802842701741e1824f161600cc02e805b165a02c40508c970d621acc37d86a904260bdc31e8bd70bca363a109c1fd04fe084a118c4db000a017435c800508ae11343e284db0f2e16b42d285ab085e017402c8af915562ee406281ab0686125433e87a5175a08c42c48bfb17951e9602c805d155606ac062805b00122cc2118c05b00ba2cc405880af07760ec4343836717b62d5c25986030461125605980a1092a1e2c27f479780ba1e922d5c05d0f2e1e742d587a597a6115c5ec479d80ba1fd23cbc43d088611045f285ab17c11e4e0db8c74800b136c02e8057000a308c4db805d00ae1bce61189c700ba015c61184391385106e00f800f0a360a562b88410806f017402b8995133610e44cc40058f8a136c47c805900ae16b40a887c50bf6136c47c85ad0b56169416a842f016602bc050805d00b6015c00f801b001e0a5427f8037000a10fc225896b129e26a4494841108261e2c4858bff083618f42fb89b90bca1f4c0868797010205f43d4894308430e040b7441b80ae01745ff85ad129e016c4b58059126616ac057801b0c8a24f4188821f0836250c0c8816f06da0da44bb834313420a0c191879c883702fc02b805d00b224cc0d5805b12d605f40eb86f50dba323434389a08623016c4f84005885e16ac2d28005014202cc27f80571252243a002c05b00ae25bc01b805d00ae0c444db842f014202cc27f878b17fe01b42d6805900ae013449b89530a5606ac05f841b0c7a273415b84b70bd2001220dc05700b224dc295898f083610844c082830f491086058801d04ed106e02b85ad12a6016449b852b015e0e041c78d89128e05f43c9431180ba015c005c9b7086626ba002c051000a002c210403780ba015c4d9894900ae16942d580a1085e02cc27f8929121a007c0078413138e16942d58965062216b402b8951017e016449a81ab015e106c13f83811b1225140be86f3006e087c4af441b80b6015c4b6805d1366179c2d68951083624f431e85f70f65106e02d805712da01744d980bf00da016449a81ab01620074156841b050609dc4be441b8c62013420d8c5e92cb015c02e89b3085e19f44e3878b086a26b2494c0a1001e353468986110cf90a5626d805d00ae0a544948961936625264d68435138d24a614a877180ba015c3b889a9089626da3b8c057086610fc4d742958f8a17ec26d88f90b5a02bc00d800f003a121c24b849517fe0c441aa8771049e24f44a4811d080e08b414a83811b1224a24a4c0b1003a0e3c0c8838304ea24a602b89c1016202bc02d805906860ec44c58949126a25b44a8890d128a25f44c489a48ee317ec3e284db11f211f42438497092a0d545ff84ed0b5a02c405780a112ca24a46c4893d05ee0a4405880af00b6015c02683430762262c4b0896d12a226ec486895f128a1dc44d2498b80ba016c02c8057126625ac4a7890b128625dc4d0898982fa1b9a4b0c05b00ae013421f896f12a626f44878961128e269c3b8c2b50ee124f602e8057127924a605880a107020bdc494496580b6015c6cb477180e612bc3b8494980b6016402b843f126e25bc4a989bd128e14ac15681ab00e612bc6a4493d931e262421f898c925b0e1c155492980ba016c02c8057009a26244b2898d129224b44c58905035614ac03984af017e048c4c3836906ce24f44b882b11a9123e602e8057138a26d421f89ca8fd3007c00784930a36104226dc7c50bf6015c26d87e90b4e04fc4ce47e98bf6136c47c87e900ae04fc4cf441b88361e923f4c05708761fa247cc4db11f217ea26dc7c50bf624a421b844f08920fbc02e84db0b4e2f6226dc05d027e136a494c7c50bf6017449485a7027e29d45c48a8388862e6253ac05d087a298e22a8b8e927311545dc4929925204fc09d8ae892530174494813f171924a6217843d08862f8c2d785b5125214645e34929978e031400f800f082a1044309847d092e19f409f818b15961e0c50d4925933e10d44c947c585aa1f1248ac44f17a923e602e8057027e26523fac7f508a6) (ReplayFast.packedGroup 6 0x1cc439986bf0d961d14158827f04ee2952109c05708fa12d4057805b00b2013400d89211222245c2498487092e247c1ed89270bce1db4398873908d2152c2a68913042605c40a281a484db00dc02b843d0876249a01bc05d00ae00dc1368a71100a2472136c007031704fc0194037800e00cc002842f006e04fc2d7805d092a16d433e85b7003e003c524818b046314e42084213815e006c62b838302e1062e02b805d123a016451980c50372165c2be80af08fa121c24b84ed14de274c03984b1005e014451e818b199205e4655418b80ae017448e80c500b228cc02d8a4f01620284026835d06fa0e041b482f714ca2964191839a806f00cc21780050afa001c02e80b3014213f409f848714de00dc24a85030926144c2af84070fe201742a68719147900de1ad8548800f10bc01980050166028402e805b00ae007c007821304621254136841108fa121c24b800714be285401b85030776062c26843bb80ba2e1c2be8ac50ac615343ee403780ae01744ca80bd0b6e16d4572867d03161e0c5624007846210bc00f800f04da104424384950426015c01980050afa01641dd8919125e265c29680070b6a19f40c5893f0ac600da003c057003e003c2088487132e125c23e80b30142140c4cf83db00ae016449781b900b6259c25a80af009a006c2f3876d0e621ce4234854b0a9a24fc0c581710c7e06244c289c1000d0eee002826d00b2110c54e852d0fb509b602b803300ba14643ea89188463015c118826d15062662136c231087a36c2118c05700ba26545318b88842710bc019800500ba007c00786770ce6145c2088571092615ac24786470462084c52f8b89170e2b142a6813b0fde166c572423180ae19dc00f800f0a2e1044339856b0c8e123c2498571133224644cb893f0a9a04ec3f7859b1295084e33b842f003e003c0198517082219cc2b58647091e124c0028059087a2a6c5c98ac90a5a00de2a687e2806710bc05980a1003e003c0198037042608c41368493082215bc27e426d80ba015c1368995089a2dfa136c4410866264a118c213006e00cc217805d00ae29844cd8b8b0fd210dc5c14213806610bc00f801b001e08c42b885730ade104410988fd04d9084e00d800f0426017402b83bb123a113453443bb888210cc48d4231806e00cc21780b30142016402b84fd0aea15e411887df02960d64602426d80ba015c4918a73086e29aa118c033085e00dc05980a109fa15e42ba801b001e084e08e83530fbd01460628782806f00cc002857d085e017400f801b001e00dc25b8051027209b41188213179e11245da851b14521042109c05d00b211342298bb3154a146c29487da80a304e42de4033842601641dd83c308861104556800500660eec1e18443088216640288b768b33016c59c43c38776017402c83c30a4f2a9c22b8aaa89732dc422b8b7487870eec0028033078612e42be85270a520d6c3f54527885e017453985270d2e19f426dc49505a9014625a804d037214b43c38001818e0ab436380510d62000225cc4b9085e02cc05084fd00b60164026859908860a6c5bb8b39155a121c24b80c7055a06e45ee84db1461166625c842f0166028427e805d00b601640268b71154e2cb416a80c703720ab424384971792289c26dcd47005e1ac464b44b980ba115c22084b90fca166453b813915f112e6299841b86b61fe21e1c7990777017402b83bb097200cc00283c3083604e426d805d00b2015c2ce441b885e02cc05084fd00ba016c02c8057009a26344d9893512da12d40dc89c7086a179c4d68487092e26ec486876d0182001a1e1c00500ba015c1e189b30afa12e4293842f138e10d44d684950cfa1a7420d43c3800a15f425c8527085e1dc424a85ab0cfa1a741e145ab80ba016402b89330cfa14a434e87ea8b4b10fc22589a88a4f19d409c85be8973017402b85268067017402b80330972149e48e8923087e249a25cc0330972110c2208a8089730174539845714ed12de02e84b7097229cc2298a708973110421e8a7c896f017402b86cf123900ce00280330426017425b86b90cea15f421780b30142017402d8059049e04e42df850309fa18f42fb84b90886110459c8aad17ce14b42f487e68973017402d805905aa121c293845716162bd45538b2d17ae12e45e4452780ba016c02c8bdb161e2cc45558af9179612e625c82b70d5512de33a857d085e02cc050805d00b2015c25b81390b7e140c31e852713661676499894f0a5216643f2452780b601742fb805900ae136c49a896d139214b43f344db80ae149c21f87e50b32254a25bc05d00ae0eee4ca899b087e267a019c42f0166028402e805900ae00cc01b8799132a266c219863f1326140c24a8c0102a100de02e80370776110421e8b9687772e2c2298b88806700cc109426d80ba015c31986f28067001413683cb085e02cc05880a10c7e140c27f824f05ee1a742dc847d04fe0eec20d829b0886110424b8afb162200cc518441b800a016402b83c3126a14b43f543c3800a149c3f543bb814210bc05984ff00ba016402b83bb136624cc29487ea877711f402e82d5092e0eec22b8b0b15ea00cc51343bb80ba2be45878a2b006703140198c6b191e021a16ac2d5176a115c5dc42d5889a245214dc437088611045e1426d8afa10bc33e81390b7e366c10942318afa)))) (q (q (ReplayFast.packedGroup 6 0x16422a8aab0f1a115402e805b166200040bc878d08aa01840c0805d145602bc00d817100061e3400080a1001e0254049807d0dfa0a4c22a844900ba08c4028849103aa2c3c5ab80730351014622a844900a108c602e84ad09560754248855b176d075602e8bca80fb06ac00d80af02de1154062805d02b208c40ea807d09562f2a118c1590142003c04a80930c2e02bc00d81710ad6112402e84910ab62edc33e859b095a01f434b878883ab01c40398b5306e231d45d3415980ba006c15682b505622d9c6a18b3e80fb06ac0628031009a3172030c17b00ba2b6a001c0f90f1a000402e80a100b60164007800300c205e40bd81590892115403e89e515762b4404a809309220a5c14f8ad5157e2ae403984ab151206a6158876e82b3017451282b315ad018607c80610b2e1e3400080c50062017402c8159154a00de0d5803682b31e3400080610006165c062803100ba016422a807d192e1adc37b81d7035606a4544407d80ba0acc515400381f219ec33a80610b82171433c878d000203dc21780af003e006c007807d030205641c1819b18ae156c6078003089208c40c080c500ba2ec423f86d68007017402c80031549056629c879080c303e415b81d50f1a00040628031016202bc02e805b00b2013464b86b10db21b941888b2b154a2b5c3b3817b02b20184646832106ba0ecc1d88ba8862303ec20d41d58f1a017415981d5144a115451542b7800203dc02c8057029107560008181056607540d5878d018a00c4057805d00b6006c15b80fb1656000c0b7836d06d22d545d482b118e9000e02d805d165606ac06280b1015e00741c1838f071209d45aa82b118ea000c6528ba8856f06ac062803683ab000402e805915322a944ed80fb03a90ace05780a10036003c0c9842101250756058805d00b200740c0879507060e3c13a87a715220a0c1428a95049e2a3207cc0f90356016402e81af15521e34000805701ee07542d3814a83ab016402e80c5006210bc05980a109fa11f4555844f1542325c24b86b313b61afc1dd40f98f1a00040628031085e02cc05780a100ba006c1cd84fd1b36140c23e82b301f20adc18885790ad6124c0b889e503aa113c1e586c1077628aa1e5c0c500621ad20eac0b1015e017402c8a2115422b441dd80df03aa1b045d186dd19990c4623e80c500620174026867d0c7e18ec188844f192e1ac435986bf077628345168a21055a121c5458a22862300c45158b750776323c0ce42b78166028421785031b3613f424b848d09320314018805d009a19f431f863b091e0adc188844f17621f2464b4311856e031402e804d17962dd45458c8081f302cc050842f09fa1e3402e800100b603e44fe8497164a113c59840f980b2017402d8a8f01be02cc05084fd08fa031401880f885670acc21780b301420e6c27e847d0f1a0004062803100ba325c35986bf07762332159c67501660284217839b0a06366c27e878d00020314018805d0162003c00e8497091a325c35886b305660a7c325827511de00c402e805b00b201342278b3115562f2c5ab80df07950ace33a80c500ba02c4050804d001e007418882e70c7a192c13a82b307b2123c5458bb1089e2f2a247cbbb089e2f6a1ecc2b705622d62159c05d00b601645478b29162a2bf45998073056612cc3b7439b8f1a0004062803107361ad437a439b8b2e1e3400080c5015e017402d80590036075c0bc8181073627f44f289db02de0f641b4836d143e1b7c50143d9815e05e400d805d00021e341cd89e502e2159c0c080f7085e0f6424a8a21089e28aa1ecc05900ae19f42da814a873705e402b80f7085e028402c800f012a15c424b848d07b20e6c0a543d9814205e4007809302f6031401880af00ba016c02c804d00360a5c14f838102de2b5455c8abf15a22aec54483d918d6037c1e186b281f7166c07d43cb87b20f0a1ddc18107750f0e03881ff0d4d0eee05f8084852b02bc00d818d06d205ba091c01f001e15bc14a40338caa148a003c575080e345c2914001800e000402e8057006624944ca4033800e00cc02e8057024604fc48e439b8b6a19f433880b30142126c49484fe831710ec55a41238002001c019812300ae10d409f891a8247015c09f8926806f321c64b40078246113c00380370316017453b4037800200da136c5b71b35084e49c8bb282470174000800716fe00cc09f8a68812318346bb405180ba2ee201bc05d0c41001e000805d0c4200cc0008437088604fc53640058ea61b8a000c033085e02cc050801f001e00dc00084110a32001c21e8443000a29fa003c057085e007c00784110a3202cc0508daf1242001629c84fc8003001c019813f08fa001401b84b5000e10bc019857d016202bc050805b009a09b41098571073606e429683c3088629fc5288495090e125c27685b70b6a29ec4eb8a4d0cfa01cc05e80510002048c5208a5b14ce0da41dd82f7012233221e1c52d0372165c25a805b00ae01344908917124e121c2f3891f0eda1cd437c85828737015c02c839a8427015c01b800500b2084c296839b9222110c51a421384da001401b8007085e00cc109844307350eee1e586fe8737084c23e84b50166028402d8059009a29fc5288a35090e125c28181b914f6275c039839b1a962a1431e800114b50e6e05e807300b62944058804d003a) (ReplayFast.packedGroup 6 0x12d629c85be87931a4c20d400180021f32139c53f0a3902360b682730702141c2ba83c9005a023420484a90a46037425a43658e420d92295c74919e902ce00f80b28a53076c05d40b3816611ea293c3ed08f5144e34b8d7a8a071a6434444db8c1635fc2aa449987da316a240c2b909010836106849881d707140758170885f0e7c21744d18eca1dd431a44b985ca123a062c65d197502fe05f80c4896f1a842e041b383660542217c699085d12d602382aa89671a5434744ad883a17aa255c2030bb9126e276864c8933080c2ec4495881608a42ee4493837a02ea248c21f0bbd123e10f82aa8307074c0c14481858a1912217c68f0d1a198c0d4442185ca0e1c645441b8cba1a321ecc0e502390f2e0de81f8879309c40b580ba878f15cc6c343c3839a04b2029c0530d890b5658289f683ab195c0ea40f3899e03ca0c5c44303150a6e14d82d487770af46a042a58d420a921cdc60f0f090b5e06482d686e315bc6ae42978ada0a5a117c569045d0db61c68d1e86b30d646b540c7818e27021b3c3851a350d4e0698d4c8333033c0cc4311817a1d12160c37d185107f634c81fc81630724058401d8586007215bc38b1ae10ad60858d2885671a546be42098582082214ac095008a0a5214fc47708ea141c1ef8522852f05942b14295802e010468484788527141c148c10d0a4509d626b859e84db194c1b9423183de35e2117c165015d084e1ad866e84030d6c33541fd8742362a0eac37506f60e0461d4197819e065a0dbc659066906ce65681528357034c04c41a9898e0b14317419d8d2e1a320acc0470239048e5ca8ba10c062d2a006c00d13ea2ada090c56f0a3d047e06e80d90b7903e62ff88b681e710f407d40df8b8e17ca05fc0bf1845031605f89c30eb6271a05fc6330fe902c60798704815f141c2b040a18b9e00b2043ccc3076102161c58d9280fb1a6c037c3530cd501461008240809b0114049403780de03840d88700806315d4291401b8b5e006a00ec3671855006e2da867c80030004007c35b069e1ed2006c18102f627a2001c6950cf9000602b801b000236c44cc400180ae006c00189250002015c02c801b125e037c02d8967000610bc05980a1009a003c4838035006e11f42438493132e12bc1ed80310a0600344a5801d0db633340288991036224fc14a84d0803b01b402d805712ce02c4026801d0d7e1a9c1e181fd12e6256c13b827f051e021c060898480a3006c02b804d0002016c4b38059125e10bc0078907006e11f40018487132e12bc1ed800d129600c406f8ccd02422644295852d133626746188c0d0a92141c3bc867f052a3102006c03500da037c0d583bb017e1b0435e86dd001a1b1c117811e80630adc00080f700b2015c0184037800203dc21780b30142016402b84fd056e00c62db814e801f125405980a1001e125c27e84ff1a9a1a84091867c8037000c21780b30142017421e8443003602f406286210d722e6450e8aeb092e16dc27e401b800200c464b8003088610f40008031085e02cc05880a100ba016c02c804d003a1acc35f86210d722c8454e8b99056e16dc06f84fd08fa121c24b8b95143a0f6c04383c304fe09dc5a5400380ba1e3401b862100a21e34000805d006e000c018842f016602bc050801b171e11545c484950b6e13f4281847d0926125c50a80bd192e1acc35f808502f205fc6028ac50d4631340b740518f1a017435c803780061e34000805d006e06a425c81a902b2000c000878d01f2017421780b30142003c02887f500fa13f46a68c0081f306cc06f80c701ee10bc05980af0142017402d804d0fea075410980f908ae2cc45e582ad033a1ac435986d90d7e33345d683bf0c8206dc5ec40f9818e02cc05780a100ba016c0268b2d01f22f24156819d077e1ac435986bf0c8206dc5e94213803e003c2438bfb1a1a10420eaca2b08ae289a0dbc1b91a8d06ce02e80590a4d06a60a2800282b3000c3c6805d028a0b5207cc0c700ba016c02c8aa7165a2eac1568792806f00dc1e4842f00ba01f413680f901f7084c224844f17a103e605880a1003e003c3c582f70c2e1854209407d885e017426d87f4806f017407b842f0166028400f800f006e05143fa82d509fa104420985b30a3e1954030c24f0bb100de1e48061006e0b3c0e8805d085e02c405780a100b6016400d81450fea03ec07c81f9090213b41e3829107020d0c0b783b100fa06cc22b8b3115562d5c36f8bac81f30e3c07c40fb81660284600863f0a0503e60bc805d0fea0f240308037059e074405880af0142016c02c801d05ee18fc0c68383068609d41d8807d08ae2cc45558b5715b61b9c5d6407d80ba016c02c8aa7144e34cc59680bd001100de02e8037028a0142030c0af014215e43bf40518fea125c16a40378142003c04a8097071e017421780b3196a05143fa4009836e0022001c00300ba236a001c05100fa1e3422a800300020314018803700c101f62cb80fa80c3017402c8aaa80a3000c07c878d0002016402e8aa501be031401886d2800703e43c68001018a02bc050805d00b6016400d800f02f206040bd800316562a945128ad70356024c0b7827f06ba014437e829316122d5463581fd05621c2a028c01b015e05bc1ae805900ba2a9402d8b2b16de05640ce8c750d622ea43838d431a622d52001c78d00ba)) (q (ReplayFast.packedGroup 6 0xb23eec2fd05fe00b2181c3030fb91e0602287808fc7130427e47dd860a00b23edc4bf09f910165ad8baf06be2b72106c405063a0bf401641db82320c7a0aec20d04f903f60ae80fd03b6066a3eac5731a01068e0d281a303b6315a294c10b063d039e07380e90cb507960f285288fa715b42af43c783ba02ec04583c68f9b143c2b047c9843e0aa2235c50d08e906d660781b508d6304a3e2c48b0cf91ed611a83348f67119c44847af869233b23d4c79d062d1a762c48cf2895b187425645418cbe1a742a086688ddb0ea4376837289df13bc26f80ba8f2f15dc28f44f59afe13d2059c0b31862215c17d87968aa718146bf85528143173405047a78c1e0ff463046c58d8a00b23d2c3f70a451e5e1c1879702320d3c18c46bd8d461af23cec215044200b23ccc35519d91e5e61880b311411d0634a86230566191464e864289071d042414795898a16523c9c4c70c3e11ea3c8cd7f0c091e3623384828f170d446c8445d8c9a094422e478987d210b23c3c0b709f91e1620e8bd481671dbc05945018a02037405c82f68f0702e416287708eff088c1a78c168ee713342ca47718d3228da1a6c34d1b211dbe17d876d869e0db23b3c4c508ed1d8e11185da8ebb1be402281a2816730c4059475b8eba1dca379c39f0de51d4e262847489cb189c27286428573080c15c47458c1a29e239cc60d0bbd1cd61aa81528df3067c0d180cf012d1b8600a802b0821136e23384da8a5708942ef429580ea01ec04f80ad1aa1086e10d889c845f0c1c1b940b38166212210dc8990a66220a059c0b302c314fc6cf40b38166103420083fb0aee0e0c11782fb02321c1c18e821b00020582117c0b3080e10041c18577045e000c429852b10860a54370885d10a21bd4426422f8aee141c11781650aca131437346e189ae136441c46df8aee04346248d4f034514ae41f8533109902ce36f80b2852b212c420884f10b620f423384d30dc10a4e2a8857f0a5502ce1c180b305f60464111831c816715dc14980b3070615dc001829510a62174428885f10861be4426473386ea0ddc03c83068e6301dc03c83768e331334605416187060c1c016816103291c2e33885d8860f0c1c184802c8e0f01dc03a81a28e0b2a5c1918b1a8dff172c10746f386ee0dd403c86530de516be2d7818e8df70e7c1e846f989ae1bd623386e08b37166c25343b785a20eda15cc2b904ed1bce34c839f187e0ddc376c2c50d1519be05c8594831f1a641cf868c81670e0c2bb86130cde148c059818f094d02ce30980b28007183400146e7880e1b961ef84748dc70c1c2e5865a8dbf15dc36f46e18afe14ac5f542958aee0a5236cc577021a14f429246b7821a1b620c7c18f0bae1adc2ef46df8a7e1b7a367c5c70bb50f2e203861307951b2e1ef84788cdf184c68b46418d2619ba217c37d085e1a6436542958a621b7a059c5d70aea101c29186130166195c2e583ed032a11ec07280b709760a540b84633880e09ce30985d6803f007c367827308f2191c42a42738d9e190413986328dbf043429246cf8d9e18ce00f885c8bd7184467143eb897617aa062c6770c85007e36f8641003e09cc062847684e7183c2ba863308f60fac13946df803e1b3e34d86410a0e15a42b0865d0d9e183c36f46038ca632ea00fc01f0d2a180c42b46c58cce10fe2e7865a852315dc14843cb8b96175a14ac57500f6160c01683df0952063c291419586f20dd4161827683071144225843f176502362548c7b08b9007e3208569003e1f5c3068856803f190428385690ac208bc42b860d011a007c0c1869519c5060e408883710a6074c421860d0932209c23a8081014e0a541e588c8811b215c30686410a0e15a42b081550b6a08bc03d846508de11b4203852301ee1ed441b8811011a065442981830dda1d8c302861b0d89023e2e582170bb10236306816b0702023404746df8d2a335c346419589da12dc0ca8c068b33172c10c85d8803f1b7c23a802b003e005c29c85988dbf1a8425d8cdc8dbb14f428f46478c1a1262320c64710921b74307864110891b763238477018a2122255c4ab04ed1b6e32985f886030c041bd46038c1a180a36cc1e7034912ae2e584aa8c83126423d847909c2131c32046038932180c23d46d7819e024a354c5710d511b4e32986570be5191e323860d10891b3e32e841b018a1a2423a8d8507d615841b7865a8b8713cc2e146cb873e09b21abc54706ad1ace0b583ab0ac2194434646478c8e15ac2da846f00f61ebc42286b30d811b1634a84b30d12194466b85608d83177c2ec840b19e11af617883ce8d73324c32646b78cae30b2197c239065d1ad633383348d67089467e460b8b8e199c30546b18d360d12355c4ed0b811aa627685ba8d4f0bcc64c467f89d6190a1a2c661068919be32e86888c8f211424c84750976131c32088488c3f0fac30f46418d36190a31fc4c701750e761be8301073a0dd231dc6510ac1120624082768c671a6c3014621897616ea305c23d0bf11676173859c8c0712ec26386428bf716e423a45eb893211d22dcc4bb098e19222dac50f02da15822d7c653058116ae25d84748b3f0e9c332868c8b3b087c151426d84da1a32047c2dd011e0864151408f85ba00b404782a68b3711ec25d84a88b3301ec28e851f07be327a139c3df04e5160e2ba840919d5) (q (ReplayFast.packedGroup 6 0xf6c0d880e10112027438084670dd201fc0ad41d580ea01e403b8377149a075433c87ad14f209144b989070506261245fc0ab0046201c12088be9183200c1ca85e712d122fe46085e7117d200e03c807712ee26844a142d590060b5252dc07500f2292c46a8615070e0a9a16ac8090f7a02ac00c8025002201e4011807712fe1f2c52787ad05aa09041238a790e8a19e4406873305a21f0c1ca826516790b564bf87bd05aa201c52cc5c70cc617e216ac7cb00f201dc52c82d5072a1f0c1bd83770e77195c39d4a5984461ee2527c07500f2355a4bfc355149d0b5603a807913b6094c16a492b873e0b9446a46db815602a446a83b085ab0a8416a87ac83ab17dc03c807706f6075436d48039b3e051c6c84585848e200a196c07b00f22d4c2f38b16824b01e403b83a706010016190807b00f225e44ba8983095e0cb4343892b12fe03840d8852d0a9a1614002812494ab1a4c1a24a5180f225ca527c07500f2292c46a838705ca293c33882a6949701e403b8a4a949f0e1c6334a4d80f201dc1c0837694970df41bb497180f201dc1bf8d0a92af240c4ab828712e126861af89a0948301ec03a8d590fe6119c3ec84e9181d28fe61887fe8d83184c3604779843a14a2019c575080e00cc4b5443f8cc610fa261c0290a1a1de4261855e88db11b42c3855e947b0aa451bc0d1012908662e5821912d528d61c5821d0545031606285ba8623323c1884a3393ce2352518c4c70abd28b624680d3097613fa515c1ef0b7d28a624b81ba944f0094216473583ce1cd2512c6290c89288e497864289ef13dc32646258c4a24da510c1f30b89154e233855286472c8454e832316f9287e0e181bd0b5d28361cf83ce93fb005463e492d843e185449649f7843e18542ec492f899a24ba4efc60d0c850dd60e48374895b17fc25649618ad219f2066c5670ae605c201dc03b01991c5e30a89608def277c37b871693eb184c2ef40e981ca03a42b049f18aee148a4f7c33b196d27a62768c9493c701e4162893693bf060438b49db96f2179c58e4063817a018a4ebc62f099a1a324eac2c504f910ae25e842a8e372fbc1ca871a93a71a64494868c8bd315d429245e58b76036c2df417f82fe2cd45e585e917bd05fe0bf8b290bc62cda0bfc5e70bca2f320bdc9d302fe05ec4f749d393c6060455949cb9396274a4e6c9d5147e05f452549cb949205f451e471793d605ec4ef46f782fe2aba0ecc1d90dee1c5a4e4c3890341271625d86e4938320ac040887e937b05bc209c0130825130e0e4816e882700a420943e589860f9421649bb87be1d4a4dcc60d1a0926d62b385890ac118862c386210abd26ce089831e934f0b24028470b86a2088c38583170cf219d465c85d88e17194c32b870b0cd50f8e1a783e2934b1f7401680ff06311c265f88708933b088c2e383170e7719e42ec4709822614f429043e38c1a088c0478bfd0bb20c6c1f1804901fe00b21f6c6550ac215941f687528da30e1411186d08dd70bc43518c8a86730ce462746d1867232da364c38705d61a8c1e94185830a0e543758c8506c5134626886048d7f012c3e644698bd217945c74459837a01dc06d8c7084d706f40b7408987b612bc02a807303621b44364873b0e121afc234826b02ae02220dcc459194d04960dc8124815f15a4057499b8ca619440b28cf307062b3a4cbc57719b115460ab85508dbb15dc08686dc932714f46864991886e2efa4c7c577187126362008da893170d540a8497d8a7a25f24c4c6951b15260630886a305d619124bec4010cc125be2008d7689730e1c25c46fb8d321bea294c38d0a511ebe1c287ae8f4f15d43d342318d4a08c224ac617092925b630a849092d7184c67c441b8d26106a0b1c56d02c5166630a859890730dfc41c46618ad234521a3c661068d128e34a8ce08943128c33b84a085b70ba416d80ba924f1a5c2b3892692cb1734212441b8cba1a24165841a92c3087c53c495b87163472433c86712b5257e331862d0d15219e1ad886692b73484433495199aa1a3a4a4c60d0e8231524a3c5d7011e0fd24a2c049082124f609682ff063124e62c785c0926f036c64446ed8d160b14376837701e205c249ac539024124ce3138cde925f0afc69e4929874a0e8c05d49278b12170237dc37d0df5249615582a905b609f2491c07500f6129a490c07700f6159248fc29b12c12476094833492370b8431282d2819b033404b49178b920fec2eb491582860692489c5df0bb2172420849118c1a1034295490f846a083a486c1450286096a47ec19b18de052247cc38903de1cba477c13f027a097246dc6670bf123360e0819a9153172c422489d821a07a429c85bf033602c428f485b85f234aa144c26505111f561c187d490ab0fec2848522909f01dc03c8378909719d40d248458c1a1762401cb3b1ad22bfa16ac2d5167a28041438b008f9b01ec4014375839e0dd20b1c1630f992106323847a8f0f028c3c3483d8096175a101c20304f520e617d8318900b071c62b47b391521ecc456480387be00b23f4c7e9104d1fd62b6850f02c61fd43fcc7530ac91fd62b687d30ac211d40b182068fe3057c2b045b98b7211da3f1c64d0fc619123f7c6670606196a3b0c7610c0d1fae1ee87dc87870f0c0a447e9906a099442e47e7887611544ca47e58bb2195c18b41038206) (ReplayFast.packedGroup 6 0xb562b687f08553274415486f714850aa61da86f714ad0a2e2c68cba8513012408e426987be1052133c1e10b79098e0f085be84c303c40b742138d36084a126c53f1101092e3ce831a848b10f421889ae83fb111c5e7402f8c1a171c3118663005e17ca031c5c70c460acc33180630be507563a2824104b106e6178825e824b0464092415b847a0972092c38d0aee1c1a07dc33d19f5038626b85a2817b0b4438d40238c26008a04ec26500f601d403c8077010228144ee846702ae1f02006c00d1399008e2ba8407124500662b98c90800b006401187fb015a02a403d809d148a1fcc00287d91012119c3f685950afe23d2002c09d017a00640118005015a0094212857509d601ac3ff40bd804601ec28287fe813b008c3f0405f8d2a017a044c4670f22153a031c695012218340dc864280bf183c33f4023800a02b4012842d000a02b401284250cbe151c6ce4019800a02b40128019084a15042164019800a008c00c802f0c1a1ffa017c6a1015a0094311864309e6109200cc0190f5a02740174019803200bc00287510f3601e469187c3015a01ec012807703fa35644f6861b0fe615f4212880902ae0994560855314821f6430987fe805f006440487cb101a02ac04f807b00f204943e1802f00c6017a017cd590fe6006409287c3000a20240568025011200bc21240898f962034055809f00f21eb417b82d104ca237a02fc7ad05ee0b441328b408033008c00280ad015200940108809084a04b400c87510f3635643f980890726292c46a802f00bd02263a8879b05aa1f0c46a815706c600bc3908554805f2904233802e80bf01ec03b87c306aa055c563401990121f2c3de880d0156006404f807b004a004403b86630d2e017c34585ef01120e543e18a4d0e661eb417b867905a229043824089901a1f2c055809f00c61eb417b82d111c9018e07d87b880bf02ac05482d5076100be30b87d8804700140568a26800b075401180bd000a075401187cb0da21ffa002c1d5004602f43ff800503aa00bc01183b3017a03843fd89710f860cec17c895b0f5a201c02f80a9013e01e4111880904be330413282cf04ce1e6c0fc80890c62074c031844315c103860ea8971000a00bc01183b3017a1f0c19d82f912b61eb4403805f0ffe088c404825f1982099416782670f3602246ad80810fb102f619d8d90806f25c46b7402383aa1e2c1a780ab03aa00bc0118241000a017c12d82230ffd00be0ea878b0bc207544b8800500be01d403c87c301c21ef401b85f70da6056c46a87ad0db61f2c1ca880904ca280401780bd00f601e45a7841f1699056e03a8079043a256c12482a0806f001402f81d501c225c401b80fb856e1ffa01bca390f7a1f0c02780ab013e01ec03a807900ee23543d686db0f960e54311880d05ee0b445618b3d16ce282c5b48a9304c6098425783db017a00bc01b40e192e21f0c19d82f9047a256c2fb825d04b61eb430d82cf0422202414482650ec21c3a04ec07505ca24b43ff4063805e180403187550d75022603a80790516280c38785e30ec101fe22180fa80d7184c035400580fe2954002406b852a0ffc4914005947e0014527809d00fe01e440488070f5a01ac04487c304ca0d0c0704089824a01fa035ca3f000a293c3d6880900fe04943e1826500d602241228a5080d701d403c824d0b09001604e807f015a02ac03c8077000a0d041ce82f105ca202440387c30c5e20343d682650c3a260c5ac824b0bce2c62002c09d00fe28fc03c807702b61e3c40488070f96099c318860d05ce1eb419685d90552195c1bc87c304ca09a4002824b04aa0382002c07500d601e403b866b1276240c4bb85e3095e260c66a897b000a10ec061847f07320e5c26e432d947e01fc0ad809d04ce0b9c3d68807101201e412182510cd6099409287c2855319ec51f807f02b6027413382e70f5a202430688070bb2177c32a89210fe60aa43ec846704d2099416a87c28553101c3f0426980f601e44bc824b0659099e0ad80ab013e0bdc15b87b882b702ac04f807500f20d1435886710cea1f2417b40e19626179c5a3409d80fe182c51f407f947e01fc04e85c713ee03840ad80ab013e0bdc3a2824314b1056e1cf8a4a81c3171c07089f711a903862e380ab01520ec44fb80ab013e315417b409d80fe28fc055807500f2008c120809d01c209a413386db0552093c25c815b0cd61ba4142879f0f4223043d146e992ba179c4aa466b92ee179c4b144b98db601e43df87bb0f8e20043d58265072a25d216ac9710f710aa651f807f013a02ac01182411b22201c4b385e7132909a603f892b12fd038651f861500fe02b405580a900ea01e403b84b913ee087c17386570c9e0aa43178c210cea0ec4345409d80ea01e403b809d0c2a12e44fb821f04aa195c32782a9184219d43358268813b02ac011824104aa027438589710f7a1f0c40386db11aa03843e54269815602a41d8802304821ef43e587c3100e03861ca89da80ff28fc03f80e104cf25c40eacc310f7106c64f289ca82b7242c2f3890081c302ac0548075076224b436d409d9b221ee2044c07500f2255c04488ff05022412044c283050a256203fca3f00f601d4035807900ee296c16a8c310f1e1ef440487cb117e075451c87c310060e544a089751212268c4c3893104ce099413480c1095e))))) (q (q (q (ReplayFast.packedGroup 6 0x14963528389190514862b78c908a2b0bec4844493823227c2242c5691a110d4e32c852280af0e544e8400f833e0d4c0cd4001801e00046c887df0a7a202c02b436782320e344f88659063100066c88000851b15bc2dd42458c3a18d2108c37d073e1cc43aa405986ce182c02c803705fe14fc10887fd0f390846122835506de016429f860b04420d9c32c87a5092614e404d853d04220bfc62188b3112a20bc444882109a6020428a84850e861c4414682651171145641083ef0a4615a40ba88af02ae231a1f9c15705250d66494870481e70d5438f40e781e6270c4c88bd080b3044c1a58057006e039a02bc05700b2053a073c1130c160d9c32c85210096147c2ba834b1886265c17f8d0d126a09143298359070a039c1f9802d07f6194c1c2834b189e145427d87870f321af40f883370c961f6c05c89408a2b0d2c1b78d7305fe05d4459889511122084457882f09a6055c4f0424586ce194c1ac81130c160d2c621822310e103ce0798245136d124e1c281130696313c2bb86f903ce0694637876087e71fec4d283f30e11039e17e8366800f184c00340cb8aee1492023c0e70a2a011a061c077092503060608a1901962822060c0c101862d8a4a1c61314f1250628183b083fb10d40fe407397862f542188be080e30e041b9406d80e201b40398a0492772fc4291493182021482497c69712bd24b632d892b8a1e1434016449d8d2e06742df864b0b7506ee24e81ba924b028c0528589010e1a3a485c41d03610dbe1c58d6c84130824631833084c3071c1b7826092130e7c1be8372920b1a2c497868c92071a641cf828692031a842b884ed0c9a1294068804c84531854114859907e9168e32c85090a161e742d1404d894a013424f48ff82ae13d23fac38b071e20422f1c6650b120672248c53d0bc50b9e33a867905ce124432245f18cf619e42f84491871e19d433c821f0fea124231cc4d70c7123d610f82e70e7219143fac59908321e863fa87a091cb070430342298452175a08ec029002e0472114cce90452177a46fcc2f051123561ca8362919b19ec33c83ed0bb923060e38606917f104c241489d9b0a157a076c0ed055d120e3808564822315fc269848282030404088802c8cc315a4330464b81b6192a122c43b0489130e23784c28c43159c3104741804e1d02393c72718a91c5605a87148ff714f43fd47c18d4a1f0225cc0dd09711e962ba87a488db159c2364779869e1de242ec60f13d107de2b881f68e371a5c38d41c58ad2339a0bbc1c502ed1fd60698a288ddb0ea437644a38ae6128a3c1c38712491d0600987f48e5315cc44e47278e4e1d0238ac3a30f051bce1be86f289cb1a5427246b38b261aca2cec6150b3907de35281f6865b0cb412e45ed8ab617b2023c0470e51020e0608715010506de32881b68d531a843544847908e2172440c1290291211e34988470cba216e29f86688ab31964328818f0ab20b02425c33f0e0907ae1c482ef03d60f5a382c6990e0913de35182f50c1a13da401c59119752006231826f08c11fee08884030a411fc60778cad0a3d1fae29c89968f9308e411e862e8f8f15c464847c18ae628aa3dfc54506b63092330c6610732339a3ddc61719c5192e26085468bd71aac276860f0d4207840f989330d1212cc3248665057a0ec435584ed0ae2183c35085eb003e27a42528045019e192a355c6a10ae21aaa3d5c3ad1b15076606481d88f1f1e3c5f683728f47103c20a8045181d1e8615582a1070227523cfc3ff1b511e56511864c8f2316dc19b478f858e0902336c3170ca619b227ac46709e91df6121864489eb13d4302476180760522382c7050d191d561cf8705031d1c7e0f8871e8e431a641be8a0c83b3076416b471f85de0f5a38dc6630b1a18ac344470f87fe27d2382c69907a20f3c497868a80bb01743f5470182de05d40e4855e8def0fa421246e9858e32c2369c0cf013112a60228ca8894312a42b5847b09411b46331868c8c0f306c34641a1834201040cf40a9813e02a40fc424b869e15bc089851f0cb21424285824a86c3181c38f83608d8b0be442d86c48d8f03940b846af87d210a2106c6770cf60834687831c87730e545f786af077103e644480f911751aee2c582d48d630d3c294469b819a324233fc60f0d422fca339c69505c22892295c947011e33a41fa852a8ce31a8c30882eb0c9919ae1c587dd063918fe20480308c170e1464d433d85f20cf4087831a8c03176433c8cb68be70e2c10e89ee8be312a425283df08f5016e03d805b059218fa142c07b098a34e2140c285141e27e41408a068bdf19c433c83ce8bdb07243ca45e98d4a0e2467b451b8c22185c27f448388ce120c558420d87f6103428d820c8bc70ff42f445a3871a336a2c2c4a70aaf034c04945538706331a2a3c2cb1a7d0a1e1c483d2850b0a1c5a18285160d0a1e143828316051506339884a89bb071c46644b9857e18f417b4339870a0ce220fc0dd083d12be2f685f10cb5107e15f8c8887b7082c13e43b58cee19321d9c4cb08590abe0e5812c81ab015c06a80ba835b06b415786c6873b1df469742c5858a131c0d4847508ee1a54015855704fa17ac13b412b82560cca1ccc487138907661da81ad03b1022e1c7808b03490e5e0868d1880cb019423143458c220b9c51a43418dee273a196c05104bd) (ReplayFast.packedGroup 6 0x736200873880cb100c29e806481eb195432b864f01ea07340e5868c84e311842318423082d08be1c586f882cf0e040148013045e1ccc1388167017512862c981c486130c241d5816706f50ffe30684eb0e1e0ffc3cf839b0dfa172425043fd8ad61aca046c60f09d615d41fe808d0f4d17be1aa805185e2097c12e805105920b1c2f7426184c2071c2c5cd19063104562c586a6820704541108215020504561c68cc1063e04543ee4103871a040c3ee831883c7078c4d249a9869e01a4089853d02a6053c0df81f89327044c4c949378caa17da3c3c787126d0f8e11188450cae0f8a47ac6950c23184447a489d8ace193c44e422b8a1608aa4ccc58904c20672358c2230d61062e11189b280ff01fc0c589a9088e26c23f3c7e71332110c5c447c78c261f1a3c0c78102be162430349438446250a24dc6a10935227632a8589113a16ba36ac38f1b410f561ea83cc8b3b0b9c2ce43b387661b54344498987f209ca095c3af02551b06131858d09390c9e12f832704b1176e30986c08a6b0eb4314898882370fec08d43718a6a0dc42ed85090a162732300c40100d214f460185c90a1230d207dc33d0686001411180fb0c0203fc4aa452b8cf214aa4e8c92b0abd273e11189ee939b089410b802c939729e40478225005926de3fe89b6938b04ec2dd42ab8c2a0aaa2edc5db0bbe195461949bd8b92172c083411b8b8e103408d49b7820224d24d2c58b0b811e862cc87a10bbd1b6620086d89263100429e8917000a175c32a85cb1261268e20689548d8300142ef83f90d812686262804c932f13c427080ba93230bc431a4987814e02dc0fc49838cca0ebc2c7868c84df10ac0d58a14818b13cc3508543188a33bc13784c909960312046c3e5011925fe25f8642836b1a840da497b8ace19f24bcc013012d25de29e8c448d6f0e2435b4975815e13144ae41a18342025c4e4445b8a3e116c29145ef8d4617bc3224965890a26f4057495d8a0e15a42fbc48301ca15920d2c045034917d6283865a82371ff43f741078236041a066c0bb019a13e425b44a98bee17d42648964894b127c25484a4836b183c24d80d10369047e350811f09f20ed42f244bd897a1bda48ec1cf017505d607281748e3f07cc2a34107820e00b2131c5430d2e098c271895c8d8b159c38f45878cce08f41a18305067a1b12182c3051239127634b849c88e3161c2af846d046211c42d54969846a085412d433d84420cf24b3c2f11a0a0b4c30783368937183c24d42ed83ea0bb22d1c1250b45258e3078bf8850f1a940f782868e531a946b1453f873e063c15c8c0b03921b24379427b84ca0d92105c20b04f50d4629f83508cdf0acc3378c548aab1654303436588ce055c1b2855484c7163c131438387061ca2125c5390495033e067867e80b3044c02c495d944202ea126c24d1b3e222224ec49d0d110936126888887730b441dc466f839e19bc1d8492f8d1e070404342a793aa0a9a3b9c53903f102c605887730d1920161d086db12511fae2c7862f0d1d1e064028c570b1e067238cc68d0e321a2a3b9c1c510091cbe62b89c8878f16342c783a3078d1ca608685770d2e07a429c81a50b8a1e040654691875a24ba2c1c5830f4a1f743b6454185ee0af415f86908a2b150430384dd0d19125e4ac81dd0176034c39742ef8aee1ca43f5810d0a7207a406585c50b7e011424b80b1001d0ae61cf8699031e1dcc345421186aa0842147c2fb0a2a0d2c6138721051e0ae216fc2ef05bd05ae05284fe813316240b5404781a20262000c001008d24ee000893a81870004061435980020d62496c001125924ae000892a84230004108449d80021272498c0011261168e00085a2920b0004482410180020402114c0010451192e000864a8bd700042f5479580021e52353c0010d4d092e000824a8cd70004335428580020a124acc0011b05028600080a0841b000410646c580021b124abc00118e50e76000839c8d7f000435f441f8002107a2a3c0010a8d1fbe00087ee92ab000467442df80020b7a4a4c001129118960008624928f00044f1422f800208ba16dc00105b524a60008928926f000449b4459800211621f1c00107c524ce00089328a57000429541e5800207923e6c0010f991f7600087dc89df0004277430380020c0a1e3c001078d1e76000879c860f0004183473380021cca360c0010d810fd600083f48eef00043bb48c7800234d21ddc00107750b7600082dc83bb00040ee44a38002128a425c001153d0f5600083d485c70004171480b80023042115c001045502ee00080ba89c70004271402d800200b23fec00117e11d7e3b2875e8ff70bec1a7895a88d716244da846b0ac51f7e32e85450e3d1ea666485628ef7185c60e47558cca1d523b0c1f5124d0b0e00086630e36274a0cbc27d13aa0b0c34540cf8ae213b430786a90b8a06d40678197009a005c609475580020e844254743808a065a1a8c3510ef5026e04d8d730082148a398c3e10abd1c7e00085891ab212742d742c581fe0b1234dc1f3124d16be2c48d2c858b00043d4416b831e194434c839f0da21a3c1be826d0b5e05b40b585670abe1a6c217860f05891c462c486970b7d1c263098c068e0b183c60341038002045408146f9844e18543f246bd86960e143528d608557089c15546358d461062305c60f195d)) (q (ReplayFast.packedGroup 6 0xdca21cc88b10fe119c44243798d7602ea1b9c373038e0de2219c01b0b4e122c2af429f853e22fa138c271018909a62768c0704d2013220bc3d111410fd64ce88a087d3244c45043db92460f0a1e8c223108a195c18d41bf873a0c6a0a7c1130a7a054c0a781bf0fe1019601b811300c90f3e20688e486a70d4c18d43c3895e148a1c2c3c30b810d5e4388265105d0a7e36589bb0c7e0a7a1a5c3e9040e1e221a4cd67125615821a3c3470345019e4a5806715c50d1e04b80a318ad0ce6452834710dd0a8e2fe865306d909f635888a083fb00ec48a4183857e0bda039c073030609f45df8439177101ce03981fd177a10ec5da427d888a10cc5e840ed84be087415b86150546256c17e86530cb209f4076418582ae0612151ca3d054509c6034854309e609c2169c1571035097e1108d448483097c120825a85371eb413287c283bf08bc45041b997d206e2033c43715c9016605a80a305ed00de01b806707ea01641ab88a080bb206c44d886f11fe223a024c04900b906c647d8441036101f60ef807d08ae112c22889aa8017247c14d85a5001505ee0d888fb086e05ec46282d302fa28ea169ca47086e29220efc07d03be113422289c283bf26bc2298bbe81cf00a420a406781ce0f6c1a480e700ce077c29282510a51077e03382d302160d240738067070a0ce418f831904a20bfc0f383cd055e0532073c06703be1a7c07341df83be019c16986a501cd0b4e02c854883bf019c085873480fb01f40ef84470892271a0efc9bf089e2f820dcc88d10fe135c44340e783ce042c07341079252105a033c05900cd03ce024807b07be1f7408340858aea129a03ecbc3177a11544d64067810a0e141a5807d087a0d2c351838504a2197c39483d7079e019c62788390632077c01b865301e624cc16940f38c96259c05c84bf128101f61a580850372021403e834b0d460e141868c590f5e03cc0ef813b199e228203ec34b0d460e1418c865300fa039c0ef81f50a920d62073c34b070a039c1e8443d863e04dc6764359989e0d621fbcb5f16ba10dc4c243db86960e146048d65027a194c6254085810a2294042870b113d03b630a80ec86b324f40a7434d82620cd2174c97105f624b2155c01b09de1862076c31f021e305c15b82ab0546025405283da81cf0c64076814880ff01fc073400b8536002a130c7e704c1056e28c83f702b50a3e20384fa84c3267c5cc843d171d06ee32b85cd0b9e041e08383188367159c2354085837606cc35e838506961ca435281f5051e0ba4126881710da1f1c042826110fe20ac631810f04ca020451b89fe85d30e1435e83a506960a3c2c582e903661ca40fa88a10f8e0d3438d866310361f84447835909aa0374068895d15cd0d360d98385069607d439486bd05d22284352834d19aa1a1c2e0867704461f921a6c34b114617fc30e8ba0868f099441642e98366229a042c2e9010906ce1c2834b0e521a941a385450cda09440d941bb869a06ea113c4d3112d06ee1a58549043623aa042c28f06960e140428da10c2a089c15b86e103761e0a4b1c17d15892576564817d143125665c88b230bce2e82130c839063e098437e83408cbf04dc6a9418b8fce062a037c65f00dd21562b68da086e31994362421988020dc2019c219006502c628580b08433008c20385750c2621542cd80431276086404980a701a611ec28243a78dda19942b383a70b1216bc3d484c708ea11ac4a8c02902dd0e9e1d385e291f319942d7469b8dda1c6c34884ef0d3602ea3f7c5070ff20f7c2b247119a5602843f744958cca08f4159862309510c5e1c68002856f0e2c24a82b7044e021418b810f11f100c60118113006119ae2b38710892b089c30b831d092a195c6324495844e0adc18e866b0cae12522c5ccd10b15202e1a78d068f031a5c3c043f98cae0bfc17e85dd07f2102c016422f84460d3c03483f504be08bc04f80ab05ed1be6399865a8a271624289422b880e1212018c4070df210c41158030836b06d440548f987f21f720adc15b06311fe628387f9015d23961fd87dc918f045c082895489b319440ce424589b20912387c69512c50aee111870e84830aec12044938b46124a402c40713e91e9e20e8b568df325ac01189bd0065056e32c815a858b356437c416785f60b12010c02102cd078e2b381e286770cec4b447a5873e201202cc38500b11cce32987328e0b13b4382402f805e2522261c56b09851d0601487408ddb1a5c4c145098b922622076c32b01d910c628487a485b302d437641ad819206b20c5cb85171e10c45cc40598692062c02c427d85b209f23cfc95d08ea02dc68c89748ec7071c2b147338cb226644da463f816e2592257c6590a1614243ce831a83b70e340ed412f825e095a024c22100920c7a211c6590f4a056a081c12502060fdc1b3415b85fa041c31f87dc81df0eac1d488c681b723940ce40658a7a01a40a78733037e26a405480d901b6056c12e8065084625dc077805d095d03960f7857311f203944e44733869e33fa1fac22307ea0d3c18d831701fe14aa37cc5890e361a5c289862d12b10fd632b82fd05fe0fd43b1429985323492231c02908e90b161a7837f058a20e20d9c34f03ea1af40d981cb1315118633186c4884714f4677441792a20f4a201c4bf098225020a8c40112d9038e0a980e302a1) (q (ReplayFast.packedGroup 6 0x1a9c0168235025d0236026806b0062015c226807b07c501361a7806b0d2a00c4332805701da044c17c8209011a03fc087804d042a0c541a5867f01c6033c1cd84eb04860d3462240cf995209342a48073099e0872049c6650255013633282f90c1e1a544f7867b073a01346548093005a187c2c284a4812700ac11a8093041d02361a7806b0062199402b80ed02260be401b82230576211435785c9011a038c2a483e301f61fb440387850f9d023630781751201015e1a7803105f21994076806b189e33ec1e8867b042a088402b860f09860ccc2e8839d1259015e018834f19f60884627867b00d60f4433282f901da183c34a81c900ae0234067804d80be1e4c02640cf8a9232a412686af00e6155c2cd861f094d023617c80ed019e150c223405787a2199417c80ed006e023412686af00ae061403a87ed0f36201c054890a80af081c076403181da00c4101805701fe01ac07681730062152410d88a107c601dc0df4203857622820dfc22307c6176c03c86db080a1f0a02bc03100d60d3c20b403181da01ac3078695069e15d4018811308620f6c02b8a4508460c6c10a879d04060ccc0df84f109c2121c25081c5132e24cc35386850efa0b320dfca450d2a190c3138681015e05a4353864c80af03b41a7806b0c1e15d408983db081200c40b98037037e133c2ab822f00ee1b6c3de879b0f861f2c0548056845f03b42ba84af0a3e14c410ec871104222bc45583f3116506fe035869501da182c0df8075015a17c20dfc0ed069e01ac089860f0d2a182c211831b0c86189c2f886fd0c9905ce076806b0c1e1a541a78571018a13b46ad867f04960f8c0b985890e66249c19a831b03e60884361826882e7356c1f1824b0cfe13b42b8860f0d2a05cc19a830b0b1e163435386490d021e4c252417389da15c434a803702e621743828c7b02ea00a400b86d7070905d634a8c1308f61aac05c8627125d05ce6ad83e3049619fc27685710c1e1a540b9802907be303c63d8743070905ce20a87a30442304c23d8603063501ae1a7806b01da087415b81be80d705cc1a780ed02ea15ac261843d0482044c450811301fe0cf433282f901da00dc111822f0c2601ac4aa8209051509060b9817501da130c33282f9069e202c12087e119f6085417c880b067a24b461e879c848333ec10a866505f20cca0bac1730cca09ec0ba811311420be401b822f0d5e090213dc17305f2202c450834f19f60854627867b05f2202c19e87ff025105ce16988a101da05cc26182d31326093407c8429116e22ac20e88f2837f0c7c450417385a6228416980ed02261244126803701f203b4218842910f606fc13d8173038e23b218fc113092215d44d9831b0cf21964211893505290b4e01b80ed00620c7a120c86f1146226444d8883083a0b4c46b41bf90e2208445b88af1156055c20e8ada81e7331434740ed81da1dbc07687790f1603b415a81bf044603b41a7836d0cb203cc36e88a081e706fc11188a1037e088c076834f06da0bfc32c810b044208541c68367024a15dc28f875d01e601240fe8c6f068e07140a485910f22077e130824c837f0d3c29480ed869e36441a780ed182e088c450834f188603b20c2c2f9189e33ec33d8215044608840df405d80ba2292076c78b030a044c1a781df071603b445041df830a044c0ef82411142088c4e783e3108a19ec03b83ed013909060ef8185021e044c19c806911420d3c11188a904810ce645082230c1a244a0efc037030a044c07f810f06ae077c33282f9114232fc11189cf0cf20ce42ee809d12a90d5e01b818502260c7a19cc679119a177403b8954863f218445288a310ee21bc19c88a70c3a0e541b0427b90e20e544324185869e061417c880b063e0a7c13d43518a861b0218fc18505f2199419e834f19f60854627867b063e202c13d431f90160d3c1b78351013a06fa0c2c34f1b2206141a7831f053e22821a9c35711710a7e4c985070ad20a7c242431f8446202c18f86590ca6195c17f86790cea19ec2ee848307be11d44dd820d898e1a220c2c34f030a083413dcd91114108361a7844a830b00dc1a7836f06a209ec04e824b030a088c106880b079e0d4a0c2c89510e2208443288b3115e20bc0408184889b088c4e788450cf624da04ec8090f361f0c3d687d9013a1fca225c22306361cec18f44498146029c2aa43f188c609aa13dc829102a21d4435887904f621f21b8c8bd112e20c441288b104f621ca19dc6cd18c61a2a0e4c173038e072434642d58b260b52049c59b0082155c049849f014e149a145c6650cb6144421e8295121e00b2004ca1113f627640048906809b183c275839b05e60132103cd5b0cca1bb414586a70935038e298803704360ad419e84eb00d233bc19d880107e2261c0718206819f1a843878371019d111e6ad857109da183c332853519221bb41458ca9150e02ec30f81f3124e11ea222c4c70f510ebe22f800b04990e76012807b013e248c02684eb08290cd64e284b6847319941d68239066104be0978334837f12bc49d865b187a06fa199ca450bea121461e839c825319943fe893b073a04a45fb8333075e05ca220c557093d10f62f186ed0b1223e42b383ad0e6e1ea21acc651199626d20a7c53d022600dc03489a9029e028c33d8358808b01141a3443b832a1b1c1b9c0b504ee) (ReplayFast.packedGroup 6 0xa34424407384fa1a842dd85670ae619ec33b828d0d52186c0398d110e72244c2ec8a79115218446368c2f017d01ce10986a10d52065413e828d081e01cc26587b904ce1a9a0cac6a1076a16ea05fc03f0cae02fc0ca887f102e221444588ff10d901ce039883e84fb1a842dd85bd03e6099c33b82a504260b8462284cb0f7202ea13dc019108d09e625f891c84e300b418187b484d305f450e4263972a11fc50e421b867e086a0fec0191075045638d86ed0d2202ea055c4c708e9012e131807b0c1a1a8420c86430d72131c6c28da90bb211cc02580ab0ace156c0fe84b68157045405582171255098e30683ea84bf006442440cb8c8e11d43a984c7096500de2bb8d0d0f2e032c2858036849702cc13c4245884e32f432142418032215a117c22f086a113c4a7423f99ca1b1211dc8d90da6232a11cc4890f8908d62d4826b0155089e37b84bd044d08be5768443129908ae30f85aa840f307c3ed40e78026039a0cac37302e20652056c61317e5015650a8907086e284a027c04f00aa265203cca5f123210dc52e40418082081a012c0ad004a10b40028079100e1fb43e787a705362022091c1231011089e26485c0844715fc04442218ade14e44db87fd07f61472003c3cb000d087611f892a8087010c36b421b8a6a0bc41d089ed07aa18d2003c5090202001a104c5ff041108564d180fa841f055c428420d881e01fa104c2450eb612b20dcc1b9116a089c44642078aea110404240938dda199404942038ae2248423680ba83fb036406141e58ca211c20f1c2850419076e2c8862b1af503fe17280fe83970b9407240ff83de1d443e082870cd6240c1e340e587120d5407f40e381ca038c62b41bf8a0e227437c41bb8102119c51741a580d2035c27f41a38d2e24e20d0c56d0691065e2b487f8830b1a940f140cd80ee03320bacd5b0bd505ce30a87a082db1a5c492416792a216aa0adc62f13ae131c26686510fa5053e31d8502825f1d442b9847106f104b606b87e2825701dc03d856282530e3c42a41258f9a274208cc3fb081a2914181874112aa17d2089c6970d12334c6bc410f8d2e0e0c177410b82120692081c56902da1fba008c0110d4d03fe0f383d681f7195446389f081eb103401640ed8aee1ada071c97901c503960f7857307120682071c1ef0ae6039439740b18ca202c206fc699131d033e1888ca28157159c2b040a1911e0204416409d92aa24b203ec45f00f9024e2d384ef075a067203ec24d001632f403e824c811b130425f868e80df17b4217406b80860a62032c6990746257a019c22b0065017633583590d89015e06e84fc809b159c2c48697124e05142dd40498c1a1a5427283fe808b0e940b740318d3202d405b83a50fd50066018866300320bec1bf8971069e1fec0b3876d04be20e401585cd05d210ea01bc1a3008a1d7200cc03100321a4c03740198032013401b834f00620be41fa40378062141c5228586803300dc00c827c806f0064018804d006e03fc08780490cb20bf418688a114f21b3c33b87cd0bed01261a783f5006100de00c834f0896228200cc04d069e00c42b48507148a0234089899306de34342428019071a040c3b681db05aa06ec0fe89fd0826012435f812d0abe05242c881e5047618b41514019809a044c2428037069e0dbc6868a45011a0064018829f02b619e43938821117620bc1a988b310f621c443281d3077101361a78031009a0be44ce88a1009a0cf415a82f90be600641a78031022601946278cfb092a19e433d821502520a5404e404d809a09f4026803100d60134450803112860172026c34f02260dbc026838d02061db4249857704be0bfc1a386de809b0d3c089836f006e00c400c866f009a01dc03a809f01561b6c3cd87cb0152015a026c34f0032053c089804d11120dbc01b80310cde024c211837109f62fa4474409382260d3c2578019029e01341b780310cc600dc18c831b0cb619e433a867b0442028422481c9078603d420986070b2a12fc4d0404d80621c5c4a1809d011900660188019009a0ad402fcd590d360e9a026c019067a024c1a7803105f22674067804d092a188c02f8270819f00c400c834f05f200dc4ce887a809b00641a785f30062199c17c823d0d6a0cc401b8093060a082438d8239067a0ad40bb899d019e013404f879b0f5a1f0c40487f3101a33140ab826505a22af2026c5710d2e072c38684ef04c607cc2e285c102620132067c23d013a1c44050851107ce236a049c01900620be41a7899d0125006600c80311286228400c80311286024e3ff824a80af0bdc15440198062006402b806b8e2e228202bc34f0032044c1b74019806e00c4035805701260e3400c86b10c31015e34b871b0cc6015a049c09d0496228402ec09d0062198c1a7822314f2267436786790092037c30d805c811b00c4111899d079e1b3a035c66305663154311858f0dd20ec425484f31235015e2c4856708d62304368404d8b4e0c64654804d0c3e2a1a026c6791826169c3d18a8680631e2c02688a1188e00c2026c77f006300c408580ed006201342bc838d0e0e2284111861307f20c72026c0ed0062049408c85a30b0500c61a7806b0d2a00c44ad83450ca60bf40cb403180ae0d3c01882f90cca03b4035860f0d2a044c026856b0986200c33e8315011a03fc0878093073a)))) (q (q (ReplayFast.packedGroup 6 0x7a41354043805214aa01fc019006235642c4856708de1f1c309818d072216d4021803f073227342ee404380861d0c2ee403f9ab216242b387090816049410b86fe806307d4022803f0b1227b434b89270062144c34787a50746037406b80728063013c4938045013216242b38031014607dc00581b280e70d5419640318062011401f87a505d901b62c486ab0c5d00c649385891ab218f406e841f058600c2027c9270b121a5c0278287033a1a3c15f80dd025d013e1c489270cd6011401f85891ab21a5c1d287a50746125c06e8094808b00fc2c489ed01321a5c2b380b9014e02dc02289270976137c04684c105461ea2022c69703b602dc05c858913da02642b381ef0f5212ec26385bb0d1e0efc1e08143065900fe2c480990d2e159c027803f008a157c03684bb0ec101b601f8d5900e601b201fc04f0d2e0e1c2c489ed0132356407f823102be00fc1d1807b092e0b6c04ac13f0a49020e57c8af1086e254a03dc56703ca100a039c5670ef501b62b385890d2e026402780450abe0e1c23a802902de09ac05181850586041a022c6510a1e0114346404f870e162434b8567136a158c0a7850d17ea02aa01fc697050e023416d403d82f21a5c2b387f50c2e19f201cc27d0721007609488f48017059c66440058016001400e84f3124d007601c800b0ace0074306803b0b12157a01cc60d093200e201dc50707c100e60058567003a00143a985ab096d00be50a8b87009e2b945c68b4716be2dfc25881af0071006e411881d08ce2062008c2990329003e09f83430a29002e00585390a8a097a006c019107d002e306800b001a004403986a1002e193c00285bf002615bc007801d00361ce44a2814b02a60d0c157868c80370894005400d907a1762005c60d0016175c00e86a1002200142df856f00e610441ee811f0ae6025400780190426237c0a580eb107e20440d8800c8017004435080050b7e00742b7860d00e6244c007864f0b92171c2e98669048a002c441400f80e6004400e80050c1a1a8400785d90e72195c327803f197e15bc25a400f8022007400286a104a2091c01e8253043e348401d801b0cf616fc4778539026a1a8400880050c1a023c240864d09f2139c00e85b900e618c42cb88dd00da05e4007807b005e19cc03b8195085602ec2f384dd15ca2d7c0ec8b7880db01b404180a115be27fc0c08a5281430ac40ff80a1141227ac50d8a1713b203240d784b10f6614b438185e104dd020e411881d1032203c2338a1716920a0c5b0407b96962d9450e8d5f1a6e0ac4041401b8c1a1a84128864d09f2023c10f8481003a00ec1298d210c8a16e40028285003601ec0a680eb068203ac0908823103a206463c846706ee2b1c5a48b7b06be204a03dc073007a1a8430682510c9a00641298d210022001400d85bf0ade0a1410f801d0076091c08e88df07b2024412281951022237403d85e704de258c572407b959a09a4575401b8d421834128801b0c9901ce00880050b850046008802f0189004600e8767002216342c78d9f00e623d403d86a7008e048203dc01d0ece004403988f50c1a19cc6cf858f0d42106442581ab024101ce2c7860d0ce600bc6cf80050d4215cc3ea86d50b8a0094425401180e61a8430685a70c861334326801d0a6e364412789130b1e0042039c6a10c1a169c32682f30c8615f42c782a48097191c609401d800a13b4493857103461aac6ad860d0d4206d2002c01d0d4218342db864d02e6093c1288019000a036432186b90f7e16dc0f085430176132c130883e800b1a84306801d0b6e19342d885a902e6356c095824f000a01ec03a8077173e2e645ca8acd04c615343e8401d8f7e05cc30686a1003a16b43ca864d00ea01ec0028d5b049e1f641318b98803b1efc30686a900e613cc27385b307d60ad405f804b003a192c1658123062e0aa2091c1730d861efc090838b0f71048600287ad0f3620243ec81bb0fe5007630680730d520fac05f804b02e6007427387bf0d4219141dd8005049e048a05fc60d180101ce35080730c85012e354811f0c1a1a8433d85bb09e6139c15a804b03d207d405f8019011e0b9c24083910602030c075832e817f0784306867b0d4216ec27387bf017e191400c87b90d4d02fe3df867b0d4216ec0f08019017e1ee431240bf82e61efc350867b0b7618340258225011e006431e89a704ba04cc0908005017d04863df812080971a84025868c82430884424404b827207840f483c502e60c3c350867b0b7613cc354804b0c1a1944329864f0abe04842eb8061185e19140b8894706f6087c1c841738c1a1a840b985451a2105ce00c817303c207cc35082810afa16244ef82a58c3624cc6ad88090fb202243f942818d420a94346868919761ee438f417383c207cc0f485b70b5a16cc15284e70e8a1a843468689093a1ddc66a817300ea0a0215ac66107d61cc2154c7b903b90a060028280854b193c42242a39282038c097c651025d08b632a85d30a4500ae015801704590a7e0ee829b8b1216bc165819c85030a043d6429991ba11a44ac4205840a17620d6c2d7035a1c4a14ac41904a22112146c4cd01750a2e06b80dd04b90a162b9800284fb087c4fb864f100a0064100884884cf15dc00141958032216205fc3230f7901ce00c8073017e1a842dd86770c9a093c61240bf8d42) (q (ReplayFast.packedGroup 6 0x17c493860704721d8a014c01f001e1ccc008801700320024289862d0b121a5c36884610cc600c46ac8567028a150c0268147044e13bc35981c70ac612341cc8239072220fc0bd87f4803f003c00b80190012198c0df8848801f004400485130c5a162434b86d10e36198c0188d5902c60b1414f8d99001e19644da86bb0f0202ec192832b01ae0522007c0110012198c6ac871b053e3664162846100621624007801f0126123428a401f801e002416286630455003e00880090cc6356438d829f1b320b142c4816302f2144c31686970da211840188567038a158c0e387810176107c27784e30642022c06980d7044e318c00f840f049a08f400788dd07ee015403c82ad006a00bc0298b45086e25ca00fc0090b12144c3168d590d2e1b442b38563038e004438d84970cf2058c2af850d1395004600c80090b121a5c36884610cc600c46ac856701d2007c00881c50ac6157c0e3802b052e181c09f8131021200a2015c28902b21b3a008c00908c204ec4938399003e171c331801104e608aa008c00908c204ec493801f0d2e16242a18c150b8e1b44331865900220ca42fc401f803e159c2c480e900320024289862d0d2e1b44230871b0cc60acc0188d59027614e4493802b0ac6071c69380bb0c0e107c069816506d2056415082aa80570024230813b124e150c126813f027a356401885890d2e007c00b80190a2618b433182b30bc2165c60a8a2d0732004432c855d045611f427783fd0472069c0158179007a042425c81a103f608dc03383f711ba031c15681d70de208ca015c39104fe1fd4033805502fa033c49f401180320024289862d0b121a5c36884610cc600c46ac89b5038e181c277869d0021007e00485130b12118438d82b31ab2045400f813f0f920a2a014c21d036d007e2c4869700121b4438d85131ab2002e38f89268013002c00485450cd5002e00c800b1aea2122005c00b0012249c33585890d2e159c00f86ab09be00a432889b5086600ac34781c706d23462015c009124e007c2b3858909be0064335800b027a03a466a806d059214e409f803880530a6c31785ae803f002c2b3858901d2002449380290b5e130400f81b28053249c33585890ace19442af8019002300442d5401f8012162434b868d053616bc0e380cd0c5d004629c811c801700243358927027a00c42c486970ace002c328899b0abe26d435d84bb032210cc33e84750a86007c0b68011000a13fa00fc009124e159c2c486510abe12ec35d8d590d2e1a0c251816b02b5004600c80310b121a5c347816d010e0af4163851b00560962005c009124e159c2c480e9053616bc260800b136a1aec0668112801700242c486970d1a19ac2b380e900623564286800b038e059400886068017002449385af09820a6c2c4800b0225004609f8109026209c2005c5890d5606ca004cd590b121a5c2b38009001607b40c489b50ac6194414d81e3053d002e2b38589001203a401886970022002c06d805d0ca208d2005c0090032159c2c480e9026e1a5c359801f0ca2157c4da80290b76179409c845907521a3c005805b0cc200e60ac8256805304ec004401f801204ec36240178ace1f7a004c0090023178c47c85890d2e167c3768d590ace07a4222871e801300240088017002200246ac86270e3d005e0e08019006216242b385af0ca2157c4da801f076202e400f817503d20fc2008c019001235642c486970ace0674347800b0ca2189c314855f136a077400f826b0052126c23a40098012162434b856700220f240ce868f0ca2186c2af89b508ca0f942638c6f037a07cc02d80170b6e0e6401c803f01f20ebc27481a4807f133c191886709a221a201cc3990b6e0f940a083ae802f16241e486970d1e067432889b5037a159c2af805b18de119430d85bb002e093407c8039028a0c8a01cc19510ce21a443184ad0ebe181200bc6970b12159c2a185ba802307cc0048d590b121a5c2b380110a8e0b2c3258683099616ec1a8804d0286077a008c1c10012005c16383a90b5e19444da85670b12157c1f28641001235d40f4826b007205040084039805200e42db807d090e328201cc6970b76150c12680e700fd005e2b385890b5e19442af83e50062356434b892f0176080c4ab899b0c421dcc2a18143041a0932005c0d90b121a5c2b3819d0d1e194415f855f098e005a004c0310b121a5c2b380050012036401c8da1070234ec34782bf01b2001401885890d2e159c0f481e10e6e002a01cc18301e5002e2b1855f0f521944346854106d23682004c0310b121a5c2b38009038a08fc2b1855f0b6e06f432886590a1a1a3430383b306d225ec05685450a8605140a1803f0dc217543c7825a801300c42c486970ace00242d7868f0ca2193c4da800b00721164026832c807f062c441403983d2006434b80b9075209ac014847500721f1a005c1e903821a5c0a185bb08b20e641d482730015002600284c7001218ba00bcd590b12030c2a384d91369002600281a9098e1a5c2b3829b0596194432989b500121b54038826b005209f423a4009898e3564052829b0ca226d4637858908360f94327865305920b2c00281a90d2e159c01f84750dca00a400b8097009e16ec022816504da010c02681430182062c00489c1102d013e0148651136a00146ac85890d2e1c94021826d008b) (ReplayFast.packedGroup 6 0x292c0f88a1f0022014c2ac869903ea0df43aa865312120b041aa86eb000a10845f6806f0172164402a82771966071433b801504b601a41f44011873e07c40f381f5143e1a64008865312120b0438a8171004e108413b4011873e292c1be8699031e1a2c16c802e800b0d540028a1f0df500161aa82df0e41000e1c086150d2a00444fb86570c9e213c02180030d1a0eac07782dd0062034c24740038702001400140118d2a0072001c3750b29000600c88490c1a00044b786008003000c003802100221a5430680050032245c3f1809f002e141c4b08001090a10340098955040a00b200bc0030c1a1a543268007000a1f8c06b86450c520084103868d002e21142e5832703a9005e00280030c1a1a543268007040e1f8c06b80a3013e191430d802100860cdc48b842500760044488808f139a1ff400d865b0ba603ec0198017000208b433d802506862202012c0190c0e00f4616885102aa13d4423401b86060c1c303400380421a543068005122e010c001896f080207341d9845d0d2a18f406e868b0d12073c15e8279148a1652001c60d0042000c01c801b148a000200dc0030072183400380210086245c015847500760484000c9170202172c2eb80010bb1000e34a860d000e0014010804300ae190c31189170076154c0018117020a00944aa88450002175a001c01b0c1a001c0158003033500ae03580d11a9e177a001c0050042001c01d860d0086245c23a869500ae1ae400d8003005600e413380410496154c0c98177016205241488295081a00d2020c5770a0e159425084850326035408c88fc8073006400880070076183448b8021008611d400d802b0d2a00e42b4850712c21594242801307220dac20686e3013900e634a860d000e0014010804300ae190c01d891708ea109400d80030056186c01980070c1a245c010804308ea001402b80470d2a190c35c803904c20724128829501aa177c2e58c3b061203d2015c0750081006e34a860d000e0014010804300ae190c311803b002200ac05485530049000e3068695000a0084021801104aa000c015824f00c209240548655121a1e5a001c60d122e1a54003803b00c6091400280210086015c321861b000601fc24280328007001c01d860d0042010c34a840d0036145c001824f108a172c24082f31a9e1b9c01a8041948a0102021c6950c4e25fc65d403592aa0bcc00380110d2a001400c805713be1a9c01a80fd0721010603b819b0241006e12780070c1a245c68684790076052c34a8063048a211432a819504921e5c02380eb0242006c4aa817f024e189c353403b80421a5442d403592aa0c2449940218cc619740ca864f131a1a543068633122e175c2ec824507de008436580350c8a190c1278064806b198c32e8683000a065430d80330c4e18c400c805f099e335419b8851006a2244456878d0e7a355201ac033108e1074421808902221fdc27a854d0b022db45d3804315e500ce02281fc8043193c30689170d2a17642eb8633002200645228961139a004e081802080231a5400884070802004c32780330c1a17640028251025a0a52019c0130cca198c2f74013802200ec203860d01be0fec2008695000a0104009856912c2065c40187d7006a1c040b482e30066009c32287e30c9a174c31480d704360752009c04b073e012c1d283a1000a019c02089490c1a1a5400982f50c9a035c2f740138d2a02ec49980130c85012e34a801108020014203868d040e2642020c0770de628ca01dc3fb0802101c30680050caa196401d850b0bb2013c51989cc806b1a5430685fb077a032a019c40707f6065c2b485f5100603c437387008023183406f80110ad21f5c24285070bee191c003879e802326e43138841000a183403384ab00da037c0388091146600441d083a50f4a13dc01989910f0e035c2ef85d70caa00d4291867b0f3100d6628803500a100ce4cb8504802301c430680df0d2a1a34025801100660104042401180e21a5400287190d1a183403384ab1372189c03680df132218f41038011079a177c2eb853b006a08b2038c64f1b5101b648486530a7d019e05a80b9074618a43b84065848618f414c405f8062094412782608087010c0d640498c1a1674339815c8023183427284f7009200443d286990cf615ec1e9898d0c9e1c62008c60d09ca13dc6d289e7130219c42cc8929002208a202ec0191862214202dc65d040101562c88a310d1d014e34c806503b602ea027c18f05720df41ba404d908620440408826806b087c18988471086204442887e9006a136a022c87f110a222c11188868037006c3d9890b0871010e021816100321ec2021c0190f6d00fe2f48009074a038a01ec81910ea074c44940398682006c40b8819103e134c5c94035841e20d2018c695083100be0e1828c80570eec48240298032217a011c019001d00863a08390803f15cc36a4017845e020a009c0b70025001e0118006802702e420140118026130417583870d9200840cc82a6801f30c4429400b9b022ac2004c00f002e00c400f80110012144c2c486970da21c6c3318d590ace00a400587bb17ea1fd438f805f124e181c0e38563091a0d02005c01f0012144c31685890d2e1b4438d8d590ace00ac35984ef001500ae00780190062007c2c4869700121b44289871b0cc635642b383910e3e))) (q (ReplayFast.packedGroup 5 0x26c46488cf11a204ec22d84fa8013001400c8031002200243ab8749109a15fc558827a801300440068005001200c426b825f003220dc426857f0b42074c40886d90481004612f800d0032009c01d88570802002a006c005001200c426b825f0b2e006400084fb0f7220dc4268043001e009c0088465182a00343ab80e104ea074c2be8811003a00ac14888f10a5a0f7c42b88d3081a31bc10a8054801b135c396874711ee23c41f7800d004a04f4461401184be001400c800306ba0024018884d001e009c01d8043106e1ee4010803f0afa00f40aa82750eae1d6442b871d0e7e23542978397106601140128015032a10fc08d400f8086135c37a827a800b0014004c001005100160028023048200644218697003e09ec017801b0032000c30e88ff1021001600c8005001e006441b801b04f6210c233800306ba1fa44138697000202f441986650dda0cec42488e10012010402780110f56021a002c0050045004630d861d00b21a2a002c003003209ec00d805304ca210c002836510210016001835d0059000e0018019102200d402d80190072043c4244003800a00e4001859702f2000400c882710be20dc026803305a2074c008823a8007001400c803902f20004413885f106e1ee4026800f05a21a5c42b88490432004c00180470356239a001c0010032232c00180dd198a023427f4005800a00d2016c69706aa00b201cc039006901460dc805080b700e405940598cc6065202bc0170afe1d243ab85a080ab1994181865a8067003c019885e80a70064413405180860a4a01cc0190071010626380408027217c0098842809f1314020402180760082025c40110ad0126200828e801b10dc0064045883a0032021c533001901062a58476807f159402e403d8b26017201dc56900b900e642b802f1092000442f827b0c2a0e04290884d001e08240a8800c801714f428e40098cca09fc3f4827b10be210c004800f09ae0904005805d0a0e082c4be84fb11c5002e42f860908ce1da43b2874d0eea153c31b857d05a227b441b40098cca002402e860900161dac2be872b033a27b41c983b7106d00ce26b88428023000402c80191022013441b81d3008e004428089f2800701344674001806600040018038800330c40008240807330c4120400198620002019c69500b609040198000806b006441a40338032012442b40318032210a017c717032900b60f5803e8057058c02e40278a0e0172012c48500b900862af805c803b02bc02e400586aa001200dc00900b9005e0078811106a1544426401587f61034181401389aa0032008c0d903f10036618800c800b1bec1088c53073e) (q (ReplayFast.packedGroup 3 0x902000c25f00322134004869900160e242bb80df03ce04340768001004a042c14e80e48003002c0048699000a000c1ae8001039615dc086838903ce067c0aa8597006e14f4028400b801a00ec0138001003200142cb80330012215c6d2804d0136233c27d80490015003600681d10032204400080050b2e210c42f800300121a641ae800f002e055c29e874b0e9e215c35686ef0e460d8c1c980110cee19ec49883d3059e18e2008c019102200246818da501ee01340c3400d800200142cb80190066000c1ae80570032001401d8027001a14c4021804b0a390036013803b0002006400285970066002442b8da5009a) (ReplayFast.packedGroup 0 0x60d6c00040039b22000612f8001000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20799 : (runProg 6 (evenMask 217) (s20799,get4 s20799 0) p20799).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 43] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 23] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6601 := (m.poolC false [33, 34] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6645 := (m.poolC false [34, 51] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h76 h84 h107 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u58 (R u57 Z2933 57) 58)
  have u49 := (R u58 (R u57 Z2935 57) 58)
  have u41 := (R u58 (R u57 Z2936 57) 58)
  have u25 := (R u58 (R u57 Z2937 57) 58)
  have u122 := (R u58 Z2965 58)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u60 := (R u62 (R u58 (R u57 Z2966 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2970 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2971 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2972 57) 58) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s20799 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4696 u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z840 65),Z6973,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1752,(R (R (R Z2692 u20 20) u50 50) u60 60)⟩,⟨⟨Z267,(R (R Z5666 u42 42) u50 50),Z267,Z267⟩,⟨Z1077,(R Z7168 u116 116),Z1077,Z1077⟩,Z1931,(R u127 Z3254 127)⟩,⟨⟨(R u76 Z470 76),Z6718,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 Z1274 121),Z7503,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2080,Z3503⟩,⟨⟨Z663,(R Z6827 u116 116),Z663,Z663⟩,⟨(R u126 Z1535 126),(R Z7743 u28 28),(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2412,Z3868⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5045 u50 50) u60 60),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z904 84),Z7009,(R u84 Z904 84),(R u84 Z904 84)⟩,Z1791,(R Z2850 u63 63)⟩,⟨⟨(R u71 Z319 71),(R (R (R Z5777 u42 42) u50 50) u60 60),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1123,Z7265,Z1123,Z1123⟩,Z1972,(R u126 Z3304 126)⟩,⟨⟨(R Z515 u12 12),Z6743,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1341,(R (R Z7595 u28 28) u116 116),Z1341,Z1341⟩,(R Z2186 u122 122),Z3595⟩,⟨⟨Z702,Z6849,Z702,Z702⟩,⟨(R u127 Z1586 127),(R (R Z7768 u28 28) u116 116),(R u127 Z1586 127),(R u127 Z1586 127)⟩,(R (R Z2478 u46 46) u64 64),Z4200⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5370 u26 26),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z969,(R Z7066 u116 116),Z969,Z969⟩,Z1827,Z2924⟩,⟨⟨(R u7 Z337 7),(R u58 Z6001 58),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1167 71),Z7337,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u71 Z2013 71),Z3375⟩,⟨⟨(R u76 Z589 76),Z6770,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1427,Z7637,Z1427,Z1427⟩,Z2285,Z3675⟩,⟨⟨(R u71 Z739 71),Z6875,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1640,Z7812,Z1640,Z1640⟩,Z2504,(R Z4408 u117 117)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z5471 u42 42) u60 60),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1025,(R Z7133 u28 28),Z1025,Z1025⟩,(R Z1869 u116 116),(R u121 Z3048 121)⟩,⟨⟨(R u1 Z398 1),(R u58 Z6469 58),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1215 84),Z7427,(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z2059,Z3428⟩,⟨⟨Z631,(R Z6804 u116 116),Z631,Z631⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),(R Z7691 u28 28),(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩,(R Z2344 u125 125),Z3800⟩,⟨⟨(R u76 Z791 76),Z6923,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u65 Z1694 65),(R Z7844 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2613,(R (R Z4584 u42 42) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4716 u60 60) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),(R Z6982 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1756,(R (R Z2743 u54 54) u61 61)⟩,⟨⟨Z271,(R (R Z5696 u50 50) u60 60),Z271,Z271⟩,⟨(R (R Z1098 u30 30) u54 54),Z7181,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,Z1952,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨(R u76 Z477 76),Z6722,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 Z1280 121),Z7547,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u121 Z2117 121),Z3519⟩,⟨⟨Z679,Z6832,Z679,Z679⟩,⟨(R u126 Z1542 126),(R Z7749 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u127 Z2430 127),Z3947⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5245 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z909,Z7019,Z909,Z909⟩,(R Z1815 u107 107),(R u127 Z2860 127)⟩,⟨⟨(R u71 Z324 71),(R (R Z5794 u60 60) u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1127,Z7275,Z1127,Z1127⟩,Z1976,Z3321⟩,⟨⟨(R u76 Z522 76),Z6747,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1378,Z7612,Z1378,Z1378⟩,Z2196,Z3614⟩,⟨⟨(R u7 Z707 7),Z6856,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u127 Z1594 127),Z7777,(R u127 Z1594 127),(R u127 Z1594 127)⟩,Z2487,Z4234⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5380 u26 26) u42 42) u60 60),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1001 84),Z7075,(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z1831,Z2928⟩,⟨⟨(R u7 Z342 7),(R u58 Z6041 58),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1174 71),(R Z7357 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u71 Z2021 71),Z3384⟩,⟨⟨(R u76 Z593 76),Z6782,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u84 Z1431 84),(R Z7646 u28 28),(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R Z2289 u107 107),Z3735⟩,⟨⟨(R u71 Z746 71),Z6880,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1649,Z7819,Z1649,Z1649⟩,(R u121 Z2541 121),(R Z4462 u60 60)⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),(R Z5506 u60 60),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨Z1041,Z7145,Z1041,Z1041⟩,Z1893,(R (R Z3118 u116 116) u122 122)⟩,⟨⟨(R u65 Z422 65),(R u58 (R Z6549 u28 28) 58),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1222,(R Z7450 u28 28),Z1222,Z1222⟩,Z2067,Z3446⟩,⟨⟨Z638,Z6809,Z638,Z638⟩,⟨Z1476,Z7699,Z1476,Z1476⟩,(R u126 Z2380 126),Z3808⟩,⟨⟨(R u76 Z797 76),Z6928,(R u76 Z797 76),(R u76 Z797 76)⟩,(R u65 Z1701 65),Z2632,(R Z4610 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4950 u26 26) u60 60),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z864,(R Z6992 u28 28),Z864,Z864⟩,Z1760,(R u126 Z2813 126)⟩,⟨⟨Z293,(R (R Z5723 u60 60) u107 107),Z293,Z293⟩,⟨Z1104,Z7231,Z1104,Z1104⟩,Z1957,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u76 Z481 76),Z6731,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1326,(R Z7562 u116 116),Z1326,Z1326⟩,(R Z2131 u107 107),Z3534⟩,⟨⟨Z684,(R Z6839 u28 28),Z684,Z684⟩,⟨Z1547,(R Z7753 u28 28),Z1547,Z1547⟩,(R u127 Z2441 127),(R Z4082 u42 42)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5310 u60 60),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z938 u20 20),(R Z7032 u116 116),(R Z938 u20 20),(R Z938 u20 20)⟩,Z1819,Z2878⟩,⟨⟨(R u71 Z328 71),(R Z5835 u60 60),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1141 7),Z7298,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u7 Z1992 7),Z3351⟩,⟨⟨(R u76 Z576 76),Z6755,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1389,(R Z7616 u116 116),Z1389,Z1389⟩,Z2242,Z3644⟩,⟨⟨(R u7 Z716 7),Z6864,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1600,Z7797,Z1600,Z1600⟩,Z2493,(R (R Z4275 u26 26) u42 42)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5395 u26 26) u60 60),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1008 84),(R Z7105 u116 116),(R u84 Z1008 84),(R u84 Z1008 84)⟩,Z1835,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z363 71),(R u58 Z6085 58),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1197,Z7370,Z1197,Z1197⟩,Z2035,Z3390⟩,⟨⟨(R u76 Z597 76),Z6789,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u84 Z1435 84),Z7663,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R (R (R Z2318 u41 41) u46 46) u61 61),Z3754⟩,⟨⟨Z758,Z6892,Z758,Z758⟩,⟨Z1655,(R Z7825 u116 116),Z1655,Z1655⟩,(R Z2556 u117 117),Z4524⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5575 u50 50) u60 60),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1051,Z7153,Z1051,Z1051⟩,Z1908,(R u126 Z3201 126)⟩,⟨⟨(R u65 Z430 65),(R u58 Z6633 58),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1226 84),(R Z7466 u116 116),(R u84 Z1226 84),(R u84 Z1226 84)⟩,Z2072,Z3469⟩,⟨⟨Z647,Z6818,Z647,Z647⟩,⟨Z1487,Z7714,Z1487,Z1487⟩,(R u126 Z2388 126),Z3825⟩,⟨⟨(R u76 Z801 76),Z6939,(R u76 Z801 76),(R u76 Z801 76)⟩,Z1739,Z2659,(R Z4626 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5010 u60 60),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z897,(R Z6996 u28 28),Z897,Z897⟩,Z1764,(R Z2821 u117 117)⟩,⟨⟨Z297,(R (R (R Z5759 u42 42) u60 60) u107 107),Z297,Z297⟩,⟨Z1114,(R Z7250 u28 28),Z1114,Z1114⟩,Z1965,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨Z485,(R Z6738 u28 28),Z485,Z485⟩,⟨(R Z1337 u122 122),Z7577,(R Z1337 u122 122),(R Z1337 u122 122)⟩,Z2177,Z3550⟩,⟨⟨Z693,(R Z6843 u28 28),Z693,Z693⟩,⟨Z1556,(R (R Z7761 u28 28) u116 116),Z1556,Z1556⟩,Z2461,(R Z4114 u60 60)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5352 u26 26),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z948 84),Z7059,(R u84 Z948 84),(R u84 Z948 84)⟩,Z1823,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨(R u71 Z332 71),(R (R (R Z5858 u50 50) u60 60) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1158 71),Z7313,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u7 Z1997 7),Z3357⟩,⟨⟨(R u76 Z584 76),Z6764,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1421,(R Z7628 u116 116),Z1421,Z1421⟩,(R u76 Z2281 76),Z3663⟩,⟨⟨(R u7 Z723 7),Z6868,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z7801 u116 116),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,Z2500,(R (R Z4308 u26 26) u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5410 u26 26) u60 60),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u84 Z1019 84) u116 116),Z7121,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,Z1845,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z368 71),(R u58 Z6305 58),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1209 84),Z7380,(R u84 Z1209 84),(R u84 Z1209 84)⟩,Z2047,Z3422⟩,⟨⟨Z620,Z6795,Z620,Z620⟩,⟨(R u76 Z1439 76),Z7672,(R u76 Z1439 76),(R u76 Z1439 76)⟩,Z2334,Z3760⟩,⟨⟨Z782,(R Z6907 u28 28),Z782,Z782⟩,⟨(R u1 Z1666 1),(R Z7830 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2608 u116 116) u122 122),(R Z4548 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5630 u60 60),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1073 u117 117),Z7157,(R Z1073 u117 117),(R Z1073 u117 117)⟩,(R Z1922 u117 117),(R u126 Z3208 126)⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z6713,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u121 Z1265 121),(R Z7472 u116 116),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2076,Z3489⟩,⟨⟨Z652,Z6823,Z652,Z652⟩,⟨(R Z1498 u125 125),(R Z7734 u28 28),(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u126 Z2394 126),Z3830⟩,⟨⟨Z808,(R Z6957 u116 116),Z808,Z808⟩,Z1744,(R Z2663 u116 116),(R Z4666 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4698,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z843 65),Z6975,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1753,Z2735⟩,⟨⟨Z268,(R (R Z5670 u42 42) u60 60),Z268,Z268⟩,⟨Z1079,(R Z7170 u116 116),Z1079,Z1079⟩,(R (R Z1945 u46 46) u54 54),(R u127 Z3255 127)⟩,⟨⟨Z472,Z6719,Z472,Z472⟩,⟨(R u121 Z1276 121),(R Z7510 u116 116),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2081,Z3505⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z6828,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 Z1536 126),(R Z7744 u28 28),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R Z2426 u63 63),Z3875⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5052 u60 60) u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z905 84),Z7016,(R u84 Z905 84),(R u84 Z905 84)⟩,Z1794,(R u127 Z2856 127)⟩,⟨⟨(R u71 Z320 71),(R (R Z5781 u42 42) u60 60),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1124,Z7268,Z1124,Z1124⟩,Z1973,(R u126 Z3305 126)⟩,⟨⟨(R Z518 u12 12),Z6744,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1358,(R Z7596 u28 28),Z1358,Z1358⟩,(R Z2187 u122 122),Z3596⟩,⟨⟨Z703,Z6850,Z703,Z703⟩,⟨(R u127 Z1588 127),Z7769,(R u127 Z1588 127),(R u127 Z1588 127)⟩,(R (R Z2480 u46 46) u64 64),Z4204⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5371 u26 26) u60 60),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z997 84),(R Z7072 u28 28),(R u84 Z997 84),(R u84 Z997 84)⟩,Z1828,(R Z2925 u116 116)⟩,⟨⟨(R u7 Z338 7),(R u58 Z6009 58),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1169 71),Z7344,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u71 Z2016 71),Z3376⟩,⟨⟨(R u76 Z590 76),Z6772,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z7641 u116 116),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,(R u76 Z2286 76),Z3679⟩,⟨⟨(R u71 Z740 71),(R Z6876 u116 116),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1643,(R Z7813 u116 116),Z1643,Z1643⟩,Z2505,(R Z4416 u60 60)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5479 u60 60) u107 107),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1028,(R (R Z7135 u28 28) u116 116),Z1028,Z1028⟩,(R Z1870 u116 116),(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R u65 Z415 65),(R u58 Z6473 58),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1217,(R Z7445 u28 28),Z1217,Z1217⟩,Z2061,Z3430⟩,⟨⟨Z632,Z6806,Z632,Z632⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),(R Z7692 u28 28),(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩,(R Z2345 u125 125),Z3801⟩,⟨⟨Z794,Z6924,Z794,Z794⟩,⟨(R u65 Z1695 65),(R Z7846 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2619,(R Z4590 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4722 u60 60),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z854 65),Z6983,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1757,(R (R (R Z2744 u49 49) u54 54) u61 61)⟩,⟨⟨Z287,(R (R Z5703 u60 60) u117 117),Z287,Z287⟩,⟨(R (R Z1100 u30 30) u54 54),Z7185,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,Z1953,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨(R u76 Z478 76),Z6724,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1320,Z7548,Z1320,Z1320⟩,(R u121 Z2119 121),Z3521⟩,⟨⟨Z680,Z6833,Z680,Z680⟩,⟨(R u126 Z1544 126),(R Z7750 u28 28),(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2431,Z3955⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5256 u60 60),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z910,(R Z7020 u116 116),Z910,Z910⟩,(R Z1816 u107 107),(R u127 Z2868 127)⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5805 u50 50) u60 60) u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1128,(R Z7276 u116 116),Z1128,Z1128⟩,(R u7 Z1981 7),Z3326⟩,⟨⟨(R u76 Z525 76),Z6752,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1379,Z7613,Z1379,Z1379⟩,Z2198,Z3619⟩,⟨⟨(R u7 Z710 7),Z6858,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u127 Z1595 127),Z7778,(R u127 Z1595 127),(R u127 Z1595 127)⟩,Z2488,Z4236⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5387 u26 26) u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1002 84),Z7078,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z1832,(R Z2929 u116 116)⟩,⟨⟨(R u7 Z344 7),(R u58 Z6057 58),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1175 71),(R Z7359 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u71 Z2022 71),Z3385⟩,⟨⟨(R u76 Z594 76),(R Z6783 u28 28),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u76 Z1432 76),(R (R Z7650 u28 28) u116 116),(R u76 Z1432 76),(R u76 Z1432 76)⟩,Z2295,Z3738⟩,⟨⟨(R u71 Z748 71),(R Z6881 u116 116),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1650,(R Z7821 u116 116),Z1650,Z1650⟩,(R u121 Z2542 121),(R Z4464 u60 60)⟩⟩,⟨⟨⟨Z194,(R Z5519 u60 60),Z194,Z194⟩,⟨Z1044,Z7148,Z1044,Z1044⟩,Z1898,(R (R Z3119 u116 116) u122 122)⟩,⟨⟨(R u65 Z424 65),(R u58 (R Z6553 u28 28) 58),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1223,(R (R Z7451 u28 28) u116 116),Z1223,Z1223⟩,Z2068,Z3451⟩,⟨⟨Z641,Z6811,Z641,Z641⟩,⟨Z1479,Z7708,Z1479,Z1479⟩,(R u126 Z2382 126),Z3809⟩,⟨⟨Z798,(R Z6936 u28 28),Z798,Z798⟩,(R u65 Z1703 65),(R (R Z2634 u49 49) u59 59),(R (R Z4614 u60 60) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4977 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z887 u20 20) u50 50),(R Z6993 u28 28),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,Z1761,(R u126 Z2815 126)⟩,⟨⟨Z294,(R Z5736 u60 60),Z294,Z294⟩,⟨Z1105,Z7239,Z1105,Z1105⟩,Z1961,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨(R u76 Z482 76),Z6732,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1328,(R Z7568 u28 28),Z1328,Z1328⟩,Z2164,Z3545⟩,⟨⟨Z686,(R Z6840 u28 28),Z686,Z686⟩,⟨Z1553,(R Z7754 u28 28),Z1553,Z1553⟩,(R u127 Z2443 127),(R Z4086 u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5325 u26 26) u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z940 u20 20),Z7046,(R Z940 u20 20),(R Z940 u20 20)⟩,Z1820,Z2885⟩,⟨⟨(R u71 Z329 71),(R (R Z5841 u50 50) u60 60),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1145 7),Z7299,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u7 Z1993 7),Z3352⟩,⟨⟨(R u76 Z577 76),Z6757,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1390,Z7617,Z1390,Z1390⟩,Z2247,Z3645⟩,⟨⟨(R u7 Z719 7),Z6865,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1606,Z7798,Z1606,Z1606⟩,Z2495,(R Z4294 u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5401 u26 26) u60 60),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1010 84),(R Z7108 u28 28),(R u84 Z1010 84),(R u84 Z1010 84)⟩,Z1836,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z364 71),(R u58 Z6213 58),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1198,Z7373,Z1198,Z1198⟩,Z2041,Z3413⟩,⟨⟨(R u76 Z598 76),(R Z6791 u116 116),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u76 Z1436 76),Z7667,(R u76 Z1436 76),(R u76 Z1436 76)⟩,(R (R Z2319 u46 46) u61 61),Z3756⟩,⟨⟨Z774,Z6894,Z774,Z774⟩,⟨Z1656,Z7827,Z1656,Z1656⟩,Z2596,Z4534⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5584 u60 60),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1054,Z7154,Z1054,Z1054⟩,Z1919,(R u126 Z3202 126)⟩,⟨⟨(R u65 Z431 65),(R (R u58 Z6645 58) u116 116),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1227 84),Z7468,(R u84 Z1227 84),(R u84 Z1227 84)⟩,Z2073,Z3470⟩,⟨⟨Z649,(R Z6819 u28 28),Z649,Z649⟩,⟨(R Z1495 u125 125),Z7715,(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R u126 Z2390 126),Z3826⟩,⟨⟨(R u76 Z802 76),Z6941,(R u76 Z802 76),(R u76 Z802 76)⟩,Z1740,(R Z2660 u116 116),(R Z4644 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5019 u42 42) u60 60),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z899,(R Z6998 u28 28),Z899,Z899⟩,Z1770,Z2825⟩,⟨⟨Z298,(R (R Z5766 u42 42) u60 60),Z298,Z298⟩,⟨Z1116,(R Z7252 u28 28),Z1116,Z1116⟩,Z1966,(R u126 Z3301 126)⟩,⟨⟨Z486,Z6740,Z486,Z486⟩,⟨(R Z1338 u122 122),Z7582,(R Z1338 u122 122),(R Z1338 u122 122)⟩,Z2180,Z3589⟩,⟨⟨Z699,(R Z6844 u28 28),Z699,Z699⟩,⟨Z1574,(R Z7763 u28 28),Z1574,Z1574⟩,Z2463,(R Z4116 u60 60)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5354 u26 26) u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z950 84),Z7060,(R u84 Z950 84),(R u84 Z950 84)⟩,Z1824,Z2912⟩,⟨⟨(R u71 Z333 71),(R (R Z5860 u50 50) u60 60),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1161 71),Z7325,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u71 Z2007 71),Z3359⟩,⟨⟨(R u76 Z585 76),Z6767,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u84 Z1422 84),(R Z7633 u28 28),(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2282,Z3670⟩,⟨⟨(R u7 Z725 7),Z6870,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1633,Z7802,Z1633,Z1633⟩,Z2501,Z4352⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5412 u26 26) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z7126 u116 116),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,Z1855,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z369 71),(R u58 Z6321 58),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1210,(R Z7381 u116 116),Z1210,Z1210⟩,Z2048,Z3424⟩,⟨⟨Z621,(R Z6796 u28 28),Z621,Z621⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z7683 u116 116),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,Z2336,Z3763⟩,⟨⟨(R u76 Z785 76),Z6910,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u1 Z1672 1),(R Z7832 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2610 u116 116) u122 122),(R (R Z4554 u42 42) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5641 u50 50) u60 60),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1074 u117 117),(R Z7161 u116 116),(R Z1074 u117 117),(R Z1074 u117 117)⟩,(R Z1923 u117 117),(R u126 Z3209 126)⟩,⟨⟨(R (R Z462 u12 12) u42 42),Z6715,(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨(R u121 Z1268 121),(R Z7484 u116 116),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2077,Z3498⟩,⟨⟨Z653,Z6824,Z653,Z653⟩,⟨(R Z1499 u125 125),(R Z7735 u28 28),(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2396,Z3854⟩,⟨⟨Z811,(R Z6961 u28 28),Z811,Z811⟩,Z1746,(R Z2664 u116 116),(R Z4668 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4702 u60 60),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z845 65),Z6976,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1754,(R (R (R Z2740 u49 49) u54 54) u61 61)⟩,⟨⟨Z269,(R Z5685 u60 60),Z269,Z269⟩,⟨Z1082,(R Z7172 u116 116),Z1082,Z1082⟩,(R (R Z1950 u46 46) u54 54),(R u127 Z3256 127)⟩,⟨⟨Z473,Z6720,Z473,Z473⟩,⟨(R u121 Z1277 121),Z7513,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2082,Z3506⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z6829 u28 28),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u126 Z1539 126),(R (R Z7746 u28 28) u116 116),(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R Z2427 u63 63),Z3881⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5054 u60 60),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z906 84),Z7017,(R u84 Z906 84),(R u84 Z906 84)⟩,(R Z1813 u107 107),Z2858⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5784 u42 42) u60 60) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1125,Z7273,Z1125,Z1125⟩,Z1974,(R u126 Z3306 126)⟩,⟨⟨Z519,Z6745,Z519,Z519⟩,⟨Z1368,Z7605,Z1368,Z1368⟩,(R Z2188 u122 122),Z3611⟩,⟨⟨Z704,Z6852,Z704,Z704⟩,⟨(R u127 Z1589 127),Z7772,(R u127 Z1589 127),(R u127 Z1589 127)⟩,Z2482,(R Z4218 u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5376 u26 26) u42 42) u50 50),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z998 84),Z7073,(R u84 Z998 84),(R u84 Z998 84)⟩,Z1829,(R Z2926 u116 116)⟩,⟨⟨(R u7 Z339 7),(R u58 Z6029 58),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1171 71),(R Z7355 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u71 Z2018 71),Z3378⟩,⟨⟨(R u76 Z591 76),Z6775,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u84 Z1429 84),(R Z7644 u28 28),(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u76 Z2287 76),Z3689⟩,⟨⟨(R u71 Z742 71),Z6878,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1644,Z7814,Z1644,Z1644⟩,Z2506,Z4450⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z5497 u50 50) u60 60),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1032,Z7138,Z1032,Z1032⟩,Z1871,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R u65 Z418 65),(R u58 Z6497 58),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1219 84),(R Z7446 u28 28),(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2062,Z3441⟩,⟨⟨Z635,Z6807,Z635,Z635⟩,⟨(R (R (R Z1472 u25 25) u30 30) u61 61),(R (R Z7695 u28 28) u116 116),(R (R (R Z1472 u25 25) u30 30) u61 61),(R (R (R Z1472 u25 25) u30 30) u61 61)⟩,(R Z2346 u125 125),Z3803⟩,⟨⟨(R u76 Z795 76),Z6925,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u65 Z1698 65),(R Z7849 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2620,(R Z4594 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4724 u60 60),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z856 65),Z6985,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1758,(R u126 Z2809 126)⟩,⟨⟨Z289,(R Z5705 u60 60),Z289,Z289⟩,⟨(R (R Z1101 u30 30) u54 54),Z7208,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,Z1954,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨(R u76 Z479 76),Z6727,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1322,Z7549,Z1322,Z1322⟩,(R u121 Z2126 121),Z3524⟩,⟨⟨Z681,Z6835,Z681,Z681⟩,⟨(R u126 Z1545 126),(R Z7751 u28 28),(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u127 Z2435 127),Z3963⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5275 u42 42) u60 60),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z915,Z7021,Z915,Z915⟩,(R Z1817 u107 107),(R u127 Z2869 127)⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5812 u60 60) u107 107) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1135 7),(R Z7288 u116 116),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u7 Z1986 7),Z3335⟩,⟨⟨(R Z545 u107 107),Z6753,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1384,Z7614,Z1384,Z1384⟩,Z2207,Z3620⟩,⟨⟨(R u7 Z713 7),Z6859,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u127 Z1597 127),(R Z7780 u116 116),(R u127 Z1597 127),(R u127 Z1597 127)⟩,Z2489,(R Z4248 u60 60)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5388 u26 26) u60 60) u107 107),Z88,Z88⟩,⟨(R u84 Z1004 84),(R Z7080 u116 116),(R u84 Z1004 84),(R u84 Z1004 84)⟩,Z1833,(R Z2930 u116 116)⟩,⟨⟨(R u71 Z361 71),(R u58 Z6073 58),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1177,(R (R Z7360 u28 28) u116 116),Z1177,Z1177⟩,(R u71 Z2023 71),Z3386⟩,⟨⟨(R u76 Z595 76),Z6785,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1433,Z7653,Z1433,Z1433⟩,Z2310,Z3739⟩,⟨⟨(R u71 Z749 71),(R Z6883 u116 116),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1653,Z7822,Z1653,Z1653⟩,(R u121 Z2547 121),(R Z4506 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5530 u60 60),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1046,(R Z7150 u116 116),Z1046,Z1046⟩,Z1899,(R Z3120 u122 122)⟩,⟨⟨(R u65 Z427 65),(R (R u58 Z6593 58) u116 116),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1224,Z7461,Z1224,Z1224⟩,Z2070,Z3455⟩,⟨⟨Z644,Z6814,Z644,Z644⟩,⟨Z1481,Z7712,Z1481,Z1481⟩,(R u126 Z2384 126),Z3823⟩,⟨⟨Z799,Z6937,Z799,Z799⟩,(R u65 Z1704 65),Z2655,(R (R Z4616 u60 60) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4989 u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z892 84),(R Z6994 u28 28),(R u84 Z892 84),(R u84 Z892 84)⟩,Z1762,(R u126 Z2816 126)⟩,⟨⟨Z295,(R (R Z5741 u50 50) u60 60),Z295,Z295⟩,⟨Z1107,Z7241,Z1107,Z1107⟩,Z1962,(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨Z483,Z6733,Z483,Z483⟩,⟨Z1331,Z7571,Z1331,Z1331⟩,Z2171,Z3546⟩,⟨⟨Z689,(R Z6841 u28 28),Z689,Z689⟩,⟨Z1554,(R (R Z7757 u28 28) u116 116),Z1554,Z1554⟩,(R Z2449 u107 107),Z4094⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5338 u26 26) u60 60),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z945 84),(R Z7051 u116 116),(R u84 Z945 84),(R u84 Z945 84)⟩,Z1821,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨(R u71 Z330 71),(R Z5850 u60 60),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1146 7),Z7300,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u7 Z1995 7),Z3353⟩,⟨⟨(R u76 Z581 76),Z6760,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1391,(R Z7621 u116 116),Z1391,Z1391⟩,Z2279,Z3647⟩,⟨⟨(R u7 Z720 7),Z6866,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1614,Z7799,Z1614,Z1614⟩,Z2497,(R (R Z4306 u26 26) u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5404 u26 26) u50 50) u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1013 84),(R Z7116 u116 116),(R u84 Z1013 84),(R u84 Z1013 84)⟩,Z1837,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z366 71),(R u58 Z6245 58),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1205 u20 20),Z7377,(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2042,Z3415⟩,⟨⟨Z599,Z6793,Z599,Z599⟩,⟨(R u84 (R u76 Z1437 76) 84),Z7668,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,(R (R (R Z2320 u41 41) u46 46) u61 61),Z3757⟩,⟨⟨(R Z779 u12 12),Z6897,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1657,(R Z7828 u116 116),Z1657,Z1657⟩,Z2605,Z4542⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5606 u60 60),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1070,Z7155,Z1070,Z1070⟩,(R Z1920 u117 117),(R u126 Z3203 126)⟩,⟨⟨Z436,(R u58 Z6661 58),Z436,Z436⟩,⟨Z1228,Z7470,Z1228,Z1228⟩,Z2074,Z3471⟩,⟨⟨Z650,Z6820,Z650,Z650⟩,⟨(R Z1496 u125 125),(R Z7716 u116 116),(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R u126 Z2391 126),Z3827⟩,⟨⟨(R u76 Z803 76),Z6942,(R u76 Z803 76),(R u76 Z803 76)⟩,Z1741,(R Z2661 u116 116),Z4654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5034 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z901 84),(R (R Z6999 u28 28) u116 116),(R u84 Z901 84),(R u84 Z901 84)⟩,Z1773,Z2826⟩,⟨⟨(R u7 Z317 7),(R (R Z5772 u42 42) u60 60),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1118,(R (R Z7255 u28 28) u116 116),Z1118,Z1118⟩,Z1968,(R u126 Z3302 126)⟩,⟨⟨Z491,Z6741,Z491,Z491⟩,⟨(R Z1339 u122 122),(R Z7588 u28 28),(R Z1339 u122 122),(R Z1339 u122 122)⟩,(R Z2183 u122 122),Z3591⟩,⟨⟨Z700,(R Z6845 u28 28),Z700,Z700⟩,⟨Z1580,(R (R Z7764 u28 28) u116 116),Z1580,Z1580⟩,Z2472,Z4194⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5360 u26 26),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z952 84),Z7061,(R u84 Z952 84),(R u84 Z952 84)⟩,Z1825,Z2914⟩,⟨⟨(R u7 Z335 7),(R (R Z5869 u60 60) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1163 71),Z7332,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u71 Z2010 71),Z3372⟩,⟨⟨(R u76 Z587 76),Z6768,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u76 Z1423 76),Z7634,(R u76 Z1423 76),(R u76 Z1423 76)⟩,(R u76 Z2283 76),Z3671⟩,⟨⟨(R u71 Z733 71),(R Z6872 u116 116),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1634,Z7808,Z1634,Z1634⟩,Z2502,(R Z4364 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5413 u26 26) u60 60) u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z7129 u28 28),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,(R Z1867 u116 116),(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨(R u71 Z370 71),(R u58 (R Z6409 u28 28) 58),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1212,(R Z7393 u116 116),Z1212,Z1212⟩,Z2053,Z3425⟩,⟨⟨Z626,Z6799,Z626,Z626⟩,⟨Z1447,(R Z7689 u28 28),Z1447,Z1447⟩,Z2339,Z3784⟩,⟨⟨Z788,Z6920,Z788,Z788⟩,⟨(R u65 Z1689 65),(R Z7838 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2611 u122 122),(R Z4558 u42 42)⟩⟩,⟨⟨⟨Z247,(R (R Z5648 u60 60) u117 117),Z247,Z247⟩,⟨(R Z1075 u117 117),Z7163,(R Z1075 u117 117),(R Z1075 u117 117)⟩,Z1924,(R u126 (R (R Z3210 u122 122) u125 125) 126)⟩,⟨⟨(R u76 Z467 76),Z6716,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 Z1270 121),Z7494,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2078,Z3500⟩,⟨⟨Z654,Z6825,Z654,Z654⟩,⟨(R u126 Z1530 126),(R (R Z7739 u28 28) u116 116),(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2401,Z3861⟩,⟨⟨(R u1 Z814 1),Z6964,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1749,Z2665,(R (R Z4686 u50 50) u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4704 u60 60),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z847 65),(R Z6980 u116 116),(R u65 Z847 65),(R u65 Z847 65)⟩,Z1755,(R (R (R Z2741 u49 49) u54 54) u61 61)⟩,⟨⟨Z270,(R Z5691 u60 60),Z270,Z270⟩,⟨Z1088,Z7179,Z1088,Z1088⟩,Z1951,(R u127 Z3257 127)⟩,⟨⟨Z476,(R Z6721 u28 28),Z476,Z476⟩,⟨(R u121 Z1279 121),(R Z7520 u116 116),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u121 Z2115 121),Z3517⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z6830,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 Z1541 126),(R Z7748 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2429,(R Z3939 u107 107)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5206 u26 26) u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z908,Z7018,Z908,Z908⟩,Z1814,(R u127 Z2859 127)⟩,⟨⟨(R u71 Z322 71),(R (R Z5786 u42 42) u60 60),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1126,Z7274,Z1126,Z1126⟩,Z1975,Z3319⟩,⟨⟨(R u76 Z520 76),(R Z6746 u116 116),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1372,Z7608,Z1372,Z1372⟩,Z2194,Z3613⟩,⟨⟨Z705,(R Z6854 u116 116),Z705,Z705⟩,⟨(R u127 Z1592 127),Z7776,(R u127 Z1592 127),(R u127 Z1592 127)⟩,Z2485,Z4226⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5378 u26 26) u42 42) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z999 84),Z7074,(R u84 Z999 84),(R u84 Z999 84)⟩,Z1830,(R Z2927 u116 116)⟩,⟨⟨(R u7 Z340 7),(R u58 Z6037 58),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1172 71),(R Z7356 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u71 Z2019 71),Z3382⟩,⟨⟨(R u76 Z592 76),(R Z6777 u116 116),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u76 Z1430 76),(R Z7645 u28 28),(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R u76 Z2288 76),Z3719⟩,⟨⟨(R u71 Z745 71),(R Z6879 u116 116),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1646,(R Z7815 u116 116),Z1646,Z1646⟩,(R u121 Z2535 121),Z4452⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R (R Z5504 u60 60) u117 117),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1038,(R Z7143 u116 116),Z1038,Z1038⟩,Z1879,(R u121 Z3059 121)⟩,⟨⟨(R u65 Z421 65),(R u58 Z6513 58),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1221 84),(R Z7448 u28 28),(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2064,Z3445⟩,⟨⟨Z637,(R Z6808 u28 28),Z637,Z637⟩,⟨Z1475,Z7698,Z1475,Z1475⟩,(R u126 Z2377 126),Z3806⟩,⟨⟨(R u76 Z796 76),Z6927,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u65 Z1700 65),(R Z7851 u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2623,(R Z4602 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4935 u60 60),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z859,(R Z6990 u116 116),Z859,Z859⟩,Z1759,(R u126 Z2812 126)⟩,⟨⟨Z292,(R (R Z5715 u42 42) u60 60),Z292,Z292⟩,⟨Z1103,Z7220,Z1103,Z1103⟩,Z1955,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨(R u76 Z480 76),(R Z6729 u116 116),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1325,(R Z7550 u116 116),Z1325,Z1325⟩,(R u121 Z2128 121),Z3527⟩,⟨⟨Z683,(R Z6837 u116 116),Z683,Z683⟩,⟨(R u126 Z1546 126),(R (R Z7752 u28 28) u116 116),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u127 Z2437 127),(R Z3966 u60 60)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5301 u50 50) u60 60),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z928,(R Z7025 u116 116),Z928,Z928⟩,Z1818,(R Z2874 u117 117)⟩,⟨⟨(R u71 Z327 71),(R (R Z5826 u50 50) u60 60),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1137 7),(R Z7297 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u7 Z1990 7),Z3341⟩,⟨⟨(R u76 Z574 76),(R Z6754 u28 28),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1388,Z7615,Z1388,Z1388⟩,(R (R Z2210 u41 41) u59 59),Z3642⟩,⟨⟨(R u7 Z714 7),(R Z6861 u116 116),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u127 Z1598 127),(R Z7792 u116 116),(R u127 Z1598 127),(R u127 Z1598 127)⟩,Z2491,(R (R Z4274 u26 26) u42 42)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5394 u26 26),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1007 84),Z7100,(R u84 Z1007 84),(R u84 Z1007 84)⟩,Z1834,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z362 71),(R u58 Z6081 58),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1182,Z7367,Z1182,Z1182⟩,Z2030,Z3388⟩,⟨⟨(R u76 Z596 76),Z6786,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z7654,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,(R (R (R Z2316 u41 41) u46 46) u61 61),Z3741⟩,⟨⟨(R u71 Z751 71),(R Z6891 u28 28),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1654,Z7823,Z1654,Z1654⟩,(R u121 Z2548 121),(R Z4508 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5549 u42 42) u60 60),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1049,Z7152,Z1049,Z1049⟩,Z1902,(R (R Z3123 u116 116) u122 122)⟩,⟨⟨(R u65 Z428 65),(R u58 Z6601 58),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1225 84),Z7464,(R u84 Z1225 84),(R u84 Z1225 84)⟩,Z2071,Z3458⟩,⟨⟨Z646,(R Z6816 u116 116),Z646,Z646⟩,⟨Z1485,Z7713,Z1485,Z1485⟩,(R u126 Z2386 126),Z3824⟩,⟨⟨Z800,Z6938,Z800,Z800⟩,Z1712,Z2658,Z4622⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5000 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z894 84),(R Z6995 u28 28),(R u84 Z894 84),(R u84 Z894 84)⟩,Z1763,(R u126 Z2818 126)⟩,⟨⟨Z296,(R Z5750 u60 60),Z296,Z296⟩,⟨Z1110,Z7242,Z1110,Z1110⟩,Z1963,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨Z484,Z6735,Z484,Z484⟩,⟨(R Z1336 u122 122),Z7572,(R Z1336 u122 122),(R Z1336 u122 122)⟩,Z2173,Z3548⟩,⟨⟨Z692,(R Z6842 u28 28),Z692,Z692⟩,⟨Z1555,(R Z7759 u28 28),Z1555,Z1555⟩,Z2454,Z4102⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5350 u26 26) u60 60),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z947 84),(R Z7058 u28 28),(R u84 Z947 84),(R u84 Z947 84)⟩,Z1822,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨(R u71 Z331 71),(R (R Z5855 u50 50) u60 60),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1148 7),Z7303,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u7 Z1996 7),Z3355⟩,⟨⟨(R u76 Z583 76),(R Z6762 u116 116),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1392,Z7622,Z1392,Z1392⟩,Z2280,Z3649⟩,⟨⟨(R u7 Z722 7),(R Z6867 u116 116),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7800,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2498,(R (R Z4307 u26 26) u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z5406 u26 26) u50 50) u60 60),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1017 84),(R Z7118 u28 28),(R u84 Z1017 84),(R u84 Z1017 84)⟩,Z1838,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z367 71),(R u58 Z6265 58),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1207 u20 20),Z7378,(R Z1207 u20 20),(R Z1207 u20 20)⟩,Z2044,Z3417⟩,⟨⟨Z609,Z6794,Z609,Z609⟩,⟨(R u84 Z1438 84),(R Z7671 u116 116),(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2330,Z3759⟩,⟨⟨(R Z780 u12 12),(R Z6899 u116 116),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1658,Z7829,Z1658,Z1658⟩,(R (R Z2607 u116 116) u122 122),(R Z4546 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5615 u42 42) u60 60),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1072 u117 117),(R Z7156 u116 116),(R Z1072 u117 117),(R Z1072 u117 117)⟩,(R Z1921 u117 117),(R u126 Z3207 126)⟩,⟨⟨Z440,(R u58 Z6673 58),Z440,Z440⟩,⟨Z1232,Z7471,Z1232,Z1232⟩,Z2075,Z3472⟩,⟨⟨Z651,Z6822,Z651,Z651⟩,⟨(R Z1497 u125 125),(R Z7728 u116 116),(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u126 Z2393 126),Z3829⟩,⟨⟨Z804,Z6950,Z804,Z804⟩,Z1743,(R Z2662 u116 116),(R Z4665 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5040 u60 60),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z903 84),Z7002,(R u84 Z903 84),(R u84 Z903 84)⟩,Z1788,Z2848⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5775 u42 42) u50 50) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1119,Z7262,Z1119,Z1119⟩,Z1971,(R u126 Z3303 126)⟩,⟨⟨(R Z514 u12 12),Z6742,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1340 u122 122),(R Z7590 u28 28),(R Z1340 u122 122),(R Z1340 u122 122)⟩,(R Z2185 u122 122),Z3594⟩,⟨⟨Z701,(R (R Z6846 u28 28) u116 116),Z701,Z701⟩,⟨(R u127 Z1583 127),(R (R Z7766 u28 28) u116 116),(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R (R Z2475 u46 46) u64 64),Z4196⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5361 u26 26) u60 60),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z958,Z7064,Z958,Z958⟩,Z1826,Z2920⟩,⟨⟨(R u7 Z336 7),(R u58 Z5977 58),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1165 71),Z7336,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u71 Z2012 71),Z3373⟩,⟨⟨(R u76 Z588 76),(R Z6769 u28 28),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u84 Z1425 84),Z7636,(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u76 Z2284 76),Z3672⟩,⟨⟨(R u71 Z736 71),Z6874,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1638,(R Z7810 u116 116),Z1638,Z1638⟩,Z2503,Z4404⟩⟩,⟨⟨⟨Z141,(R (R Z5415 u26 26) u60 60),Z141,Z141⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z7130 u28 28),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,(R Z1868 u116 116),(R u121 Z3046 121)⟩,⟨⟨(R u1 Z389 1),(R u58 Z6449 58),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1213 84),(R Z7424 u28 28),(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z2058,Z3427⟩,⟨⟨Z629,Z6802,Z629,Z629⟩,⟨Z1461,(R Z7690 u28 28),Z1461,Z1461⟩,(R Z2342 u125 125),Z3786⟩,⟨⟨(R u76 Z790 76),(R Z6922 u28 28),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u65 Z1692 65),(R Z7842 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2612 u116 116) u122 122),(R (R Z4582 u42 42) u60 60)⟩⟩,⟨⟨⟨Z265,(R Z5661 u60 60),Z265,Z265⟩,⟨Z1076,(R Z7165 u116 116),Z1076,Z1076⟩,Z1928,(R u127 Z3247 127)⟩,⟨⟨(R u76 Z469 76),Z6717,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u121 Z1271 121),(R Z7502 u28 28),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2079,Z3501⟩,⟨⟨Z657,Z6826,Z657,Z657⟩,⟨(R u126 Z1533 126),(R Z7741 u28 28),(R u126 Z1533 126),(R u126 Z1533 126)⟩,Z2402,Z3866⟩,⟨⟨(R u1 Z823 1),(R Z6972 u28 28),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1750,Z2672,(R (R Z4688 u50 50) u60 60)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20799 ok20799)
