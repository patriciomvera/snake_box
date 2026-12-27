import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s14937 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7674521155976508391444) (lf 155653) (lf 155653)) (lf 130303739125901) (lf 15772442795) (lf 1026940573351444524)) (node (node (lf 112711552868493) (lf 7231916398394055458848) (lf 112711552868493) (lf 112711552868493)) (lf 1532063) (lf 3244301) (lf 1026926274868215872)) (node (lf 7822230218758660702340) (lf 44535388872717) (lf 3285391) (lf 1103490769752735756)) (node (lf 10625612834976808763408) (lf 118761350283414) (lf 119859250921496) (lf 6494001586253917896712))) (node (node (node (lf 1597579) (lf 7674593213570546450452) (lf 1597579) (lf 1597579)) (lf 11879686289) (lf 15772475599) (lf 1053954475070947380)) (node (node (lf 927828394321723526) (lf 7305793448880598712356) (lf 927828394321723526) (lf 927828394321723526)) (lf 15235326147) (lf 3244321) (lf 128657088217160)) (node (lf 48929945329673) (lf 1062963875027648652) (lf 3383707) (lf 114362363281476)) (node (lf 11476983971) (lf 120410684874907) (lf 1080992563630833688) (lf 882806691161735176))) (node (node (node (lf 11074117765) (lf 828750302432985110) (lf 11074117765) (lf 11074117765)) (lf 20669964308) (lf 1859795) (lf 864791188845625398)) (node (node (lf 11879587985) (lf 891813892698193962) (lf 11879587985) (lf 11879587985)) (lf 1026937276964839618) (lf 3391797) (lf 9150611993433217990732)) (node (lf 6862900449933387776138) (lf 12396716465226540220432) (lf 810733703893778460) (lf 6124985639985762959368)) (node (lf 125906229436549) (lf 15504007331) (lf 128653330022428) (lf 5903624713299868942348))) (node (node (node (lf 9739988966106397196292) (lf 7453376400973216923670) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 12953526455) (lf 1999084) (lf 128656552181836)) (node (node (lf 46732801155093) (lf 909835988728627270) (lf 46732801155093) (lf 46732801155093)) (lf 44535120437257) (lf 3457353) (lf 1080992568731107428)) (node (lf 86321998758028) (lf 14698569875) (lf 119860995645524) (lf 828747002958528520)) (node (lf 10994466657705893576714) (lf 15504007367) (lf 102266124697644) (lf 891813890684928012)))) (node (node (node (node (lf 548883) (lf 6493974571253223391252) (lf 548883) (lf 548883)) (lf 1062946280693907620) (lf 15906726093) (lf 1053967668673806380)) (node (node (lf 7526974222789667537028) (lf 936849888300892192) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 21475369008) (lf 3244303) (lf 1053954475876253760)) (node (lf 10256524826167014998022) (lf 130306155323595) (lf 3482023) (lf 114359142055956)) (node (lf 12953329823) (lf 66526426865737) (lf 1053947876122034200) (lf 7674593206973476683784))) (node (node (node (lf 7158066364012550996100) (lf 7453277320681902964756) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1080969475564863632) (lf 1974385) (lf 1053958873117524020)) (node (node (lf 5435957261) (lf 891802892481642532) (lf 5435957261) (lf 5435957261)) (lf 14161633475) (lf 3309861) (lf 131956025983048)) (node (lf 101715631349911) (lf 5302214727) (lf 15704580107) (lf 5460866824533992112136)) (node (lf 1351717) (lf 120410617757850) (lf 9150359765465805717532) (lf 101164197330952))) (node (node (node (lf 13221798021) (lf 7231871356900223533078) (lf 13221798021) (lf 13221798021)) (lf 1098979476296319140) (lf 2040053) (lf 954868686601748544)) (node (node (lf 1812127763) (lf 891813893100847152) (lf 1812127763) (lf 1812127763)) (lf 1026937276964839556) (lf 3359031) (lf 1080983771564343380)) (node (lf 1286173) (lf 14027432081) (lf 128654941151284) (lf 7305577260705321746440)) (node (lf 10847144907794593103878) (lf 1876069) (lf 8412670146501176623132) (lf 7305577262904345001996))) (node (node (node (lf 352267) (lf 936831192174034966) (lf 352267) (lf 352267)) (lf 16711622837) (lf 3350935) (lf 128657089052756)) (node (node (lf 99516339626131) (lf 7674737355146901635140) (lf 99516339626131) (lf 99516339626131)) (lf 12101460473106039078920) (lf 3342673) (lf 81372987424776)) (node (lf 2080595991) (lf 186922882998292) (lf 128658162376804) (lf 6493974564656153624584)) (node (lf 129205167022243) (lf 1892581) (lf 128655344107564) (lf 882782499087351820)))) (node (node (node (node (lf 1204357) (lf 6125057704176870785044) (lf 1204357) (lf 1204357)) (lf 3288719403) (lf 16175177901) (lf 119859251150900)) (node (node (lf 81605370723245044590002182) (lf 7453376406470775062560) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 12953526433) (lf 3293461) (lf 128657491755072)) (node (lf 12282159251) (lf 130306155323589) (lf 3424633) (lf 107762877497376)) (node (lf 12953329821) (lf 1777877) (lf 8412670144302153367576) (lf 7231889363602151653384))) (node (node (node (lf 4630585349) (lf 7305793440084505690132) (lf 4630585349) (lf 4630585349)) (lf 12148170899) (lf 1974509) (lf 128657491656756)) (node (node (lf 3288604689) (lf 936849888703545382) (lf 3288604689) (lf 3288604689)) (lf 55530505183301) (lf 3260711) (lf 131957099724872)) (node (lf 119309428072601) (lf 14027448519) (lf 819738704125280280) (lf 6493884492663606050824)) (node (lf 12148056227) (lf 14497218720) (lf 1053941279320604700) (lf 882780300064096264))) (node (node (node (lf 319495) (lf 7969786155846221561878) (lf 319495) (lf 319495)) (lf 1098979476296204436) (lf 2039929) (lf 116560715481160)) (node (node (lf 14161191059) (lf 882802290296651824) (lf 14161191059) (lf 14161191059)) (lf 15503777987) (lf 3408193) (lf 1080992567657365588)) (node (lf 18143888187405) (lf 1745107) (lf 128655746490432) (lf 6051207670890045292552)) (node (lf 1035927981061849222) (lf 195719848296484) (lf 128657491460124) (lf 7305586270103599759372))) (node (node (node (lf 1400971) (lf 7305703371390492999706) (lf 1400971) (lf 1400971)) (lf 9150449853405433594008) (lf 3178761) (lf 131956026589296)) (node (node (lf 99516071190661) (lf 7674755370644922777670) (lf 99516071190661) (lf 99516071190661)) (lf 129207314784459) (lf 3318163) (lf 1103478674856214536)) (node (lf 1319071) (lf 117112149942421) (lf 981879286967664664) (lf 7453205256490795139080)) (node (lf 8633913990596238000266) (lf 2040037) (lf 119858310742060) (lf 891789698342109196)))) (node (node (node (node (lf 1335431) (lf 7674584206371291693076) (lf 1335431) (lf 1335431)) (lf 62126769446957) (lf 8855504637150434525356) (lf 119858847612980)) (node (node (lf 1302667) (lf 7305676355290286866468) (lf 1302667) (lf 1302667)) (lf 5033746499) (lf 3326231) (lf 119860458258504)) (node (lf 13745439023113) (lf 1062963875027697860) (lf 3539321) (lf 1103489672657010736)) (node (lf 7084274890716363292816) (lf 1777817) (lf 128657491427352) (lf 7231916385199915925512))) (node (node (node (lf 4630814725) (lf 7674737328758622568468) (lf 4630814725) (lf 4630814725)) (lf 12550824083) (lf 132507057660081) (lf 8855464075059188760628)) (node (node (lf 10805715085) (lf 7674737338654227218470) (lf 10805715085) (lf 10805715085)) (lf 125908377182403) (lf 3244331) (lf 1053958874728136780)) (node (lf 102814874558611) (lf 1695943) (lf 1026904286984699928) (lf 7674476113383164837896)) (node (lf 12148056197) (lf 15369789635) (lf 119859250954268) (lf 891787499318853640))) (node (node (node (lf 1368199) (lf 972878684648833046) (lf 1368199) (lf 1368199)) (lf 12282388631) (lf 25233924184) (lf 131953878499400)) (node (node (lf 14161240211) (lf 891820490707484740) (lf 14161240211) (lf 14161240211)) (lf 40136939708425) (lf 3547567) (lf 1117018066544164964)) (node (lf 86322065875085) (lf 1794259) (lf 125353386082376) (lf 7231799291609604079624)) (node (lf 1351817) (lf 15369543845) (lf 1117021360918298652) (lf 7305649320498383061004))) (node (node (node (lf 81000833945388945089052676) (lf 7674737332057157451802) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 1581243) (lf 3293449) (lf 136355146842232)) (node (node (lf 117110136283269) (lf 936859779476357194) (lf 117110136283269) (lf 117110136283269)) (lf 8634058124478226456714) (lf 3424613) (lf 1103490769484300296)) (node (lf 1318945) (lf 1098995421161226388) (lf 8412526029114077249560) (lf 6493992579054663139336)) (node (lf 24741897609229) (lf 15906726059) (lf 981901278542725164) (lf 6493929535256949604372))))) (node (node (node (node (node (lf 155659) (lf 7305604288900155785236) (lf 155659) (lf 155659)) (lf 97318390243469) (lf 1062978719843958954) (lf 128657491591212)) (node (node (lf 112711552835717) (lf 7305703374689027883040) (lf 112711552835717) (lf 112711552835717)) (lf 1499295) (lf 3293453) (lf 128655745941568)) (node (lf 7822230220957683957892) (lf 1495237412451287052) (lf 3408241) (lf 134702523645972)) (node (lf 10625612834976674545680) (lf 14497136790) (lf 7527136356769936703512) (lf 828753600028393480))) (node (node (node (lf 1335443) (lf 6494019607249497178132) (lf 1335443) (lf 1335443)) (lf 16174686381) (lf 1925327) (lf 8855355988668131672116)) (node (node (lf 1140957193) (lf 882795693226885156) (lf 1140957193) (lf 1140957193)) (lf 13624729795) (lf 3277089) (lf 1117009263874179144)) (node (lf 88520954929301) (lf 5436465227) (lf 83571943604235) (lf 134703328510020)) (node (lf 12013887651) (lf 14698561738) (lf 981879287236100124) (lf 891813890416492552))) (node (node (node (lf 13221601413) (lf 7231844335302459260950) (lf 13221601413) (lf 13221601413)) (lf 169328347742228) (lf 1859763) (lf 128655074852918)) (node (node (lf 14027071633) (lf 7305793452179133595690) (lf 14027071633) (lf 14027071633)) (lf 954875284410613892) (lf 3473717) (lf 1117021364139524172)) (node (lf 8043492070650799079562) (lf 14027448525) (lf 954848891969896476) (lf 6493920521460625080328)) (node (lf 8412526040113556504708) (lf 15772442819) (lf 981896879422406684) (lf 6124985642184786214924))) (node (node (node (lf 684626317392527492) (lf 7674737329858134196246) (lf 684626317392527492) (lf 684626317392527492)) (lf 16711622839) (lf 3162371) (lf 1080976073238118476)) (node (node (lf 46732801187861) (lf 936857586492899398) (lf 46732801187861) (lf 46732801187861)) (lf 48933166948361) (lf 3391821) (lf 1117021365750136932)) (node (lf 87971467526284) (lf 1744981) (lf 1026937272333533268) (lf 7305604282303086018568)) (node (lf 10994466657705893576714) (lf 1892551) (lf 918836590108311596) (lf 936849886958714892)))) (node (node (node (node (lf 77978150488493595035746308) (lf 828750302298767380) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1062946280693907596) (lf 15906726061) (lf 1117021361992040492)) (node (node (lf 7527046280383705464964) (lf 101165807943712) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 21475368992) (lf 3293455) (lf 981901279884902464)) (node (lf 10256632915856673923078) (lf 114912724082829) (lf 3252619) (lf 118757188632596)) (node (lf 10805813401) (lf 48933972287513) (lf 128653061586968) (lf 747672311242735624))) (node (node (node (lf 872488965) (lf 7674638249566820237332) (lf 872488965) (lf 872488965)) (lf 12282405043) (lf 24696987728) (lf 8855392017465150701620)) (node (node (lf 2214731785) (lf 936838888755429412) (lf 2214731785) (lf 2214731785)) (lf 15235375299) (lf 3162407) (lf 136354072559688)) (node (lf 88520954912905) (lf 6375989323) (lf 702645113813434392) (lf 5534653800828964536328)) (node (lf 55528894341157) (lf 192420910841886) (lf 7527082315773431414812) (lf 7305793433487435923464))) (node (node (node (lf 1105927) (lf 7305658333195195957270) (lf 1105927) (lf 1105927)) (lf 1098979476296319124) (lf 2007269) (lf 119859653853248)) (node (node (lf 10134659219) (lf 936849889374634032) (lf 10134659219) (lf 10134659219)) (lf 56630151028807) (lf 3424567) (lf 1117012568583372884)) (node (lf 18143888236565) (lf 132505178579089) (lf 128654941184052) (lf 7453151213295266594824)) (node (lf 10847144912193109417990) (lf 23891583044) (lf 1053958871506911260) (lf 7453151215494289850380))) (node (node (node (lf 614411) (lf 7305631313796454940698) (lf 614411) (lf 614411)) (lf 12953526425) (lf 3449251) (lf 1080980471284629588)) (node (node (lf 117110136283283) (lf 7969885260326791331908) (lf 117110136283283) (lf 117110136283283)) (lf 1663051) (lf 3391829) (lf 1103464381204840456)) (node (lf 6375596055) (lf 186922681532436) (lf 8412417942723020161048) (lf 828750301493461000)) (node (lf 837764100167843978) (lf 1974503) (lf 1116994973712973868) (lf 7453376395475658784780)))) (node (node (node (node (lf 1335429) (lf 6272631656766815633428) (lf 1335429) (lf 1335429)) (lf 3288719399) (lf 15906676941) (lf 7527136372163099492404)) (node (node (lf 1187975) (lf 891800693458386976) (lf 1187975) (lf 1187975)) (lf 12953460897) (lf 3162391) (lf 1117012567241195584)) (node (lf 6715326495144419672198) (lf 114912724033677) (lf 3449251) (lf 108862389141536)) (node (lf 10805780625) (lf 16711885013) (lf 1053958871238475800) (lf 7305676339897124077576))) (node (node (node (lf 1409392645) (lf 7674728321559367811092) (lf 1409392645) (lf 1409392645)) (lf 12282388643) (lf 1974481) (lf 1080983769416859700)) (node (node (lf 5436088337) (lf 7305793449980110340134) (lf 5436088337) (lf 5436088337)) (lf 55531042054213) (lf 3309863) (lf 136355146301512)) (node (lf 1269787) (lf 1712335) (lf 864774700399067160) (lf 828739306377019400)) (node (lf 125906229436579) (lf 1769632) (lf 9150395794262824747036) (lf 7453376393276635529224))) (node (node (node (lf 581639) (lf 882806692101259286) (lf 581639) (lf 581639)) (lf 1499191) (lf 25233924184) (lf 14631256136)) (node (node (lf 10403111059) (lf 7453376415266868084784) (lf 10403111059) (lf 10403111059)) (lf 1035941177349128326) (lf 3440961) (lf 1117021364676395092)) (node (lf 1279039888305635348) (lf 14698586323) (lf 112159246352456) (lf 6124994647185017716744)) (node (lf 12416589989) (lf 15369789637) (lf 1117012564825276444) (lf 7305604284502109274124))) (node (node (node (lf 1663115) (lf 891813891624452122) (lf 1663115) (lf 1663115)) (lf 12550824091) (lf 3211529) (lf 136354073100408)) (node (node (lf 117110136316053) (lf 909835982688829510) (lf 117110136316053) (lf 117110136316053)) (lf 129207314768067) (lf 3342687) (lf 134702523547656)) (node (lf 10671579287) (lf 119311307415701) (lf 1053936881005592600) (lf 7674566185375712411656)) (node (lf 1053944578863022218) (lf 2040049) (lf 128654403764268) (lf 5903633724897170210836)))) (node (node (node (node (lf 1597575) (lf 6494001592850987663380) (lf 1597575) (lf 1597575)) (lf 11215908654132681342992) (lf 1974507) (lf 128654940635188)) (node (node (lf 1302663) (lf 7305703376888051138596) (lf 1302663) (lf 1302663)) (lf 13356277955) (lf 3391773) (lf 128656551280712)) (node (lf 48929945346069) (lf 936861435992506508) (lf 3187075) (lf 134703463465030)) (node (lf 2617548835) (lf 16711884953) (lf 1080983767537811480) (lf 7305703361494888349704))) (node (node (node (lf 9463472261) (lf 7969885233938512265236) (lf 9463472261) (lf 9463472261)) (lf 6863008549520194945170) (lf 16174948529) (lf 1080992565509881908)) (node (node (lf 11879456909) (lf 7969885243834116915238) (lf 11879456909) (lf 11879456909)) (lf 125908377247941) (lf 3309867) (lf 9150539935839179931724)) (node (lf 120407060603027) (lf 1712209) (lf 128653062103064) (lf 630578720930889736)) (node (lf 15369412773) (lf 15369789603) (lf 128655343976476) (lf 909801897828368392))) (node (node (node (lf 1630343) (lf 7305793441184017317910) (lf 1630343) (lf 1630343)) (lf 828762948696850582) (lf 16711884985) (lf 136351925076040)) (node (node (lf 1220629) (lf 936856486981271620) (lf 1220629) (lf 1220629)) (lf 48933703852103) (lf 3162439) (lf 131957100593264)) (node (lf 88521223348365) (lf 1728707) (lf 954875280248963148) (lf 7305586267904576503816)) (node (lf 1515697) (lf 9003074083391570215076) (lf 981883686356418604) (lf 7305658327697637818380))) (node (node (node (lf 81000834017446539126980612) (lf 7231871362397781671968) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 1581239) (lf 3326217) (lf 918839882200711232)) (node (lf 6641530511650192507012) (lf 8634058124478159274122) (lf 3457381) (lf 134699301978120)) (node (lf 35736342749213) (lf 1098997070629994644) (lf 1053941279052169240) (lf 7231862342004387381256)) (node (lf 26941055082509) (lf 130307900334251) (lf 1053958872580653100) (lf 828744804740546580))))) (node (node (node (node (node (lf 286731) (lf 6051252713483388846100) (lf 286731) (lf 286731)) (lf 130303739076749) (lf 16175177963) (lf 1080983768879988780)) (node (node (lf 112711552966797) (lf 882806692772347936) (lf 112711552966797) (lf 112711552966797)) (lf 105565600006302) (lf 3326221) (lf 1116998268757803072)) (node (lf 7822230220957885309060) (lf 1495239061920055308) (lf 3441009) (lf 1103489670777962516)) (node (lf 88521357631641) (lf 14094483606) (lf 7822284261949826400280) (lf 7231871349203642138632))) (node (node (node (lf 1597587) (lf 7231916391796985692180) (lf 1597587) (lf 1597587)) (lf 132503030833297) (lf 1892559) (lf 981901279079596084)) (node (node (lf 2214731789) (lf 7674737337554715590692) (lf 2214731789) (lf 2214731789)) (lf 14161600707) (lf 3195173) (lf 125358956118088)) (node (lf 101715094462613) (lf 5436465223) (lf 112159246352395) (lf 1103496271203270726)) (node (lf 15235113123) (lf 14698561690) (lf 1053936881274028060) (lf 936849886690279432))) (node (node (node (lf 11074183301) (lf 7231862349700968775702) (lf 11074183301) (lf 11074183301)) (lf 99517816152213) (lf 1728691) (lf 105565599105088)) (node (node (lf 14027202705) (lf 7674737340853250474026) (lf 14027202705) (lf 14027202705)) (lf 1026932878448541828) (lf 3506485) (lf 1026940576035799124)) (node (lf 8043618172539944263818) (lf 16174948559) (lf 1080958477897957420) (lf 828743704423596040)) (node (lf 56628540203047) (lf 15772442787) (lf 1053954473460334620) (lf 6493920523659648335884))) (node (node (node (lf 106507) (lf 7969885235038023893014) (lf 106507) (lf 106507)) (lf 12953526453) (lf 3252619) (lf 119860996030548)) (node (node (lf 83418980732527781374738436) (lf 108863999950918) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 48933703852041) (lf 3440973) (lf 2007224)) (node (lf 2214846487) (lf 48933972254741) (lf 125358956437604) (lf 693629115714191368)) (node (lf 102815948431523) (lf 15503777959) (lf 954865387127341100) (lf 972878683977744396)))) (node (node (node (node (lf 1106053) (lf 7231844334202947633172) (lf 1106053) (lf 1106053)) (lf 1062944631225090188) (lf 16175177957) (lf 102266661568564)) (node (node (lf 385055) (lf 7305793446681575456800) (lf 385055) (lf 385055)) (lf 175926222913568) (lf 3326223) (lf 1053958873922830400)) (node (lf 10256632915856606773254) (lf 112713566560397) (lf 3375481) (lf 1103489670912180246)) (node (lf 106113677893777) (lf 66526426865689) (lf 981896879153971224) (lf 6494019600652427411464))) (node (node (node (lf 1409359877) (lf 891813891221798932) (lf 1409359877) (lf 1409359877)) (lf 12550840499) (lf 24696987696) (lf 9150539922645040398388)) (node (node (lf 3288473609) (lf 7305703377987562766374) (lf 3288473609) (lf 3288473609)) (lf 1613893) (lf 3211559) (lf 128658162090056)) (node (lf 119307817394325) (lf 6375989319) (lf 774702707851493400) (lf 5903588682303826657288)) (node (lf 10773348923200854310916) (lf 14564335777) (lf 981883685282676764) (lf 7453367386077380771848))) (node (node (node (lf 73735) (lf 7231916392896497319958) (lf 73735) (lf 73735)) (lf 9002839869819446395028) (lf 2007253) (lf 128655746875456)) (node (node (lf 10403094675) (lf 7305793455477668479024) (lf 10403094675) (lf 10403094675)) (lf 12027736546106338197510) (lf 3522871) (lf 1053967671358160980)) (node (lf 18143888236557) (lf 16174948497) (lf 12483387464) (lf 7674512142180183867400)) (node (lf 15503515811) (lf 23891583012) (lf 9150539909450900865052) (lf 7674512144379207122956))) (node (node (node (lf 1155211) (lf 7305649328194964455450) (lf 1155211) (lf 1155211)) (lf 16711688377) (lf 3482023) (lf 125358956822628)) (node (node (lf 99516339658901) (lf 891820484667686980) (lf 99516339658901) (lf 99516339658901)) (lf 120410416455883) (lf 3490133) (lf 1103469878763061256)) (node (lf 10805829787) (lf 1531272257522401300) (lf 1053928084912439320) (lf 7231844327605877866504)) (node (lf 1053936882281627786) (lf 2040039) (lf 981890283426283564) (lf 7674737324360576057356)))) (node (node (node (node (lf 1597573) (lf 6493992585651732906004) (lf 1597573) (lf 1597573)) (lf 3154468903) (lf 15906676909) (lf 981890283963154484)) (node (node (lf 1302673) (lf 7305658340891777351716) (lf 1302673) (lf 1302673)) (lf 106115221553312) (lf 3227927) (lf 1053967670015983680)) (node (lf 1253401) (lf 130306155323533) (lf 3473785) (lf 1103490771497566246)) (node (lf 12953329817) (lf 14564368537) (lf 9150539907251877609496) (lf 765686709752250376))) (node (node (node (lf 2483134469) (lf 882786897133862932) (lf 2483134469) (lf 2483134469)) (lf 12282388627) (lf 1974449) (lf 1117012566435889204)) (node (node (lf 5436219409) (lf 7674728331454972461094) (lf 5436219409) (lf 5436219409)) (lf 55531042086981) (lf 3162411) (lf 1117024657037197384)) (node (lf 102815008792731) (lf 13893198023) (lf 918817895927611416) (lf 7231754255613330292744)) (node (lf 12148121765) (lf 1704096) (lf 102265050955804) (lf 7674737322161552801800))) (node (node (node (lf 1122439) (lf 891813891356016662) (lf 1122439) (lf 1122439)) (lf 20804198422) (lf 3080313) (lf 125356808634440)) (node (node (lf 12013723795) (lf 7674737344151785357360) (lf 12013723795) (lf 12013723795)) (lf 44535120453701) (lf 3473729) (lf 128658163056740)) (node (lf 88521223397525) (lf 14295916739) (lf 14630838344) (lf 6493929528659879837704)) (node (lf 1450149) (lf 15906676933) (lf 1053967667600064540) (lf 828750301761896460))) (node (node (node (lf 42334217805837) (lf 7305793443383040573466) (lf 42334217805837) (lf 42334217805837)) (lf 12550758555) (lf 3227913) (lf 128658162794596)) (node (node (lf 99516339626117) (lf 7969930297422576746566) (lf 99516339626117) (lf 99516339626117)) (lf 8043708269824413548682) (lf 3514795) (lf 12349145096)) (node (lf 1302683) (lf 1098997070630109380) (lf 7527082313574408159256) (lf 720650713478463496)) (node (lf 1417261) (lf 136355549855972) (lf 1116987273641525292) (lf 6051207677487115059220)))) (node (node (node (node (lf 1204363) (lf 7231871355800711905300) (lf 1204363) (lf 1204363)) (lf 11216124826914795126800) (lf 1974479) (lf 7822338320538517733428)) (node (node (lf 1695879) (lf 891813892295540772) (lf 1695879) (lf 1695879)) (lf 13624713411) (lf 3178785) (lf 1117004865827602504)) (node (lf 18143619768329) (lf 1062963875027697804) (lf 3219847) (lf 134704134553680)) (node (lf 2886000675) (lf 14564368537) (lf 1117012564556840984) (lf 7674638242969750470664))) (node (node (node (lf 10000343173) (lf 891794096388620308) (lf 10000343173) (lf 10000343173)) (lf 1482805) (lf 2007251) (lf 1117021362528911412)) (node (node (lf 14026940557) (lf 7305703380186586021930) (lf 14026940557) (lf 14026940557)) (lf 117111747289221) (lf 3211569) (lf 128657491853388)) (node (lf 120409073885339) (lf 62127843418185) (lf 1080947482513244184) (lf 5534689829625983565832)) (node (lf 99517413499013) (lf 15772475619) (lf 981890282352541724) (lf 936823495592640520))) (node (node (node (lf 40133852209157) (lf 7674728322658879438870) (lf 40133852209157) (lf 40133852209157)) (lf 12416639157) (lf 136905573990584) (lf 954875283671515212)) (node (node (lf 29139004497941) (lf 972885284000301124) (lf 29139004497941) (lf 29139004497941)) (lf 44535120453641) (lf 3227975) (lf 136355147104376)) (node (lf 87971467575444) (lf 1728659) (lf 954875280517398604) (lf 7674521149379438624776)) (node (lf 1450121) (lf 1892455) (lf 1053941280394346540) (lf 828759097855049740))) (node (node (node (lf 95118293082253) (lf 7305658338692754096160) (lf 95118293082253) (lf 95118293082253)) (lf 1581215) (lf 3178765) (lf 954868679756546112)) (node (lf 7822122132367603810436) (lf 1679437) (lf 3506533) (lf 81373255860236)) (node (lf 35736342732825) (lf 14497235142) (lf 9150395792063801491480) (lf 7305649318299359805448)) (node (lf 97318390292621) (lf 130307900137643) (lf 8855392013067104190508) (lf 7231799298206673846292))))) (node (node (node (node (node (lf 286739) (lf 6125039689778361270292) (lf 286739) (lf 286739)) (lf 792728653582860428) (lf 15906726117) (lf 1117012565899018284)) (node (node (lf 6346382602072256233604) (lf 891813892027105312) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 1581121) (lf 3162383) (lf 981896881838325824)) (node (lf 1237015) (lf 114912724082885) (lf 3457393) (lf 1103490770289606676)) (node (lf 10805829789) (lf 1777753) (lf 8412580072309605793816) (lf 7305658325498614562824))) (node (node (node (lf 1597603) (lf 7305703368091958116372) (lf 1597603) (lf 1597603)) (lf 12953460881) (lf 131957100691662) (lf 8412670159695316156468)) (node (node (lf 3288473613) (lf 7969885242734605287460) (lf 3288473613) (lf 3288473613)) (lf 15235342531) (lf 3227941) (lf 15705260104)) (node (lf 119307280507029) (lf 6376005711) (lf 125353386082315) (lf 134703462727750)) (node (lf 8338730055520019054755) (lf 14698496154) (lf 8855211860285916020764) (lf 972878683709308936))) (node (node (node (lf 13221666949) (lf 7305649325995941199894) (lf 13221666949) (lf 13221666949)) (lf 101716973625493) (lf 134155586912434) (lf 918839889582719040)) (node (node (lf 1543675923) (lf 882806693846089776) (lf 1543675923) (lf 1543675923)) (lf 1026937276495052932) (lf 3522869) (lf 128657491918932)) (node (lf 8043618172539877081226) (lf 16174948557) (lf 954862086109429812) (lf 7231790284410349322248)) (node (lf 10846928735012479320070) (lf 8634112179769926238370) (lf 981901277468983324) (lf 7231790286609372577804))) (node (node (node (lf 221195) (lf 891795195900248086) (lf 221195) (lf 221195)) (lf 12416622745) (lf 3318163) (lf 1026937275756085332)) (node (node (lf 99516071190675) (lf 114361558089808) (lf 99516071190675) (lf 99516071190675)) (lf 12101460473106039095364) (lf 3178833) (lf 1103463281693196296)) (node (lf 6375612447) (lf 186922882998340) (lf 136354072715384) (lf 6125039683181291503624)) (node (lf 129205167038635) (lf 15504007367) (lf 119859251085356) (lf 7305793435686459179020)))) (node (node (node (node (lf 1138821) (lf 7305631310497920057364) (lf 1138821) (lf 1138821)) (lf 1062946280693858444) (lf 16175177933) (lf 918836590645182516)) (node (node (lf 647199) (lf 882793494203629600) (lf 647199) (lf 647199)) (lf 12953526449) (lf 3195157) (lf 1026940574693621824)) (node (lf 12282175639) (lf 130305886871693) (lf 3408249) (lf 1103490770692259866)) (node (lf 10805813393) (lf 66526426767385) (lf 981901277200547864) (lf 828755799051681800))) (node (node (node (lf 2483101701) (lf 936849887495585812) (lf 2483101701) (lf 2483101701)) (lf 12148170915) (lf 202317723467824) (lf 1026940573888315444)) (node (node (lf 5435957257) (lf 891813892429758502) (lf 5435957257) (lf 5435957257)) (lf 46734412161093) (lf 3227943) (lf 1117018059967332424)) (node (lf 119309428007061) (lf 14027448523) (lf 810731504870522904) (lf 6124949611188743929864)) (node (lf 10773348927598900822020) (lf 1769680) (lf 8412526031313100505116) (lf 7674728314962298044424))) (node (node (node (lf 188423) (lf 7305703369191469744150) (lf 188423) (lf 188423)) (lf 1098977826827436180) (lf 2007221) (lf 112162668904520)) (node (node (lf 12013707411) (lf 7674728336952530599984) (lf 12013707411) (lf 12013707411)) (lf 13893165251) (lf 3350935) (lf 9150611997831264501844)) (node (lf 15944730714125) (lf 1080978823360118928) (lf 14631256203) (lf 5903633718300100444168)) (node (lf 15503646887) (lf 195719848296484) (lf 1026940572277702684) (lf 7231799293808627335180))) (node (node (node (lf 1269899) (lf 7305658335394219212826) (lf 1269899) (lf 1269899)) (lf 16711622809) (lf 3547567) (lf 15705260218)) (node (node (lf 117108525703317) (lf 936856480941473860) (lf 117108525703317) (lf 117108525703317)) (lf 129206375243971) (lf 3539285) (lf 1103473177297993736)) (node (lf 10805829783) (lf 119311307530437) (lf 9150287705672744402968) (lf 7305631303900850290696)) (node (lf 1053944578930204810) (lf 1974501) (lf 1053947877464211500) (lf 7969885229540465754124)))) (node (node (node (node (lf 1204359) (lf 7305649324896429572116) (lf 1204359) (lf 1204359)) (lf 1450033) (lf 15906480301) (lf 1053947878001082420)) (node (node (lf 1695889) (lf 7231889378995314442276) (lf 1695889) (lf 1695889)) (lf 5033730115) (lf 3277079) (lf 1080992566315188288)) (node (lf 18143619768341) (lf 130305886822541) (lf 3506553) (lf 12349472816)) (node (lf 12953329809) (lf 2040025) (lf 1026940572009267224) (lf 828759097586614280))) (node (node (node (lf 4630618117) (lf 7453376399873705295892) (lf 4630618117) (lf 4630618117)) (lf 12550824099) (lf 16175177937) (lf 1053967669210677300)) (node (node (lf 9731940489) (lf 882796792738512934) (lf 9731940489) (lf 9731940489)) (lf 117111747289283) (lf 3195179) (lf 981901280690208844)) (node (lf 120407194837147) (lf 1695947) (lf 954846692946640920) (lf 7305541231908302716936)) (node (lf 15369347237) (lf 15772459235) (lf 918836589034569756) (lf 7969885227341442498568))) (node (node (node (lf 1237127) (lf 936849887629803542) (lf 1237127) (lf 1237127)) (lf 12416639127) (lf 25233924184) (lf 15704997960)) (node (node (lf 12013756563) (lf 7969885249331675054128) (lf 12013756563) (lf 12013756563)) (lf 48933166964805) (lf 3522881) (lf 1080989269525135460)) (node (lf 88521223397517) (lf 14295916691) (lf 14630871112) (lf 828744803935240200)) (node (lf 1515685) (lf 15906676901) (lf 1080992563899269148) (lf 7305631306099873546252))) (node (node (node (lf 80999653353768227677749252) (lf 7453376403172240179226) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 102816283967642) (lf 3260681) (lf 131957100331120)) (node (node (lf 117110136348821) (lf 936857580453101638) (lf 117110136348821) (lf 117110136348821)) (lf 8634004080183119200394) (lf 3391845) (lf 107761266884616)) (node (lf 1302679) (lf 1098997070630109332) (lf 981883685014241304) (lf 6125057697579801018376)) (node (lf 26941055131661) (lf 15906726091) (lf 7822338316140471222316) (lf 6124994653782087483412)))) (node (node (node (node (lf 1335435) (lf 7305658332095684329492) (lf 1335435) (lf 1335435)) (lf 12953460909) (lf 1925351) (lf 981896881033019444)) (node (node (lf 1695903) (lf 936849888569327652) (lf 1695903) (lf 1695903)) (lf 14161584323) (lf 3211553) (lf 119860995194952)) (node (lf 18143619751945) (lf 1062962225558880396) (lf 3416479) (lf 1103490773510832196)) (node (lf 11476967587) (lf 16711884953) (lf 1053967667331629080) (lf 792708307516522504))) (node (node (node (lf 10000375941) (lf 7305604289999667413014) (lf 10000375941) (lf 10000375941)) (lf 20669964324) (lf 2007219) (lf 9150666023434607001652)) (node (node (lf 10805715081) (lf 792726999214194730) (lf 10805715081) (lf 10805715081)) (lf 125908377182341) (lf 3309873) (lf 1053967670821290060)) (node (lf 120409073868947) (lf 62127843385361) (lf 1116976279532273688) (lf 5903624711100845686792)) (node (lf 125906229502117) (lf 15504007363) (lf 1053947876390469660) (lf 5534689831825006821388))) (node (node (node (lf 40133852274697) (lf 882787996645490710) (lf 40133852274697) (lf 40133852274697)) (lf 101717107974297) (lf 2007277) (lf 1026932877709574220)) (node (node (lf 46731190542357) (lf 107764488323140) (lf 46731190542357) (lf 46731190542357)) (lf 48933166964745) (lf 3293511) (lf 1117024663613931632)) (node (lf 87971467575436) (lf 14698569923) (lf 1026932874287022156) (lf 675614717204676616)) (node (lf 828759099600830600) (lf 1892579) (lf 9150395803058917769260) (lf 7305703363693911605260))) (node (node (node (lf 112710479126669) (lf 828759099197227040) (lf 112710479126669) (lf 112710479126669)) (lf 1532087) (lf 3195149) (lf 119859652919360)) (node (lf 7822230220957885309074) (lf 44535388921869) (lf 3539301) (lf 1103489670241091596)) (node (lf 10625473221738958618640) (lf 14497235094) (lf 102264782520344) (lf 6272640657369000624136)) (node (lf 95119232770189) (lf 15772442827) (lf 9150539918246993887276) (lf 7305586274501646270484))))))
set_option maxRecDepth 524288 in
private def p14937 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x137e1a884de8aa724f4050806f04ed04e609c85530566157a09cc2b5055e1562094c12904e204e40b88199089e0a140bc81d7049e12ec0aa827700e2253c230892107f20e1c34889490db92646216890788da145209cc22d132504a60b88397132611744838129088a09cc06a89908253241c4c9817103320e5c22e827700de04e4094892090a30464090885092430ebc1c183331241241e1cb8071075e241c4ca899780b60e0a4cac171127a0e5c19c838287cf0a9c1f382d2932705c41424991872e0dfa4c7c4f90901248e027892283c306740f0498d877e111a4c5c08104150b2619a82c8931305d413a828483d709d40f54987810a058a4c2c1950765260e27b83cc93030e7c1d940ed81da092a4bfc1b504910416066814081ff041400880fe92fb0d4c1ba497b880a1182164c2a305a50b061608015059125e605e808a92ef131c11f497588860f6a137c26f08b925ce1a9837692e30bc4479496f845a09da4b6c4f7079525ae1a9837892d306fc1274967845a093a4b2c35106ed258e115824c92c30aec1ed495f83ce09da4aec387075d256e09e83a48a2f13a428b845692b3143c22b416f889605ba4abc2ad079525561dd83b90051254e1a983a292a304f44a7c3590749253620e80a1030e252e1a683b49293115c4a0c9350515061e0c78187014124ee19d893982f20ed249bc0f7049d03be077837689bf03dc1bb44dd866e109a002c05109be13742598929000a0722499c06d01720282495c333084d23e60b980d3028123ce1ac83a28a3b03340b6815502810516203851c81b305040a280d9074512761e2849c91e323cc193832d11e123ce47c832511e50a9615382a5088d249e1a883749243016c050491d8456092248cc409080510e621c8460921f103c230490782ee015c499449f82fe01e423f849e8a3f0a7c163451d876e100a28dc91902fd144e1808078890f142c05c84868a1710dc23045098292040a0c0c0ad042201a40fb802b030112e625c81e085370ce414d4257889e112413840d584ae0352065c0cb02251406204846089f70f6416344f988ea013227ac47109260b32150c91f00990a7e150829f088d035649880d504ee0a12243c487069d120e01f815b09050326064810c812302d4048420380ca080a279c051123913c60b2892685330cac14c42cd82ca24e2030c065127501360268060838f01440e3407b80ca01ea03bc06500ed014e02982cc839701440e5410d809e0432084c04f0211042e027810a80f3019403c44cb8a26132a276c51309f1138e28f84e28937147c24d44a78a16129a26cc51b126d002e28d800a89af136426b44c789b2131a274c4f509d9138628484e089cf142427d44cf899e13ca254c4cf09d1129627884a88947140425144638a3a1292005c463001512f6038890e85eb01cc17a408b80da022a126c44f0499093e227824e85ef01cc17b41f380e207ca0f5c07103d507b603881ec83e301c40f84377889a0dda169c05b05a5044e02b811280c70154031408980da0222043c06d010d0f6e22583da86f711341bd4375889a0dd21bcc44d06f1092e227824a84a3113c1284249889e09220a1c06f0285050603781408977049449544b7889e241a0d0c059034105be20984608253015c0b781290225048e0b780570246248224ec3c3005112560568494890f0c5423044838172078e036808911fa021a0c0c1e3096e12ec28e84f1097a120c10d8077050e2502048c091064e121c28d849d09ce060410c8340928f0d641d449458816082a0e4c0510391024605a83270121080e101807a9287136c23849418292066249fc2fd069d24f603880a085f301cc17c4225844a028217dc07305f524ee015807a897311d425c448d891a024249cc04d023a042249bc4870121247648e81c8925f013401780609257032c4984203925602420f0c06903c102ee03680bb040624ba49ac51109a511a623484e88adb15b406e80e10b9515b62c980e30ad9144628985108917122c04844eb8a3e13aa266c0b9099924ce19980a09263015c0bb8257022512d628d84b4895f142c2574919894211d62858474892b014449840bf809e02fa244c23f08cb246422a40bf812212242328495021900f601e80be926300b4030447f8a3a11fa497c041010d24b60c882949257121c28d847c88d30244234848c9253122404844dd8a16137214cc299059912fe285849488cf119c25f44cd80da056c26644938a36124a493c04f005e02ac08e892580c2141e048850708e112ae28d84aa89b7146c26d414580de0512491c0910912119424a81089243032c089491f8926146c238448f8a3a123a0f7c07103dd12ce23384b2923b12cc04884670915141e28d8486899b00fc043446d88da141a0a3c06f028d11be23784cc9237043c12d407f80fe0c8248cc50f0983147c2604521889e1482235c51108d6134c1444917842e0a22290c22b0495132629084c8922b10c42304913804600941e3491180fe063c0af490f834a07b2486c40905e20c62485c011004a0b0a095c073066a0a8c17d40bf80aa02fc0958062892f140424b490987c2111a483c22d04912416220837e88bb112422e433186620a6e02d829b05a5240e21e84609203115447fc3cd0a1e13de28f84f691fb105c23048fb86aa0d5c01441d1843210ba0d0c1a103a1) (q (ReplayFast.packedGroup 6 0x207c109833983b6209a0b4c09d00b6019403587c902d220da085c0030abe04bc1fe405386520022001c3290006002618884608007157c02d805500060dcc3a2882d05ba20ba001c0550abe091c02c80570096142419686f5105e1e9442b88b102d613ec392889f0672222401780ab009a11c426d849302160b340018009038a014a37ac50905ba015437a44cf89320eae26783aa8a13157c02d882d11c61424392c12d07f9142602a805b0f46247c284888685af0b7c16b87a0800302b410984d9124611c4000804c8df71c94170871e8dd3277c1a74311813a024c1888797069d0186056805b00b222543ed802f03f6263c0304247848e157a240c00d12f2104423042cb8426066c0fd820300f60b2c24084af0391084602c8055042608443bf446588ca0902194c01b001a113422582c6848f1ba402a82470e4e0eb43d4877500aa0ca40ed879e8653015c02a875f02ca02c402a86fb013a024c194873b8a160d3a194c12f00aa1bec1fe87b108c20bf402a80590f16084c02d87b900960064434841708120c543dd81ed0e760ca43ca803703ee080a393c2470dd2015439387bd0f520b5409787b107fb0dcc44989e085ff0c9402a804b07fa1e44034821509b211f444e82ff0862276a17fc09d0126015400d800d082610541eb808b05ee1dec39a87ad03f20bfc03d489d880a101c4ed43fd80aa006444e81ed080a101c1fe89db00d61eb244ec415082208044ed80650e69224e1b989ce911711842b1c017001a113c22681008ab704e42ad82b10ac51c9e123805500b61ee2123c6e9048e0e443934869813a024c21b8309069d1c9e16c82e1013a024c02d805710d20eb4472886711261c9c097811d0a6e118428582b3069e104c29c486980b623da123c2470dd11c8e22584608a13006c00682c7079202ac02d805900ae005c16e8855115e059427d889d005e066c497847308ee118c25181af02fe08f4284424780360034123886905ba228c4458373058e1c8c161488b825e04b444548a391de0eb4447486980b6006c00688ed11ca0dcc16382c3025e1c8e20989e0848f22ec02d8057002e0034055872311da23944338373025e059408080fd048e05244f588a88e4722ec16e886907221c8a3f4c1db11a11c8e04e8093002e003400c88ab0e46237c09781010a161184123834f062a105c20488a30fd214b40f681db03f607e445f48ab803600344f448698156015c00b800d11de239c4348373025e059427d80fd115605244f5c51b125d22ee00d800d11760dcc4f4c2c702de0b0a45dc05b00ae22ec16e88ec917723bc1d6885f023a223a41dc83b08b1229e260824085b7016c02c88bb05b622e241ec8a705ca229241dc50f09d60db241ac05b00aa1d24172883b13a6006c00682c3058a0e7429a833d07de14f2374c05b107a1ba416c886b135620d44f3c9cf08c11d0602a80590e82084c3a1c1db0e85279628a845293c707ec10149e1802e00344d281009033075c40c486b80360034226844b058e1c123ebc8e305b2236a27dc01b001a13ea3e9c7d310d6053c3eb47d382a2052c3e949df87de0b124eec9cb08b1276e1fa81db03ae0f743cc877b00c7066c03146e980aa1ba24ecc44d08c10f460d583d08f2f006c006840f07aa0b1221ac213086a1e5a4ebc2e110b5275602a87a093a7016c4e982dd05c220c24e9c05b00aa1d2416a87468ff7015c02a87fa93a30b7417088d8939f006c00683d5058d273620a8460908303841b641c5925e11c40e284d885b7016c02c805505b60b943c3480b92ee0f323fdc7fb10161d1402b8055022e1d5a405c0570ff601543b547fb9016047408f87fa9017202c08c8840933b046442b4975827a0572295c5410a55247e02d805700aa21543d1811d110d122e4ba82488673015c02a88570f4a047444440b7923e042a031c21309e500ee01d80b700c50bd619c82d282d30c3414e82f4819305a4064404f809e05ac24545c986b60aac22345af85da23ca2b5c2bf008a0f6a2a3c19706920ed20a3c15f02c603340a34331866e0ffc15582f684b30e444d583b3133a0ebc091825906a211341be837512120cc22a1c187076914be29785430ad603842e4454381ba038c2c8452f8af216bc06f86268a5714ac29b80e30a5d15062a3854101c2150a2a3c0df01ba151a4e5c96d0a1d139e1a8844684c7098c22e42c986b20e8c164838489870ac41e542438486139c1e642438986090a4e4c2b312d9271e178831e938b08c4075824e93870e744b949c189da14124bbc97709fd26fe0368071082a06fc1064207836a081a4dec1b504a126ee1cb845c832b065414a49b380e601c40a2806d0042003c20489b293730ad41e549b7856a0d9a4dac38d01c226c24d9c2c7063d26c612084c7135f146422b49ad81ba09024d4c06d00de26a24d5c39112c926a60c8815e87bf01cc03783de89df090426384ee87bf0d4c1d4439b87be111a137c39b04dd269e038806d043e082a237c25508ae11bc28c49a5889e118228bc51706d1251e039806f128d268e036806f0316057a47fc8ff08a526861cd845c933f01cc03789470a9d26761a8837e8347068c0d2844680a301a4108848a801701440cd800a933701ac19584d88e5b029c058872c933305d413a8140932f03044cac171014124861c785928abf015c4cb45598722) (ReplayFast.packedGroup 6 0xb2c1da805501221d1c187831501621ca2048c55f025e05e4001803105960ed402a811d01220c540588734823b00c4123803902f20b2c1da832d02ce024c00c830f068e105c2098409062a06040f68339023a0a3c114411d82f20154025811d091a1cb40528730823b084c08e4339865a059c1d5430f813a024c1a7840d0ab50b9e02b80550eb20b543ae42cb8062157c0e48460842301544e9874c8393015400b800d089e1134373812f020102c62af845b000600c402a86f7048e00c401c81d705aa02940328167065a05e404e809300aa00640ed80b10de21e743bc819b0a1611841a7805d082e10241ee81ed09e6047610a878c81630294032832d02ce012c109850880bb0274049845f076a142c1a7841307e9014604e809300ae015402586eb0eb21cac16a8037014a1d74285834f03ae076c17e875105961d5201cc0310006157c123805b00b2015c02a87870f061d4c3c2832d02d60b543c483ad0ece015402c86ef013a024c025801908c2142c1a781d703b60bf420b8409062a1ddc3c081ed0e5e00e4058821113c500c62af809d0126016c02c805700ba01441708031115e212c45c8715075a21f408e84610a160d3c0eb81db05fa0c5403088ac806301742af805b0062072438d84608393016c0e4870708c10726097888a833b1bec230410b823a013e28d804c80630144170805d0abe091c02d80310216013c0ce819b0392075c45241c9813a024c02d8019086e0d3c0eb8417081207b444c410b80b6015c3ff883910d20eb41fe8837101e01ac19581d7067100c6028803105c20174001855f048e0274049805b00ae012c00c87d710aa10dc43483ad02d60d3c470891f110e105c204806b065602ac0f688c1042a249205bc4710099013e2af845b025e0144018805d048e0274049805b00ae00640eb81db016e0ed421b8869069e0bf420b841308120c540f683f503020f74027884f110622f4469816b0156085419584f2809f016c02b80ad0426072425684ab096611fc238804d009e211c0d787d0809f013c08e832b112102de02882e100ba157c02d83ad114a235402882e100ae017402d855f075a218c0188247013a006c0568213016e042c1ee83e9039212b4259847f0302013c19588f107ee0bdc17e830f0fda06be0fd807a8303149c1588525081214a205bc09b0126016c0068019086e10142078411016d042e04e809b0126016c006801907ea104c2038415069e02de0f6808b118a06043f6405180ba000c2af82470126016c02c805711b220c438f885b116604bc0b580b711d202bc193810b111a11840d781db119a084c02881c704a608f61488128835f016c02c88b30336075c450405180b601644598213009612bc259892900a2019446187e704021332085c05b11b220c4097805710b6047411e40b78006017402d805710b6157c1d6888d023a0cec46c8831025e0e1c173845b09c2279429f405d8006157c02d805705b20b7419f805d0fae06bc429405d816e0cfc16c80030abe015c1d6805d0ffa0474406405d8abe0eb4085833f00be017408a82d90006091c234855f05b2000c1d6833f023a1c42234c2fd00b2015c02588491086059c44583150f9e075c0ed88450596213219fc55f07320cfa1b7c1db119d0cfe2af82d9047b0e1c1cb83910a7e20ec29b41c5899e04220d7c11d02d30eb4442410b85ba0b64001855f048e05a41cc810a82d30cb404e809300b2015c025886b10661ff440e834f02d60eb421d8481101a20943e3811d00ca0002085c2dd05b2000c0488720816f0b7416c80030e4102462b1809d01261cea001c00d0036000c2af82c306de00be02d8057070900ae02b805502ce05ac3a740038216091c017855f000606bc196805500561d340b48313075a1ca439f80a5012100ae2af8003048e00bc0d7833f02d60cb40ed802b016e0c4c38440b780b2012c3e687c30f8a0c1c1d687cb0f8201ac08e800080570cb417e833f02d6076c02c804b00ca028c11e8307075a075c015881b10122054234811d125e071405b402b814600ac0328059009611d408e8001009a204423981fb08fe01ea23ac0590096201c165880488d3012c4048829102a047414c8943125d08f611e882a867f0bf402b880106260eb43df87f302ce0cfc0ed87f8867f015c02a873d014600ac02c87f700960b2c0eb87f4847b028c01580591042012c1658818835f091c017832d00060b7402a81690e82015c39e816b05fa012c0d7823d016a1d0a11ec469068106be19f809082d301940358729061a1d2a048c0550e82015c39e816b00961422017c0030abe091c02d8053021620e402d80550e920ff422d80570ffe05ac19380af00b2207c025801b001a02440b48929091a11d425384af095200bc16282fd068210a41fa83dd03ae07240cd8816805f0f241ec8817005e066c49781af09e2071c08a823d101e094c14882708123016c02a874900ae1ffc26d880f023a024441a433989e2205a048c05b00ae1ffc02a8749023a0ff40b580af00960bf404887c9061a20dc1d1899b06a611c427d892f102d024602d80570ffe01543a4811d07fa05ac19380af00960194015820301220ce226dc05b00aa1d241fe80570ffe05ac19380af0096136c284c3ab0919136e049805b001a019403580670f9220dc4018157061a02221fec05900b6))) (q (ReplayFast.packedGroup 6 0x1e403d81d70292053c44d887103f202a2030c05d00160ca40038003006600b403b8119018e018402f82db092a11cc2478087011f0c5c23040878126006c006808905860524043406180ee0464056802d00b6018416d849508e611fc23181d7107a023c3f682e50fdd023e0cd801b001a026c0fd82fd035a0f241624061813a024c00d800d0dd20c1c17e8119015a00b4026847108e611fc0eb80610426023c04dc05b003201e403d814f035e07d40fb886d03d62262047c05b00961fc43f5816b133501de056802d00b6015c43282e50242218c026847308f211fc233805f0fa201dc17e807b03f6075c423407780ae016c02c884b04260274049801b001a0d3c162842907b208740fd884680bf0ca404e848680bb002c0018033000e076c016805b01b6015c02e811900be213c02b805b00b2212c0eb88470336084c22d81310652026c049801b001a0a44046819904a605240e384ad08fe01dc3e8846107aa0c5c162407783f601da02ec003000e116c09883870a7e05e406d81d700ba094c046c09b05220a144b3827080bb14c413089490a65002e019805b000e01ac37d84610066016c001800700d6002c09880db011a06444d5805c811b001c019805b000601ac005845b0262023408c853f070e05e406d8533011e26ac29b408f88b2143c047840f081a04e44b68538811f14f422c851909ae023c29680b384320a32047c40b0a75023602d805713ae218a035c3ad0abd0176132852a809f024c00d800d0f2e08a420b84150589002e00582e505c623a2005c8eb05c223d2003c00700b61c4a003c003006600b402d805900ae02ac08f800b00d60174027808d011e059442a884b10c6213c17082e5092a216c432847108e611dc23d845b0956123c23184a30952060c059836301ca001c0e3846f073a14fa059c05700b60164425801b001a13ec16182c7108e0bf41e4819b068208640d640a5818e04a2027c0330006047c055802d009d021e1b180e480bb01ac01980ab000600b402d805703b6017442a406b801600cc001811f0156024c02d8059001a05240a8814b00d622e43f68879010e07d405280bb03fa2294462892f0336085425c40a5802e016c02c88b911aa02cc24a8471096a26640f088c480d7000c0a881490066047c055805b0126016402b804b001a0b84052810b10aa212c3e8885b0112021c18681f503b6218442780b300d60c8c24a847108f21364233817b0435042e00b81490136000c01982e1014a05040a8805b01260164006810b115e1f6c4598089010e0c5c13a81db03ae0822085c003018e05240198151023e016c08587e103b61f7c094c4f50929042e00580330216024c0068089010e105c02d830d0339042e049800d0112021c20b8319017f0ca423040b380b6005c10982150153266445e40a58296052408f80ab00b6024c02c8057009600343e9886f10e620fc43a808902ca0c3443b81db00d60c8c43884950426141a02ec1650215002e005816500ae016c0b38866801700cc001811f015600b400584f90941002e0198003023e02ac0bf805b000600cc052815100ae1f4406380590fb61f8408f80ab005a02a418887e705c61fbc22d805d10d2075c1f487eb009a1f640c08297001611c2054c05b0e021182052c14b0292026c0498017001a022418580a511e6050a052c05b0e1e074a019c05b00aa000c02b86f90f461d6c06380330ede045c0b28109097e128405487b5017e029405940bf80aa016c02b875b02ca045c37c817f02a202ce0e987368153015402d80570eb605940638117021212fc25086f901260034059817f029205440f187368067016c02a82030f6e04c41d680570eb61ee40b587b5064e031c108819101260e44019876300ce02a40ed879b016a02fc12981288153015402d80590f0e084c0ed879a8067015402d87b5029201643c386f90096055c39b846100ca00cc05489cf0f56144c0ed847d0f36084c26c42118262026c04982910331080e1c3855e8393054424f409188820de201cc05b00aa1db43b982d50edd00de16a8788806b1ce416a873480631e6416a879c800700c4001855f048e016c02b80550096006401c8091051e072401a87ab0ede1d6c3a483ad08c205ac3da8483064e1cdc01b80a90602076c3cd8213040607d40fb879307f207b201ac1c900ae015419682110e8e1d643b6816b075a11843d78483072e1cd403280a905fe00d43bd843107ae276a108c05504220eb414c81db0ed10a6610883ad08b60724002c46104260154015832d009602c402e88690e5a0f743b880050531084616a832d03920154025821105ce1dcc0b584830e72076c3ce80a78756019410980a709190a3e04880310006157c02d80550f461e843b5814d85aa0eb43d24091807200c4001824700b601540b380910de61e8c3d0832d05aa1e9408e814d03a61cca0a6c485013a024c02a804b002e01940528037091a10d410a834f0f1e0bf403c8149029a26643b0411d80aa016c3d1832d0755024601c80310006157c12381c90122016c02a87ab051e1cdc01b80a502ce05e41da850b023a1182147c179076a074e0588460823b0274049805b00aa012c00c834f05fa105c204830903da1ecc3c9832b042a080c0fb81f90f36074c3be40918abe0e4404840b1813a024c18a8481069d02460bc80030062) (q (ReplayFast.packedGroup 6 0x240205ac0e3016a06ac12140b5816a182a064c0e30d2a15a412084c105021344050828b069624e2063c63707e618f400182b30c3502fe1d0844681770d64087837e816f0d1c1da40b58a2e0d1c4ae40b182f20a32018c347075d00ae00b83ef005600c4057c5fb0d9a02a60d5880a80630fbc314802b802e00c401580a90b8a16942ea82b5015b06ac4bb83ce815316c4018c037083a012a015c0a3002e00c401580e3015a02a41f986c2815b0fcc371402b81c600aa018c2eb0c42177431b82b500ea00c418140ab835608fa054c2b500f100ae0158516814f13a41b640a585560f1a00bc3ef002d02761b0813f0749019619782f6802f005c051802f00c202a4032809d0da61ae400182b10d41027605282b5013a17640718079848201e4262409d80560272052c0a700570e1c015406581521b341ac8065014902a6314863d0c6e188415a8002814f027436140a58dc6027622b809d0a1d028e151833505ed0276275836906ce038c2ea82b50b8900be09e89030749005e176801700e60a04230843d005e08944c580a0813714741d9408d804a0054080401b80360232049c1790515023e1ad8028811b027417d407b867610aa00bc0170cde005c140833705f601ec14e834901020c82043c5c905f501ee17d801b127901e6274836a80ef00a411c806b86ba111a034c0e30ba1019e15989ca80cb0e1c1be4063926a115200bc01705da02144a8806702c2057c1d2836100ca018c107406580ca03040f9893d00260614080406792a20bb409b808500c6083c03282211279019600c81f280c7067c0f940618892118200bc94f04ea01cc176801700bf02540f9802302810176071805989de0db202ac221041d005e4cc8175002e0282002c40b0009014622684e6809f062c4c0404d880212f2025c2f905ee009c154895b03e100e609e83a6806f04f41d2844504ed00d62888454806706441da403189ca13b41e5402d920e1162015c35906f90036022810280170d4c1d24009878200a2003c0d3126100160f382088007272c22a40018abe00040038003000a002416c800b005a0eb402b809d012611840e983111086217c3e780ab023e059c21b893f0391002e02b83290e190026002805700aa000400480070dd611841d6805700aa1d7c015874f00b21d4c375831101620142002c001000e000c06d80050016000400380bf000b015c17382d905ba2172000c0070abe017c00282d905ba0004451816b001900060048007000a0b6416e805f0002016445a8003023202941b740018abe0eb40278003000a0464291800705b200b402f80c7001201640008165001a22dc0528032801b000c0028119000e031c19681c480030164025888f10f605ac19681db00022202002c55f00060024003805900aa018408b845b001a0eb43ba86ed03b61d9c0028768801b016c02b804d00aa001c02f800d0f620b543de400d8006001c004855f009e017c030803908c2001c196816b0006017c01b80090abe036c4d5845b00aa012c0ed8031001a029c01a400d81260154006808b082a080420882050ab60fd43d787910ef60f7405a806900c500e606d80c7022e00e401b89ab08b6027402d805700aa006c230840f03b6104c204803107ea084c1ee81d7070a11141ac824f05f602342a0831b04a6055c0e584b1092e0172030c04f0abe01841cb853e80c3017c00180c7000e018416a832500aa1ec40b581c480c3157c1c384590a2a1384174804f0006036c4d58537055e14d4159816f0a71017e00180db135622aa02ec0c9021a05ac3b2405388d61162027c3990abd013621e8384806f016402a80370f0900ce0558053054200cc3f4400980060154004804d009e046408d87a6809f0134003805700aa1d5c16f8858809b000c06d80090ff601540038057009a1d5c16e83ad1339013600180090232013402a800301b600243fd8007029a2752026c0550012000c08c804c801726ac4e7400980aa002c00180090f4a001c16a87a1009b1bcc4f380db1355002602a805700161d5c004804d0932013c3b58165023a1ea2027c00700aa0b5c1d687a6809b001c02a800900160b5c3d383ad00aa002c00180570eae031c3b581650211002602a800b0de60022005c00b015602b4051800705ba0b6402688cb118e1f7402f887e809b002c05580a3000e0b6416f809d0126013421d834f009e0c4c0b488dc809f1f541d687e4809b016c00382dd0fae002c05187e30006015c42b80c700b222c438e802d03aa227c0cd808f0126006c00682c50116021c1e481f5092212940d6400b800600b402684710926001c16e800300ae002c42b80c70066239a005c00b00d6014c001805708e2124c00382dd1112215c0b280c7021100ce0b58108801711c4249800705ba0b6416f800300ae237446d8853018e0eb41668884800f016c01980070016157c02789d1075a238a027c55f0006015c02d800b10aa00cc08c8007005a0eb447180af016e002c019805700b62154003855f075a238c05788e502d60c9c38d805d11920a4c027846080bb016c02c88af00aa012c00c821704261364034806500ce23043f0887303be07fc0f5400b800e00cc001809d0126016c02b801b001a076c005805d00c2214446b82e511aa1ba402d805f0fbe028c01682fd00ee11cc02640778146016c016801708fe) (ReplayFast.packedGroup 6 0x26c328431380021534188c39705cd00de000803712b6079417d41af800203d40d7414b8356052a03cc0e100f10c1e07b8307126d0c3e06f802a861b112c2038460861303dc1bc4307888a0de2181c1b5126d0c0620789a4810b021402bc417041d000600080570aa90bfe19d8034853710444d241e9888a0bec0f48276833f0a6c1c0411f823e067a17ec44705f70d841af802881a303440064103801a040c1ed42f9866e0aa20dbc3b7036d09ce0f3894481af05d413980d6802f005c4a942f386b20dfa0fcc1f90df90ad6222835506ae05a449b402b856a00ac4dc41b7836e0aaa176c33b07690ade06d82b685d7264c1d942e99216040a165c2cb0b1e038c2bb42e7875e030c1d9424785ce091c06f80dd0c590b9e2ca856f01c615f204dc391013626aa172c2b705c7036c23242e1805a16ec071866885bf0d644a788f906fd078619883a283470b240c7c8f9129d026e04d894e82b710fc22281a28187030c0f0408982b6022206ac00701a906060c781808467264422a413781be145a018c44b139900b61198137006218ec016833b076a186c19e862105be05e411983870a92152c0f889490c2d0b7e2d78630805b00c431d8233070e00b2119c3af076608cc2a4854b03c30ccc4ca4031806215242a58233076605c40f04031806209643144031806204de1cb863c806300c4310861b055e0e642bd83870a92152c22b850f09d60db431880df129e16c409b894c80630b8431e82df00620e1c30b84530a32135c04980b685c30e5c01842df8a96152416f85490a960ed41a2834d03a50b7e0cb818903c10b76119834f075d0b6e21181d283e7101c0f942d98356260a15ec2270529004e009802301f907de07a80e9001106fe023851e82c307ec0fb8896808301140208160811f0344047414392aa06fc15540b9819a050a044c0b9007e0222106c40b03ce08320dec0f50379097e07a8966849b0af41bc40f18456097c078824c85af05f44a442d5836a08d20dec1bd12cd0b36012801501f50b2e16585c701ba1892165c0df01c216b2161c3bd076e0fd215dc3c3023d0ade1ca8964855710541ed42a98816079c20142a380520f140f482a185e2246214cc1bd01f2093a14bc30b12f2005403241f3876e0f6a0d1c1a303e50a4e1248521008a03f2081c04702050a460ba827681af035c0a0428f839e246a08bc0f7022d072e20982bb039507e60fc81f710290a364cf807180e201bc4b7423b804e009411d409185760244101426d85da0e8a0a2c07100e60512130c1b50411094e0c883b2848f173407085b2848706a4480419f833e00a211ec2f1007108e61ce837a817f02fc13b4237819a03441d2423584ba2472119c3af01860eca0eec1dd052900d601a842e845305d413a80d8844b025404f834e843b102c030403b8076077a10dc2f1075108560d6802901ce092a109c44506fd084621589c10795081647d837482db0bcc1d1405b82da050202bc05b00ae0d641c2420388262582100c409138d03560bb80d4805b00b42154035806a14120ffc047058507f6118824a83eb08640a783d083e3065c0e941eb928211520f1c0dd1361078620e80a083a709f405041cb80da01cc18f41c982220dfa0cfc19f00d5071e0c88162833b1034391419b857e0672080c047020104ee09d819a82e708b412540d382e6034c08941c5826e0e920d7c0e9005106b611782310051067615c819c833f08cc11a8028833b03dc4e2824f045e00a2067c0cf01a2111a0a3c187014201f40a3419b86c20e920bfc35f05ed059613689ba809f013c1c4838d0b15013e49086a0801f0074007401984b209e40278019045a25440bf40198336013c00c816502ff05fc3184165803210a4227816500321b1a0cdc9510db62544027812b00a6180a0c2c1690491014e10c805282730ad409c41838732062c1d9400f801e040408b4181831608f2027c95104fe1b741cb89bb009e0ecc0c7823c82730acc34e404b856a0acc34c401f86920d0c0504019803e04f40848281007200640258911027202820bfc9af098e08fc0d5860282f7111c004c3bf001105ae15b837882d306c40dc802882cf0d6c4c641658db6115c487850f0d7a13ac4db415792a21b1a0a8c2b10005053e27f84d70511053607082408297260c281413985da0e9a098c9510da904ae4a886908253038402c412188da1352076c26701d9047e1ad8446823b0864216411b86b2111a045c15d02c202e404540b1843202c200fc06f003e042208cc237047200a208bc06f00da0582087c29d05ed03261a880c8821b038c120410b81c61702064c39306e9031e0d48488816b044c1c24017821602d400b844d019211842068391018d042e0648016821307b413b40c9889a243a063c35306ea25cc14e80470589006e06d8240802f005c00d86c6816311ac22a407f842e02c200dc3f3002e1b7400b80c70c62006c095841d05f60aa414e807f06fa0e1c034c0690a2d01fe2078461087e0a042a9834b00fd031e00b80b5883a0be2057c2b505661a6a024c049058d029e15a896c802f005c207845f014d012e01b83370095029e20e82f706620aa41d28273088d00ae05384fc802f1c8c05a802b002e02ba05ac62900571c8c0178017005616c42d280a90ba900ae0158017018e09e417680730192018405a40e58356)))) (q (q (ReplayFast.packedGroup 6 0x12ec1f18382834f116428b850f09ee1b3426186b8816b07340d34067810e06d4027896700e203e411682b6809f0fa40178259009e019a051c8f3014602d206bc44501ae0e92043c3e9010d07fe223829f06e207fa043c3eb010d0bae15982b10cb9089e1cc82ea810f021c115825d039e246c12c804f04b209fc033802e831b1454236811c801301c400440678cea114c0338668810f021c132842504f20c0c1138295031a06fe17e8306810f09641ab81bf084a08b41408071089e118420c801f076a0b1418d808706b20e6a0dfc22d089e147c0df81b912cd0cb6229851508da10ac19d83b502f207ac2df8589065a1a321abc28502ea0c1e4a7866e842b259c0eb81728367099c0d681b283cb116428784f7079619d20e0c1cd03c906ce10a8023029503de07b830706f207040d94345884a0bc20f2c1e5034d0cbe10f832e85fb035c0ba8105049503d607a81b903620bf205ac34506b204ec05a40f58492094407a81ac85fb06bc0d6824a845f08bc17e4317871e078a15bc9c5062d06ce0d982b6862f113418b434f93861b52130c95104c10cc60b489668013099c227822d096e05cc0d881b901ce0024198434d871e0e242c841e1888207821a5c1bb04690d261dc83bb0669033e48980ce868b0d640e24341889a0d4c223433581f20cd219fc94b01410ce60c982ec866b03ac01440f1837203c2198c08f088d05ee1ad817a857b065c15e432f84d60652196c38d026d0cae120802c86530ef4028401b803626aa193c391124d0ad608b82b4864b03cc4e1432381c6119218fc97100590c6621080a0802f106c00b431786a205ea18ac22101410c4e1da822505090c4604b809f03310c0e4cf81d280ff08fc12081a901b601fa042c22d060501fe4c3807f010908f61788187014202f40b140998132027c0ba8171047a0bc418a815e85fb004c12742fb883a074a000c00105f50b9e00082e6823f000408f42b580020ad2061c00101850b6e00082da828700040a1408f8002023a178c0010a850026000800882f700040bd41f7800207da176c001132901de0008076840b000410241d38002074a0f8c00103e108560008214835b00040d6419b8002066a00fc001003d051e000814682d300040b441198002046216fc0010aa50b760008996858b000449941878002061a161c0011299028600080a08053000401442b7800223ea151c1a902150a860008310808301c4020428b845a099c4bf428984ce05ca0e8c0b3127607420bfc3a502fe0e9a143c00105062532130c359038a0a1212ac0d9074d08f6000809f044a150a119c1a901b6258a114c001084a01ec2a141e9814e256209ec2bf0ad60de2085c267096d0106000813d0082256c07a81e880970bc41508229074d00be017804b006f0e5c083402f809600bc01ac387020d00be01b82330d660964350804b006a115c28784eb06ce0da406d810b0d5a103401785c101c600b40dd89668217036c01a8901015e06a42078967005e042c016403784661acc12c86a10a2e012c01a89510b82038c01b802c8467012c01a841f04fe041c1cc806282731a8c09c86ae8423106c0b6c41f07e9022e00082fb02da00a2020c967045a04f411e804112be022a0dec44107fe0e8a09fc001058a086c09f82a2831f0ab44e5418580021272083c001128e0b9a05dc41f00c500de01a804b0176113c1168071006e061408386850a0219ec227826907e20924125845d0d0206e406d838700560484075867c820f02ec01a827f030a19040c784550a1a132412a81070592012a0c7c037006a08b4227804b077a046a0c2c035045a06142288037089e012c161811a830b00dc01a822d089e0a0413f804b031e09a412589a1019606120c7c037006a1ad40c78217043217d420581e704c1063e35a828909aa11b4216418586b20e14223842307cd00de358803504fe190c05d86830096063c35980370b16099c0c24037806a01c41088289051608640be85f30b8206f401b421189a6135c26589af04aa0e1c08382f2831f09a40c2c035045a09244bf81d50be6086438b414b80020612090c001036205a41e182fc81df052c08e404b8d4e108c05d867f01de1aac0c786a9009626ec00081790d4e00d40ed81210be209cc0b88932824302cc090811c8097063c35480ef0d5600042ab803507e21a941cb825907621a7c140833b003e012c108418f81de0fcc35540ef8d4e03bc20d86a881df115428a846d017619fc35380350466047410b85f10816079c00282610352122430c40bb84f200d2031c94f01a60b2201ac001006a19142a6865700c6196c21181d30176151c1cb82dc8177018c1f9865a80c7195c3298063031e107c16440638cae018c186865480c700d432280630c1a195c22a890101ca143c0d485e109ee102c4ec821f0ca202144dc864e80c700d4322806308a6026e1c3825280c7195c4d284070caa1024327850f09ee260c1e589b903520ab41838650806b195c04d860d089e0c4c32d803508c225ec20586590bc2018c059403582f2026c30683130cb6113c32b846112f6102c32c85e104320bb401a409b81360c4c32d409b817603bc04d40bb936a15fc05d80e3030616d205dc653136a15fc14389b1070e02ec17540ef8ca619441a982b713620e1c07782de856f0adc328409b8626196c329857f136a) (q (ReplayFast.packedGroup 6 0x35205dc09d0115024e48086c50b2e04dc2e7402b84ce02ec09282670126036c012841f00560e1c25d82f5070500ae22785010056145c2e382d70b1d00ae01585bd0d0e0c3c345412584ce02ec1338025024a049e1a6802e824b1a3c4a4859702fa173a091c17d02a5042e28b868a821301d40d280b98212042c05c411d830a0d02085c1ed052103ce1e081c081bf08b403881b5000a079c1108291063102ae03883350661026607c82048057161c2c2802b0b0501ae03586cf055e0acc360406b85620acc35d404591fe19b201ec2ef12310096132802503b20094128803d03b9009613d804504ca24b4227846101be0264022826504a60e644d480f5057a00941ad80a102260b3c1c2404584f609940858295032e011414682fa808b02ac132828d0216065414a818901e60114125844504620e1413289bb037605a416883f4808b042c14680ab008a09940ca8295031203cc4dd81bb0362023c03583f482170754055406b80d60e12055c2650156099425b81be81570af4055406b889e042c022824503620f84035410b87ca077a065c0cb06fd03f61c2812706f903ce09181fd0225037e21c803280d701ac0bd80288197027c0654091835a0242055c42301ed024e012801501f9024619a824a80ff0a0c13f8255066e0bdc0bf8055804a050200cc01900fe01540498226810f169407185fa80ab00b4079805508aa146426b851508da119406f807f01220fbc04380e303a21b42043c1d10bad0156016805508ca036c06f85a501c6021a03fc055003202ac03f810b0cea182422a851909ae1454236811d06020744370411d8daa0c9422a850f0d7e0494144410b803201fc0858455139619bc1928669056600ba085c4550a1e0a8c4c1407f88aa143c2608055003200b423280db00fe042c2ea810d069e1b32085c46501b6115428784c101ca16940868087935617ea03fc07f08ca036c0c589750daa0394301407f88aa143c26082070bd1019e121896680ab01fc033807f02de00b406f807f00321194043810b01c619a4016846501c612240d4841700aa1b1c23080d7050210f413682de8217021c2ea85cb08aa143c4e485c0810f0b94016407f810e01fc20a89a480ff11542878087003201fc35f86610d7a260c0d48967021612da03fc4550a1e021c00c807f09ee0a2c08e412581b601c409286cd0a2e04ae1c382e6824b13dc4dc8202823b19a44dc8674821704bc09282f2810f037c048803108aa143c260802d0216090427b8087021a080c3664087810e17542e583650795024604884548217171408686b881e7037c2df8019005a119406d80e30d22270c34640df83060062057c4550a1e13ac1b382af005d02ae00c855101470e6417340938376042a044c2ad12d5021606b844680ff03cc13389bc80eb09dc14880b8803300641c38075020e166203ac019071a01d412c868d0b9605f40f5407580320e3403a81570cd101d600c838706a2137c1bb82e30059011e4848384803300640cd8259065a1b442d081370bad00ee22883f48033011c0cd803b00ea013c00c81bb03950066229851508da0064304811d0dc10066229851508da006433b811d0bd101d601d80470336114c28c84d70a1e1304016824101b626ac0a680ab03420fa4049403b807606d4027819b039500ee02384530a32135c28784c108a209c4016823f035201d420a83e9122e00ea03ac4530a1e1304023802d0a32135c03f80850342028c03a80af0d8d021606f80890109037e22980918a1e130400d802c80eb114c28784f7079604c40f240478336114c28784e3098213dc2c48697025616fc4d6802d008e17bc09b868d064e0ab41e5869503760244344868300ea0732023c58908a6143c260812b0b7e26b4016804f03361a5c27581b5008e10540a1868d01be1a441b682ad09160aac0ed8443041e25a401f823701f9050e0da844f0aa20d440a182b907a60afc0d68446808f113c229850f09ee1a541e582ad064e1a340f486890d220d64326822d12ce011c07e8913088d04ae095864c8337069c0ce8209042609641f782170446066c33a4223868e264c1da421788a6143c275849b0602021c10b81a912021b3409b859e842f08b411789670212036c099836902a605f42c9421387de069c0ce8559042604c433a4213889e0064487819b833619a2104c19d009e018c348419d834e114c28784c1005a090406d89ab029a02ac0ce81a0829b15cc0a685fa840f02ac33a420389861a82043c0870ba9033e06780fc834f0a6c0d3419b83d21982042c19b010a0ab40018674834f114c28784c108a200b411f81a907d6069a0e5c427013e072a0e6c33d0609024e213833301260ed20e5c333050a0ed40c084b6834f09c4111841100750686366814d0b3d066e15a8308811306ec044403b8412083c0d0803a8123080c0e583490121050e4e281430556110c14c4117928e0d1207bc27906050226044811701ed05ae1aa816a82ef08ac149415b873226120a1c9bf0285022608b819a810f17140f485ca809f113c04388fd010e013c133897f137a0a2c0bb821f052a056c044820682ef021c027826712fe0a2c16a8399050a05dc109404f810e013c033c4171349015620b808100a9011e20b8083008e083c190821705fd013e04383e9005e06d4027896701b612dc03381a7070e) (ReplayFast.packedGroup 6 0x640438083011601ec22a8489035200f4022808508ca037407180db01ca000c15685f9047215c2042c51508da0212022c07500d600640458083091206a401e84550a1e130423280db01ca021c1e48545008a18140b5835312d6093409f407b88aa0394244850f0a2a06a427b846d007a169c2d1895700f5022e045808300d6006403a897108ca037407180db0006160415682390cc9022e035801900ea25c42dc408380d6021c03a8019010625c43198901035200f4044c6150162176a042c18f00f701ec486408380d600640428074807b079c1068083010200f4036811905220022043c08b00d7000403a806b082e276413c806b010e02241708464811309e403a804b082e118423286e50b7209ac033408780d600b413c807500060ab430884170402269c04082da80d7021c048806b01ca119406d80030112180a035c06b00e9024603a8087089a1404016408784f201d44cf809101ca04ac2f3804b010e26c2048c075005a0216025861080ef06ac2f340758486001600082590026001403a839900ee041c22a850f098218bc08686c480ef041c2e740758026001403a403b85060022002c259000201dc002827f0b6e183c23280e30cb90076226835303c20212002c077000200ec00284550a1e126c00182ad0122119406d837b12d60e1c1ce801c8123184c2d5861f001625ac4be813301b60e740918574800b01dc01d8019000600bc00082eb0566157430e86b701ca078414085f705f20c54002408f831a176a045c41b003101de0a8802e80a709e42f1404793ba014c13c860e803b00742e1403b84b2056c01d804680eb14bc23286270af20e3428b403b883e01c4009803a80e310cc20e8279133e07c41da406b889a140201ec3c3007901a6037833e80cf0524165405580aa0192029c2b1005d004e1f4801280a324ac1da401380260c341f7827f084e0cdc479866e808f0004016856d08c9010611281408027011c1c380410026094c00c40138026011e018830d008e006413c866e809b0ed4114892a808f0104186801908a6143c000804701b61304195404783220ed40e3829711e501162fe810d0b4d0106020830d04b20e1c083802f07121b1a020c259061a0004225804101ae078408d4041805a01a4363401d8c3e078c2c64013828a04aa004c42301410006000804100e2013400083ed008208b40388001089e059c0048013003a06d407981af12cd00762278001008208b40b380710012004c07a8281003a259c12f81f7035e02d4212818104ea0bc40af801f12f10076020807103ae03d2004c94f0012113c020822d06b20004069804680270004020801d008a004c06f86dc80270104116844f0002002420f8012808b0854020400980020024020c00107da0104022894700020136115844f04ba073c12d81670222052a020c025008a253c0ba82848003000413489ba8053007c18e40018002113c48783f502de00060008041009a05cc07484b7037206c411680ed00e203d4227828104fe044c04782a507090006020804d096e06e403881b100a200040dd8173045a113c029844700ce033c01483c680cf06e41168071089e0274090405380a2010402684b7037206c41168071089e02442e488f280a3010402684b7036201c40b981b9011e08b44bf80b900ea113c22383fb08c1013e0358138809b013400e841b07e619e2026c041137601341a583f4809b00944c9831280270424273801301710106026801d008209a425d82c90db901360eb8267049e08c449882c903ae01044b3866e808309a420d804107e90116339801d803a009416a80190816269200ec01d0696007401280190083101c4d2402b83f2204a014c2a701f9007600e84311349008619b8254803b0134115801d009e0134015801d00820e1c1158521046a06c4022802900420f1c02840458056013400e82350362148407580f90456011402883c3030a02ac2a7403584fe153a014c0eb01f2113c014829f01310076026827f003a010401a866e803b013413f8041009a08ac015844f00a6019c01a82bb003a153c07a401d809a00ac03b801d02ed01de0268041036206e41c3822b089e047c0b484410391019e11a804c80a70134115802b089e019c29080e70576153c0a54041809a08ac020803b009f0ca4027404587be0472020c041083e013a020c04d04fe0104026822b005609240d4804480830134115802b008209240d8844f00a6046c05288f28083013413f804d005601dc020895880ef01dc026802b0a4208dc0bb4077809a09fc03b404189ee13ac33683cd0466010203bc04d045600ac147802500ee1164338864b031a179a03bc04d00ee0a0c26e825480ef0134033c0f10456113c15d89470365014e4a3813b01ea009c00a808a809b009400c841f007500ae12c802504ba006420d802a80830da4332402b84ba009400c802b04ce0104093804d0cbe02bc3334041809a01041c381070ce2179c058864a808326bc22b84d70a1e13ac02080530c8e07a4324405388ae1454236805303a21792029c45703d206342f1404d803210244d2404b837a012a020c663136e19aa015c41b00e200ac020812b009a019c01280db0216145c2fc80b10d910136012868f0dae014c300402b889e099c1168071004a00ac4b381a9036206e405d8093070e0aec03b8905009a))) (q (q (ReplayFast.packedGroup 6 0x9cc110806f00090026036807d002d001609a80088007000c0028031001a11440b68012800709fc0068003000a00c42288001001e002c141802d00b60fd2007c9a3001d00160058007003200bc00f84550a1e001400e8021005227243004029800e002c22a80e5031a1a3a00ec00b00020072002c0070016007c002845480430c34009401f801a0064000800b00260c34019401984fe008400c401d811e185200cc00100160072006c00d0836004a006c00b006a0a1c001c00d0006000400c800b04fe05bc00ec0370c2201dc336400d88a2004c108816f00050016022818d0bf1000e00080070032002c2288043000a000c1f780890019000e00180010c5d001613f800100090066015840b00320a0c2118047136605bc01d801f01020ed4190802905ba0a7400e40478002006413f8005801600140d4803789121842015c02b04fe006601880030002002c3178003001600da009c019000f001c0b780128057002c33740138026001a00ec0490039001e13d8007001600aa022c00b0d15010e063800480830fcc008403f87e218ba01cc3f10b2d004601c80010c6600bc00886c9056600fc137859a807f0e2c0944039802200e401ec561054100e601c803f005e0acc008803d04de01e410e8598807f00e4008803d00020874318403d800200fc01e85db043200bc159814f079500f6017803f0566010402184fd09d209bc01e8570808700bc15983ca808300bc15981f4807f000431280ef0bf100e60088039005e00040b2868b0c2a17b415980ac8073059410e869080230e4c1f68010806f1b1419185ce806718cc30280e50dad00b604b8146805709e433640278152181a012c0e1114d008e005859c804305bc00940178502002200ac0170029007616082c70086015a00bc2cd01fe0b4c1a880ca802b03fc1a8837c802311744b28351019212ec0cf400d805a18fa005c259002a00340838387083e00944a3800b003209fc019817912921932005c0150042002c01b8001001a107c212894706b20e940ba80a1003e005c1da8339058a091c00e8027009a07bc011801102de070c01585ea804f009401b8947001a109400a83a502ea007c1da83390042035c005800104fe09c4381839a803b008401b8001128e0034212801506b20e940ba801f076a0ce412380250016007413f88fd04e21c0a00ec01506b2003420f8947074a05d400f8425076a0b1420b80210142005c02f820a802b23cc0068425083e05fc010807f004a05d414289470142005c00c8989003a078406b800b006e000417b810f017e009c00a8039076a0ce412382570e0500e6225845f017a013c10587050e321bfc0e18161008d0086005800d128e10940c3811711e60084185816280430034005841f084a251c0bf81750479002e000800d0042002c06b80ff089a0d4c1cd400b801600941304021928e028a005c947050609fc005801f04b2028c000800d083e023403288f2801700040068425128e0ed408b83390a3a002c07f4017818203141da400d928e028c0318017076a0a0c4a3827f0666003411e81a2801b005c1da8237004200e420d804b007e0104035801707660e7c00640418082002a006c0010042005c01c804b083608dc1d9839d05d20034022403f8072008400b804b083606f406b83b3007e10f41a981ff00d600041cf80d1008b07cc1fa403f807206f401080d7007e1124223403f80720e8c1fb89a50042005c025827f083606f41d98237007e021407d813d07e900fe1ce810307e900e600b83b5007202dc1a184268073005c1da833302fe005c0ba8069084d008600b83b506660d641d183a5038a01a402883f708c2018422583f4802f251c01c801702aa0e9c19b8186802f009401089930072000411b8025020e04b418880ff008a005c00e803f084d008601c828304fe0084082800b00d500e64a3803904fe01540c381a2804309fc14189470316008419c4055866e23ca01cc947054200e40b88001004a106c00c8947083a0b0c19c828504e2005c1238703122900e601c819300c500e60b88055004a251c17680c3066e0a141d7803903320e7c1fa405591e60fbc4a38337030e109c22583b700e900964a3808303e200941da808304f201ec04a8547010e107c02a817e810f009413c81a280f7020c07b402591e60ecc4a3808304fa08f41da80f7018a24b409780250a8e078413d8279010a27641a083f700f502161da808d00c6107c032408381060ccc1da4083813e09e40c8802080f708ec17b403f84020d4c4b5803f0435015602a80d880e31674365838b0d5500b6016830d00e101d606b811a80e318e401782590c560e2422c850f014e18cc18f8622807f00fc066815901f501ae00080fe808b0dcc080402b808a00aa023c0470bbd016e21282830141014e4af84430551013602d83a4806700cc1da40478bfe038c2d440458dfa07e40fd8822807b0e2c42040338506007a003c001000e000c4d480330a8e0d0c0e940078006026c001804500e2116428a846d000e06444d4832f04f209f401e8662800f01c422c850f0a2a11b402280a7043e000c0c889a9065e24b413c827d000e0964335804d083e108c1648146808b1164287804705b2014c023825908b2143c05382d904f2179201ec3b5009a0ccc20f8063028d001e25d800702b9000e000807500d6) (ReplayFast.packedGroup 3 0xe4001800d0082008a001c02f04b2003c0008007000618d2003c011062e001c156811500220004033800f00e2016436540078022003c00380030d261b2c0be802509a2002436c83ef0dbe02cc30381b70db90026008800f0006045403880090d950046008800f0ba600041c784570a1e130400d85ac8023003c2e98001071e16b400985170b8d003e007801113560e5c000811507da098c00a4011802203740008397022a03fc01e838b0e15004600083f3002200fa007c041001d004e06e80e10b8d001e003816504f219ca007c3f10b9d003612c800280130acc02e4005801209cc110800500a601cc00b40058012)) (q (ReplayFast.packedGroup 1 0x1594150400387e20006006800100061b7400286728003000431a8007004e1b62003c30d0db9000e0068003000e159c051400784de000e001800d0046) (ReplayFast.packedGroup 0 0x2c00180010082)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14937 : (runProg 6 (evenMask 217) (s14937,get4 s14937 0) p14937).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h84 h94 h100 h107 h110 h112 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u111 := (R u127 (R u112 (R u107 Z2433 107) 112) 127)
  have u48 := (R u112 Z2454 112)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u112 Z3293 112) 126) 127)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have u119 := (R (R u127 (R (R (R Z3258 u111 111) u123 123) u125 125) 127) u128 128)
  have u95 := (R (R u127 (R (R (R Z3260 u111 111) u123 123) u125 125) 127) u128 128)
  have u87 := (R u119 (R u95 (R u71 Z1175 71) 95) 119)
  have u31 := (R u95 Z1553 95)
  have u55 := (R u119 Z2825 119)
  have good : Claims4 f s14937 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z7048,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1112,(R u119 Z2758 119),(R Z5286 u45 45)⟩,⟨⟨Z289,Z7436,Z289,Z289⟩,(R u127 (R u95 Z1595 95) 127),Z3375,(R Z5592 u100 100)⟩,⟨Z490,Z1937,Z3823,Z6074⟩,⟨(R Z783 u48 48),(R (R u107 Z2239 107) u123 123),(R (R Z4818 u29 29) u45 45),Z6807⟩⟩,⟨⟨⟨(R u65 Z30 65),Z7102,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u84 Z1220 84),(R u119 Z2863 119),(R Z5369 u53 53)⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z7539,(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,(R u65 Z1695 65),Z3471,(R (R Z5668 u53 53) u100 100)⟩,⟨Z561,(R Z1976 u110 110),Z3881,(R u61 Z6611 61)⟩,⟨(R u65 Z849 65),Z2339,(R Z4898 u53 53),(R Z6840 u28 28)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z7192 u28 28),(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R u121 Z2961 121),(R Z5431 u100 100)⟩,⟨⟨(R u71 Z368 71),(R Z7645 u28 28),(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1759 u100 100),Z3564,Z5741⟩,⟨Z646,(R Z2054 u48 48),Z4058,Z6735⟩,⟨Z910,(R u121 Z2548 121),(R (R Z4998 u53 53) u100 100),Z6886⟩⟩,⟨⟨⟨(R Z162 u20 20),Z7272,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u84 Z1425 84),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R Z5538 u29 29) u53 53)⟩,⟨⟨Z456,(R Z7748 u28 28),Z456,Z456⟩,Z1831,Z3656,(R Z5857 u53 53)⟩,⟨(R (R Z703 u94 94) u110 110),(R u121 Z2128 121),(R Z4560 u45 45),(R Z6769 u28 28)⟩,⟨(R Z1044 u29 29),(R u116 Z2642 116),(R (R Z5223 u29 29) u100 100),(R Z6994 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z7071,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1124 u94 94),(R u126 Z2806 126),(R Z5299 u53 53)⟩,⟨⟨Z295,(R Z7448 u28 28),Z295,Z295⟩,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z3385,(R Z5604 u53 53)⟩,⟨(R Z515 u43 43),Z1953,Z3830,(R u61 Z6151 61)⟩,⟨(R u112 Z794 112),Z2256,(R Z4834 u53 53),Z6813⟩⟩,⟨⟨⟨(R u65 Z34 65),Z7122,(R u65 Z34 65),(R u65 Z34 65)⟩,(R Z1232 u87 87),Z2878,(R Z5378 u53 53)⟩,⟨⟨(R u7 Z338 7),(R Z7549 u111 111),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u65 Z1703 65),Z3495,(R (R Z5684 u45 45) u100 100)⟩,⟨Z578,(R u7 Z1990 7),(R Z3959 u53 53),Z6713⟩,⟨Z864,(R (R Z2346 u110 110) u125 125),Z4935,(R (R Z6845 u28 28) u111 111)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z7219,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1336 u94 94),(R u126 (R u121 Z2992 121) 126),(R Z5511 u29 29)⟩,⟨⟨(R u1 Z398 1),(R Z7690 u28 28),(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1764 u100 100),Z3572,(R Z5765 u45 45)⟩,⟨Z652,(R u112 Z2071 112),(R Z4298 u53 53),Z6741⟩,⟨(R Z940 u20 20),Z2560,Z5015,Z6894⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z7284 u111 111),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u84 Z1435 84),Z3328,(R (R Z5547 u29 29) u53 53)⟩,⟨⟨Z472,Z7798,Z472,Z472⟩,(R Z1844 u52 52),Z3696,(R u61 Z5959 61)⟩,⟨(R u7 Z716 7),(R (R (R Z2159 u41 41) u46 46) u58 58),(R Z4678 u53 53),Z6782⟩,⟨Z1067,(R u116 (R u84 Z2696 84) 116),(R (R Z5231 u29 29) u53 53),(R Z7013 u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z7082,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u7 Z1132 7),(R u126 Z2813 126),(R (R Z5332 u29 29) u45 45)⟩,⟨⟨(R u7 Z317 7),Z7468,(R u7 Z317 7),(R u7 Z317 7)⟩,(R u95 Z1638 95),Z3418,(R (R Z5628 u45 45) u53 53)⟩,⟨(R u107 Z535 107),Z1962,Z3860,(R u61 Z6319 61)⟩,⟨(R u112 Z800 112),(R u112 (R u107 Z2269 107) 112),Z4862,Z6821⟩⟩,⟨⟨⟨(R u1 Z39 1),Z7145,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u121 Z1271 121),(R u119 (R u116 Z2905 116) 119),(R (R Z5393 u45 45) u53 53)⟩,⟨⟨(R u7 Z342 7),(R Z7592 u28 28),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1724,Z3503,(R (R Z5702 u53 53) u100 100)⟩,⟨Z591,(R u71 Z2010 71),Z3990,Z6720⟩,⟨(R u84 Z892 84),(R u112 (R (R Z2502 u110 110) u111 111) 112),(R Z4948 u53 53),(R Z6860 u111 111)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z7244,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1340 u94 94),Z3071,(R (R Z5522 u29 29) u100 100)⟩,⟨⟨(R u65 Z422 65),(R Z7709 u111 111),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u107 Z1805 107),Z3615,(R Z5783 u53 53)⟩,⟨Z663,(R u121 (R u107 Z2112 107) 121),(R Z4456 u53 53),Z6750⟩,⟨(R Z969 u87 87),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z5032 u45 45) u53 53),Z6910⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z7346,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1443,Z3351,(R (R Z5563 u29 29) u45 45)⟩,⟨⟨Z480,Z7818,Z480,Z480⟩,Z1905,Z3756,Z5986⟩,⟨(R u95 (R u71 Z739 71) 95),Z2171,(R Z4776 u45 45),Z6787⟩,⟨Z1074,(R u116 (R u84 Z2707 84) 116),(R (R Z5250 u45 45) u100 100),(R Z7019 u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z7090,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1197,Z2821,(R (R Z5355 u45 45) u100 100)⟩,⟨⟨(R u71 Z324 71),Z7505,(R u71 Z324 71),(R u71 Z324 71)⟩,(R u1 Z1672 1),Z3430,(R (R Z5655 u45 45) u100 100)⟩,⟨Z548,(R Z1971 u110 110),Z3864,Z6502⟩,⟨Z805,(R u112 (R u107 Z2275 107) 112),(R (R Z4879 u45 45) u53 53),Z6831⟩⟩,⟨⟨⟨(R u1 Z45 1),Z7153,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u121 Z1280 121),Z2920,Z5405⟩,⟨⟨(R u71 Z362 71),Z7613,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1746,Z3521,(R Z5713 u53 53)⟩,⟨Z631,(R u119 (R u71 Z2022 71) 119),Z4026,Z6726⟩,⟨(R u84 Z904 84),(R u121 Z2541 121),(R (R Z4971 u29 29) u45 45),(R Z6866 u111 111)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z7253 u28 28),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u95 Z1379 95),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z5529 u29 29) u100 100)⟩,⟨⟨(R u65 Z431 65),(R Z7741 u28 28),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1822,Z3620,(R Z5826 u45 45)⟩,⟨Z683,(R u121 (R u107 Z2121 107) 121),(R Z4490 u100 100),Z6756⟩,⟨(R u116 (R u84 Z1012 84) 116),(R u116 Z2602 116),(R Z5052 u53 53),Z6952⟩⟩,⟨⟨⟨Z269,Z7378,Z269,Z269⟩,(R u127 (R u95 Z1583 95) 127),Z3357,(R (R Z5582 u29 29) u53 53)⟩,⟨⟨Z486,(R Z7834 u111 111),Z486,Z486⟩,Z1921,Z3778,Z6002⟩,⟨Z758,(R Z2187 u110 110),Z4793,Z6795⟩,⟨Z1082,(R u119 Z2749 119),(R Z5269 u45 45),Z7042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z7061,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1114,(R Z2770 u125 125),(R (R Z5288 u45 45) u53 53)⟩,⟨⟨Z292,Z7437,Z292,Z292⟩,(R u127 (R u95 Z1598 95) 127),Z3378,(R (R Z5594 u53 53) u100 100)⟩,⟨Z491,(R (R Z1949 u46 46) u54 54),Z3827,(R Z6130 u28 28)⟩,⟨(R Z784 u48 48),(R (R (R u107 Z2240 107) u111 111) u123 123),Z4827,(R Z6808 u28 28)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z7107,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z1221 84),(R u127 (R u119 Z2865 119) 127),Z5370⟩,⟨⟨(R u7 Z335 7),(R Z7543 u111 111),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u65 Z1698 65),Z3472,(R Z5670 u100 100)⟩,⟨Z573,(R u7 Z1981 7),Z3895,(R Z6618 u111 111)⟩,⟨(R u65 Z854 65),(R (R (R Z2342 u110 110) u111 111) u125 125),(R Z4929 u45 45),(R Z6841 u28 28)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z7194,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),(R u121 Z2962 121),(R (R Z5450 u53 53) u100 100)⟩,⟨⟨(R u71 Z369 71),Z7660,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1760 u100 100),Z3568,(R Z5748 u53 53)⟩,⟨Z647,(R u112 Z2058 112),Z4082,Z6737⟩,⟨Z915,(R u121 Z2550 121),(R Z5004 u45 45),Z6888⟩⟩,⟨⟨⟨(R Z189 u100 100),Z7273,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u84 Z1429 84),Z3317,(R Z5539 u29 29)⟩,⟨⟨Z459,(R Z7749 u28 28),Z459,Z459⟩,Z1833,Z3672,(R Z5858 u53 53)⟩,⟨(R (R Z704 u94 94) u110 110),Z2136,Z4566,Z6772⟩,⟨(R Z1046 u53 53),(R u119 (R u116 Z2645 116) 119),(R Z5224 u29 29),(R Z6996 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z7072 u28 28),(R u1 Z18 1),(R u1 Z18 1)⟩,(R Z1126 u94 94),(R u126 Z2807 126),(R Z5308 u53 53)⟩,⟨⟨Z296,(R (R Z7450 u28 28) u111 111),Z296,Z296⟩,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z3388,(R Z5609 u45 45)⟩,⟨(R Z518 u43 43),Z1954,Z3854,(R u61 Z6155 61)⟩,⟨(R u112 Z797 112),Z2257,(R (R Z4845 u53 53) u100 100),(R Z6815 u111 111)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z7123,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u121 Z1265 121),(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),Z5379⟩,⟨⟨(R u7 Z339 7),(R Z7558 u111 111),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u65 Z1704 65),Z3498,(R (R Z5685 u45 45) u100 100)⟩,⟨Z583,(R u7 Z1992 7),Z3974,Z6714⟩,⟨Z882,(R (R (R Z2426 u43 43) u48 48) u63 63),Z4941,Z6856⟩⟩,⟨⟨⟨Z88,Z7220,Z88,Z88⟩,(R Z1337 u94 94),(R u126 (R u121 Z2996 121) 126),(R (R Z5513 u29 29) u45 45)⟩,⟨⟨(R u65 Z415 65),(R Z7692 u28 28),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1771,Z3575,(R Z5766 u45 45)⟩,⟨Z653,Z2072,(R Z4300 u53 53),Z6742⟩,⟨(R Z942 u20 20),(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),(R Z5017 u53 53),Z6895⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z7300,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u84 Z1437 84),Z3333,(R Z5548 u29 29)⟩,⟨⟨Z476,Z7799,Z476,Z476⟩,Z1871,Z3708,Z5962⟩,⟨(R u7 Z723 7),(R (R (R Z2161 u41 41) u46 46) u58 58),Z4745,(R Z6783 u28 28)⟩,⟨(R Z1070 u87 87),(R u116 (R u84 Z2699 84) 116),(R Z5233 u29 29),Z7016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z7083,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1135 7),(R u126 Z2815 126),Z5341⟩,⟨⟨(R u71 Z319 71),(R Z7471 u111 111),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u95 Z1640 95),Z3422,(R Z5630 u45 45)⟩,⟨Z540,Z1963,Z3861,(R u61 Z6323 61)⟩,⟨(R u112 Z802 112),(R u107 Z2271 107),(R Z4864 u53 53),Z6822⟩⟩,⟨⟨⟨(R u1 Z40 1),Z7147,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u121 Z1276 121),(R u119 (R u116 Z2910 116) 119),(R Z5394 u45 45)⟩,⟨⟨(R u7 Z343 7),Z7605,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1726,Z3505,(R (R Z5703 u53 53) u100 100)⟩,⟨Z599,(R u119 (R u71 Z2013 71) 119),Z3998,(R Z6721 u28 28)⟩,⟨Z899,(R (R u112 (R (R Z2503 u110 110) u111 111) 112) u128 128),Z4950,Z6863⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z7249 u28 28),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1341,(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64),(R (R (R Z5524 u29 29) u45 45) u100 100)⟩,⟨⟨(R u65 Z424 65),Z7712,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1814 u100 100),Z3616,(R Z5784 u53 53)⟩,⟨(R (R Z675 u30 30) u46 46),(R u121 Z2115 121),(R Z4470 u100 100),Z6751⟩,⟨(R u84 Z1007 84),(R u116 Z2589 116),(R Z5034 u45 45),Z6925⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z7355 u28 28),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u95 Z1485 95),Z3352,(R (R Z5564 u29 29) u45 45)⟩,⟨⟨Z482,(R Z7820 u111 111),Z482,Z482⟩,Z1914,Z3757,(R Z5990 u28 28)⟩,⟨(R u71 Z742 71),Z2177,(R Z4780 u53 53),Z6788⟩,⟨(R Z1075 u87 87),(R u116 (R u84 Z2710 84) 116),(R (R Z5254 u53 53) u100 100),Z7038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z7096,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1203 u20 20),(R u127 (R u119 Z2853 119) 127),(R (R Z5359 u53 53) u100 100)⟩,⟨⟨(R u71 Z327 71),Z7515,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u65 Z1689 65),Z3452,(R (R Z5659 u53 53) u100 100)⟩,⟨Z550,(R Z1972 u110 110),Z3866,(R Z6542 u28 28)⟩,⟨(R u1 Z814 1),(R u107 Z2278 107),(R Z4880 u45 45),Z6832⟩⟩,⟨⟨⟨(R u65 Z62 65),Z7154,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1282,(R u116 Z2923 116),(R Z5412 u53 53)⟩,⟨⟨(R u71 Z363 71),Z7614,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1755,Z3524,Z5715⟩,⟨Z632,Z2030,(R Z4034 u53 53),(R Z6728 u111 111)⟩,⟨(R u84 Z905 84),(R u121 Z2542 121),(R (R Z4975 u29 29) u53 53),(R Z6871 u111 111)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z7265,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1391 u123 123),(R u116 Z3117 116),(R (R Z5530 u29 29) u100 100)⟩,⟨⟨Z440,(R Z7743 u28 28),Z440,Z440⟩,Z1823,Z3642,(R (R Z5832 u45 45) u53 53)⟩,⟨Z689,(R u121 (R u107 Z2123 107) 121),Z4514,Z6757⟩,⟨(R u116 (R u84 Z1014 84) 116),Z2611,(R Z5200 u45 45),Z6964⟩⟩,⟨⟨⟨Z270,Z7415,Z270,Z270⟩,(R u127 (R u95 Z1586 95) 127),Z3359,(R Z5587 u100 100)⟩,⟨Z487,Z1923,Z3780,(R Z6018 u111 111)⟩,⟨Z761,(R Z2188 u110 110),(R Z4795 u53 53),Z6798⟩,⟨Z1088,Z2752,(R Z5273 u53 53),(R Z7043 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z7068,(R u1 Z13 1),(R u1 Z13 1)⟩,Z1121,(R u126 Z2800 126),(R Z5289 u45 45)⟩,⟨⟨Z293,(R Z7445 u28 28),Z293,Z293⟩,(R u95 (R Z1600 u87 87) 95),Z3380,(R Z5596 u100 100)⟩,⟨Z492,(R (R Z1950 u46 46) u54 54),Z3828,Z6138⟩,⟨Z785,(R (R (R u107 Z2241 107) u111 111) u123 123),Z4828,Z6810⟩⟩,⟨⟨⟨(R u65 Z32 65),Z7120,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1224,(R u127 (R u119 Z2868 119) 127),(R Z5374 u45 45)⟩,⟨⟨(R u7 Z336 7),Z7547,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u65 Z1700 65),Z3489,(R (R Z5681 u45 45) u100 100)⟩,⟨Z575,(R u7 Z1984 7),Z3931,Z6634⟩,⟨(R u65 Z856 65),(R (R (R Z2344 u110 110) u111 111) u125 125),(R Z4933 u53 53),(R Z6843 u28 28)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z7207,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1322,(R u121 Z2963 121),(R (R Z5509 u29 29) u100 100)⟩,⟨⟨(R u71 Z370 71),Z7668,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1761 u100 100),Z3569,(R Z5762 u45 45)⟩,⟨Z649,(R u112 Z2064 112),Z4244,(R Z6738 u28 28)⟩,⟨Z935,(R u121 Z2551 121),(R Z5008 u53 53),Z6890⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z7274,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u84 Z1431 84),Z3322,(R (R Z5543 u29 29) u45 45)⟩,⟨⟨Z462,(R (R Z7751 u28 28) u111 111),Z462,Z462⟩,Z1836,Z3674,(R u61 (R Z5915 u28 28) 61)⟩,⟨(R u7 Z710 7),Z2151,(R Z4628 u45 45),(R Z6776 u111 111)⟩,⟨Z1054,(R u116 Z2649 116),(R Z5225 u29 29),(R Z6997 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z7074,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1127 u94 94),(R u126 Z2809 126),(R (R Z5328 u29 29) u100 100)⟩,⟨⟨(R u7 Z314 7),Z7461,(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z3390,(R Z5613 u53 53)⟩,⟨(R Z519 u43 43),Z1957,Z3858,Z6202⟩,⟨Z798,Z2258,(R Z4851 u45 45),Z6818⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z7130 u28 28),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u121 Z1268 121),(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),Z5380⟩,⟨⟨(R u7 Z340 7),Z7581,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1712,Z3500,(R (R Z5694 u53 53) u100 100)⟩,⟨Z585,(R u7 Z1995 7),Z3982,Z6716⟩,⟨(R Z887 u20 20),(R u112 Z2498 112),(R Z4944 u45 45),Z6857⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z7240,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1338,(R u126 (R u121 Z2997 121) 126),(R (R Z5517 u29 29) u53 53)⟩,⟨⟨(R u65 Z418 65),Z7705,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1791 u43 43),Z3579,(R Z5775 u53 53)⟩,⟨Z654,(R u112 Z2076 112),(R (R Z4376 u29 29) u100 100),Z6743⟩,⟨(R u84 Z947 84),(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),Z5019,Z6896⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z7313,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u84 Z1438 84),Z3335,(R (R Z5560 u29 29) u45 45)⟩,⟨⟨Z478,(R Z7800 u111 111),Z478,Z478⟩,Z1899,Z3713,Z5970⟩,⟨(R u71 Z733 71),(R (R Z2162 u46 46) u58 58),(R Z4747 u53 53),Z6785⟩,⟨(R Z1072 u87 87),(R u116 (R u84 Z2701 84) 116),(R Z5239 u45 45),Z7017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z7084,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1141 7),(R u126 Z2816 126),(R Z5344 u45 45)⟩,⟨⟨(R u71 Z320 71),Z7494,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1658 u94 94) u128 128),Z3425,(R Z5639 u53 53)⟩,⟨Z546,Z1966,Z3862,Z6422⟩,⟨(R u112 Z803 112),(R u107 Z2272 107),Z4866,(R Z6826 u111 111)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z7149 u111 111),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u121 Z1277 121),(R u119 (R u116 Z2911 116) 119),(R Z5395 u45 45)⟩,⟨⟨(R u7 Z344 7),Z7607,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1729,Z3517,(R Z5705 u100 100)⟩,⟨Z628,(R u71 Z2016 71),Z4006,Z6723⟩,⟨(R u84 Z901 84),(R (R u112 (R (R Z2504 u110 110) u111 111) 112) u128 128),(R (R Z4967 u29 29) u100 100),Z6864⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z7250 u28 28),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R (R (R Z1364 u25 25) u28 28) u31 31) u59 59),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),(R (R Z5526 u29 29) u100 100)⟩,⟨⟨(R u65 Z427 65),Z7713,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1819,Z3617,(R (R Z5824 u45 45) u53 53)⟩,⟨Z679,(R u121 Z2117 121),(R (R Z4482 u45 45) u100 100),Z6753⟩,⟨(R u116 (R u84 Z1009 84) 116),(R u116 Z2598 116),(R Z5043 u53 53),(R Z6936 u28 28)⟩⟩,⟨⟨⟨Z267,Z7370,Z267,Z267⟩,(R u95 Z1487 95),Z3353,(R (R Z5573 u29 29) u53 53)⟩,⟨⟨Z483,Z7823,Z483,Z483⟩,Z1919,Z3763,(R u61 (R Z5991 u28 28) 61)⟩,⟨(R u95 (R u71 Z745 71) 95),(R Z2183 u110 110),Z4788,(R Z6790 u111 111)⟩,⟨Z1076,(R u116 (R Z2713 u100 100) 116),(R Z5256 u100 100),Z7039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z7099,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1205 u20 20),(R u127 (R u119 Z2859 119) 127),Z5363⟩,⟨⟨(R u71 Z329 71),(R Z7524 u28 28),(R u71 Z329 71),(R u71 Z329 71)⟩,(R u65 Z1692 65),Z3469,(R Z5661 u100 100)⟩,⟨Z551,(R Z1974 u110 110),Z3868,(R Z6550 u28 28)⟩,⟨(R u1 Z823 1),(R u112 Z2281 112),(R Z4881 u45 45),Z6834⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z7155 u111 111),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1288,(R u121 Z2952 121),(R Z5413 u53 53)⟩,⟨⟨(R u71 Z364 71),Z7636,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1756,Z3546,(R (R Z5728 u45 45) u53 53)⟩,⟨Z635,Z2042,Z4038,Z6731⟩,⟨Z907,(R u121 Z2544 121),(R Z4983 u45 45),(R Z6875 u111 111)⟩⟩,⟨⟨⟨Z156,Z7267,Z156,Z156⟩,(R u84 Z1422 84),(R (R Z3120 u123 123) u128 128),(R Z5532 u29 29)⟩,⟨⟨Z452,(R Z7744 u28 28),Z452,Z452⟩,Z1825,Z3645,(R (R Z5833 u45 45) u53 53)⟩,⟨(R (R Z701 u94 94) u110 110),(R u121 (R u107 Z2125 107) 121),Z4516,Z6759⟩,⟨(R u116 (R u84 Z1015 84) 116),Z2613,(R Z5204 u53 53),(R Z6982 u28 28)⟩⟩,⟨⟨⟨Z287,Z7416,Z287,Z287⟩,(R u127 (R u95 Z1589 95) 127),Z3372,(R Z5588 u100 100)⟩,⟨Z488,Z1924,Z3782,(R u61 Z6031 61)⟩,⟨Z770,(R (R (R u107 Z2236 107) u111 111) u123 123),Z4797,Z6799⟩,⟨Z1105,Z2755,Z5274,Z7045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z7069,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1123 u94 94),(R u126 Z2803 126),(R Z5290 u45 45)⟩,⟨⟨Z294,(R Z7446 u28 28),Z294,Z294⟩,Z1606,Z3382,(R Z5600 u45 45)⟩,⟨Z493,Z1951,Z3829,Z6142⟩,⟨(R u112 Z788 112),Z2242,Z4832,Z6811⟩⟩,⟨⟨⟨(R u65 Z33 65),Z7121,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z1225 84),(R u119 (R Z2874 u87 87) 119),Z5376⟩,⟨⟨(R u7 Z337 7),Z7548,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u65 Z1701 65),Z3491,(R (R (R Z5683 u45 45) u53 53) u100 100)⟩,⟨Z576,(R u7 Z1986 7),Z3951,(R Z6642 u111 111)⟩,⟨Z859,(R (R (R Z2345 u110 110) u111 111) u125 125),Z4934,(R Z6844 u28 28)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z7208,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1328,(R (R (R u121 Z2964 121) u123 123) u125 125),(R Z5510 u29 29)⟩,⟨⟨(R u1 Z389 1),(R Z7689 u28 28),(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1762 u100 100),Z3570,(R (R Z5764 u45 45) u53 53)⟩,⟨Z651,(R u112 Z2070 112),Z4274,Z6740⟩,⟨(R Z938 u20 20),Z2556,(R Z5013 u45 45),Z6893⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z7275 u111 111),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u84 Z1434 84),Z3326,(R Z5545 u29 29)⟩,⟨⟨Z469,(R (R Z7760 u28 28) u111 111),Z469,Z469⟩,(R Z1839 u52 52),Z3689,Z5958⟩,⟨(R u7 Z714 7),(R (R (R Z2157 u41 41) u46 46) u58 58),(R Z4644 u45 45),Z6780⟩,⟨Z1058,(R u119 Z2651 119),(R (R Z5227 u29 29) u45 45),Z7009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z7075,(R u65 Z20 65),(R u65 Z20 65)⟩,(R Z1128 u94 94),(R u126 Z2812 126),(R Z5329 u29 29)⟩,⟨⟨(R u7 Z315 7),(R Z7465 u111 111),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u95 Z1637 95),Z3413,(R Z5626 u45 45)⟩,⟨(R u107 Z529 107),Z1960,Z3859,Z6266⟩,⟨(R u112 Z799 112),Z2262,(R Z4860 u45 45),(R Z6819 u28 28)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z7132 u28 28),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u121 Z1270 121),(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z5391 u45 45)⟩,⟨⟨(R u7 Z341 7),(R Z7590 u28 28),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1723,Z3501,(R Z5696 u100 100)⟩,⟨Z588,(R u71 Z2007 71),Z3986,Z6718⟩,⟨(R Z888 u20 20),(R (R u112 (R (R Z2501 u110 110) u111 111) 112) u128 128),Z4946,Z6858⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z7241,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1339 u94 94),(R u126 (R u121 Z2998 121) 126),(R (R Z5521 u29 29) u100 100)⟩,⟨⟨(R u65 Z421 65),Z7707,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u107 Z1802 107),Z3613,Z5777⟩,⟨Z657,(R Z2079 u100 100),(R (R Z4392 u29 29) u45 45),Z6749⟩,⟨(R u84 Z952 84),(R (R (R Z2585 u49 49) u54 54) u58 58),(R Z5030 u45 45),Z6909⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z7325,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u84 Z1440 84),Z3339,(R (R (R Z5562 u29 29) u45 45) u53 53)⟩,⟨⟨Z479,(R Z7809 u111 111),Z479,Z479⟩,Z1903,Z3715,Z5978⟩,⟨(R u71 Z736 71),Z2164,Z4749,Z6786⟩,⟨(R Z1073 u87 87),(R u116 (R u84 Z2705 84) 116),(R Z5243 u53 53),Z7018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z7088,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1182,(R u126 Z2818 126),(R Z5348 u53 53)⟩,⟨⟨(R u71 Z322 71),Z7504,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u1 Z1666 1),Z3427,(R Z5647 u53 53)⟩,⟨Z547,Z1969,Z3863,(R u61 (R Z6495 u28 28) 61)⟩,⟨(R u112 Z804 112),(R u112 (R u107 Z2274 107) 112),(R Z4877 u45 45),(R Z6829 u28 28)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z7152,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u121 Z1279 121),(R u116 Z2916 116),(R Z5404 u53 53)⟩,⟨⟨(R u71 Z361 71),(R Z7609 u111 111),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1743,Z3519,(R Z5709 u45 45)⟩,⟨Z629,(R u119 (R u71 Z2019 71) 119),Z4010,Z6724⟩,⟨(R u84 Z903 84),(R u121 Z2538 121),(R Z4968 u29 29),Z6865⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z7252 u28 28),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u95 Z1373 95),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R (R Z5528 u29 29) u53 53) u100 100)⟩,⟨⟨(R u65 Z430 65),Z7714,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1820,Z3619,(R Z5825 u45 45)⟩,⟨Z680,(R u121 Z2119 121),(R (R Z4484 u45 45) u100 100),(R Z6754 u28 28)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R u116 Z2599 116),(R Z5051 u53 53),Z6939⟩⟩,⟨⟨⟨Z268,Z7377,Z268,Z268⟩,(R (R Z1498 u94 94) u125 125),Z3355,(R (R Z5581 u29 29) u53 53)⟩,⟨⟨Z485,(R Z7824 u111 111),Z485,Z485⟩,Z1920,Z3776,(R u61 Z5999 61)⟩,⟨(R u95 (R u71 Z748 71) 95),(R Z2185 u110 110),(R Z4791 u45 45),Z6793⟩,⟨Z1079,(R u119 Z2748 119),Z5258,Z7040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z7100,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u84 Z1219 84),(R u127 (R u119 Z2862 119) 127),(R Z5365 u45 45)⟩,⟨⟨(R u71 Z331 71),(R Z7526 u28 28),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u65 Z1694 65),Z3470,(R (R Z5664 u45 45) u100 100)⟩,⟨Z557,(R Z1975 u110 110),Z3875,Z6602⟩,⟨(R u65 Z843 65),(R u112 Z2287 112),(R Z4890 u53 53),(R Z6836 u111 111)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z7181,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R u121 Z2953 121),Z5415⟩,⟨⟨(R u71 Z365 71),(R Z7640 u111 111),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1758,Z3550,(R Z5739 u53 53)⟩,⟨Z644,Z2049,Z4042,Z6733⟩,⟨Z908,(R u121 Z2547 121),(R Z4987 u53 53),Z6884⟩⟩,⟨⟨⟨Z159,(R Z7269 u111 111),Z159,Z159⟩,Z1423,(R u126 Z3204 126),(R Z5536 u29 29)⟩,⟨⟨Z453,(R (R Z7745 u28 28) u111 111),Z453,Z453⟩,Z1827,Z3649,(R Z5835 u45 45)⟩,⟨(R (R Z702 u94 94) u110 110),(R u121 Z2126 121),Z4530,(R Z6761 u111 111)⟩,⟨(R u84 Z1017 84),(R u119 (R u116 Z2640 116) 119),Z5206,Z6985⟩⟩,⟨⟨⟨Z288,(R Z7434 u28 28),Z288,Z288⟩,(R u127 (R u95 Z1592 95) 127),Z3373,(R (R Z5590 u45 45) u100 100)⟩,⟨Z489,Z1928,Z3783,Z6070⟩,⟨(R Z780 u48 48),(R (R (R u107 Z2238 107) u111 111) u123 123),(R (R Z4814 u29 29) u100 100),Z6806⟩,⟨Z1108,(R u119 Z2757 119),Z5275,Z7046⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14937 ok14937)
