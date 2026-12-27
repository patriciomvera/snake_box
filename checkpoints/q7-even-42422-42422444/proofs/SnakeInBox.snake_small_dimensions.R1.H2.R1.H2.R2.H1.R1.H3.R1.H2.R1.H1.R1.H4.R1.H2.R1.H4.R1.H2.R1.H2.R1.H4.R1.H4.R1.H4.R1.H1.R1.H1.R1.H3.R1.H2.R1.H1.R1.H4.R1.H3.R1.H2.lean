import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s11431 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 15101305045) (lf 8264843990133075312664) (lf 8634112166567665778764)) (node (lf 87046200935750735069642768) (lf 135255098540210) (lf 85769423749148) (lf 828750302298767380)) (node (lf 855785096552530086) (lf 3424567) (lf 7896071253637961613364) (lf 855785096552530086)) (node (lf 4899512329) (lf 98967589650476) (lf 918839882200711232) (lf 4899512329))) (node (node (lf 29139004465171) (lf 1153045214564941984) (lf 819738702581776408) (lf 1053958868554301524)) (node (lf 1482917) (lf 140754200477928) (lf 963856089681149980) (lf 91262283989018)) (node (lf 1414164371814629418) (lf 3490133) (lf 954862084565925940) (lf 1414164371814629418)) (node (lf 5839167571) (lf 116560312827956) (lf 8634031095177303195712) (lf 5839167571))) (node (node (lf 84023517438318590189256710) (lf 62129454243913) (lf 8043735262827291246616) (lf 1053965465624068192)) (node (lf 26941055131685) (lf 3227907) (lf 8633941012189639344172) (lf 26941055131685)) (node (lf 12684992669) (lf 3375481) (lf 8043735279319965663286) (lf 12684992669)) (node (lf 1761367) (lf 136351925076026) (lf 963886874261880904) (lf 1761367))) (node (node (lf 103364831715476) (lf 630829) (lf 8264952078723155656732) (lf 4966268940)) (node (lf 12953460909) (lf 3244321) (lf 954857686519414828) (lf 12953460909)) (node (lf 106115691389089) (lf 112160387203096) (lf 1116994970222919738) (lf 106115691389089)) (node (lf 8120868937) (lf 136353804124246) (lf 1053968763756265544) (lf 8120868937)))) (node (node (node (lf 188423) (lf 14832803997) (lf 7822194189957278826520) (lf 1117004865827897420)) (node (lf 123708011454617) (lf 8121147447) (lf 8486421093999130017820) (lf 792714901499232276)) (node (lf 1107989974287311014) (lf 3522875) (lf 918833285130944564) (lf 1107989974287311014)) (node (lf 12175328513094859710530) (lf 11543314476) (lf 1008911876090298432) (lf 12175328513094859710530))) (node (node (lf 29139004465157) (lf 1925347) (lf 918817891968155672) (lf 9150566962934502342742)) (node (lf 56628540203047) (lf 1810621) (lf 9150620974244193681436) (lf 56628540203047)) (node (lf 104466222637234) (lf 3162463) (lf 1008905280094470196) (lf 104466222637234)) (node (lf 6107586579) (lf 98963563118599) (lf 8634040102376557953088) (lf 6107586579))) (node (node (lf 2214797335) (lf 2040041) (lf 8265105198911463276568) (lf 882806691161735176)) (node (lf 26941055082509) (lf 3178765) (lf 963864884029227052) (lf 26941055082509)) (node (lf 35738356244527) (lf 3473785) (lf 9150539923744552026166) (lf 35738356244527)) (node (lf 5839167561) (lf 116553870278663) (lf 1053958868151468104) (lf 5839167561))) (node (node (lf 990895282853224596) (lf 16040935654) (lf 9150404801462079504412) (lf 96760244813836)) (node (lf 3959873587) (lf 3195179) (lf 8634085127377715462188) (lf 3959873587)) (node (lf 9445602264933595545776) (lf 128653061865496) (lf 918836586081779770) (lf 9445602264933595545776)) (node (lf 6510157849) (lf 136354072559706) (lf 136347495825480) (lf 6510157849)))) (node (node (node (lf 2214731789) (lf 12913153249393488019486) (lf 7822230218754297856024) (lf 9150548947436481200212)) (node (lf 123158188531864) (lf 16712130775) (lf 8043735265026314502172) (lf 12348243990)) (node (lf 16711622839) (lf 3506497) (lf 1008905279020531764) (lf 16711622839)) (node (lf 5436448781) (lf 119858310889516) (lf 7896125303430559924288) (lf 5436448781))) (node (node (lf 117108525703317) (lf 15571108004) (lf 1008889885857742872) (lf 8634112172065223917654)) (node (lf 12416589989) (lf 140753999085758) (lf 7822230229749414133804) (lf 12416589989)) (node (lf 12685107381) (lf 3539297) (lf 918834384642572342) (lf 12685107381)) (node (lf 119861130461395) (lf 136351656640566) (lf 1008911877164236864) (lf 119861130461395))) (node (node (lf 1286173) (lf 1949931) (lf 1053925883205468184) (lf 81366679191564)) (node (lf 12617908397) (lf 3211543) (lf 1116987273641525292) (lf 12617908397)) (node (lf 12819325111) (lf 3416479) (lf 9150593966940080570422) (lf 12819325111)) (node (lf 8120967255) (lf 128656551526476) (lf 1053959967663112264) (lf 8120967255))) (node (node (lf 4228112411) (lf 811059) (lf 864776895194464284) (lf 81366679207956)) (node (lf 169328347856916) (lf 3309873) (lf 1035922479812231212) (lf 169328347856916)) (node (lf 46734412161093) (lf 105563585773596) (lf 9150539925943575281722) (lf 46734412161093)) (node (lf 1558297154224209946) (lf 136354877866086) (lf 954875278705459276) (lf 1558297154224209946)))) (node (node (node (lf 1543675923) (lf 1843297) (lf 810731503327019032) (lf 8634085149367948017748)) (node (lf 1351717) (lf 16577781943) (lf 9150539909450900865052) (lf 792721498568917018)) (node (lf 12953526425) (lf 3244363) (lf 918833287546896436) (lf 12953526425)) (node (lf 6375989323) (lf 11543642156) (lf 7896161332227578953792) (lf 6375989323))) (node (node (lf 116560313385109) (lf 108203214782563847118798886) (lf 8265060162915189489688) (lf 1117010363386036310)) (node (lf 32438613270563) (lf 2105537) (lf 819749697698054188) (lf 32438613270563)) (node (lf 12953559213) (lf 3482023) (lf 1053942375476953142) (lf 12953559213)) (node (lf 120960574963908) (lf 117660227125306) (lf 1116998268758130752) (lf 120960574963908))) (node (node (lf 18143888187405) (lf 876621) (lf 8633850931400998748188) (lf 87963077918732)) (node (lf 3288719399) (lf 3391773) (lf 918828889500385324) (lf 3288719399)) (node (lf 175926223028256) (lf 98966247473176) (lf 954865381221662778) (lf 175926223028256)) (node (lf 8120885273) (lf 136353669906516) (lf 1117012562409111624) (lf 8120885273))) (node (node (lf 53328528777233) (lf 2023635) (lf 8633941003393546321948) (lf 81366679240724)) (node (lf 846777897163456660) (lf 3506485) (lf 837768491569725492) (lf 846777897163456660)) (node (lf 1884359) (lf 123155772080156) (lf 8634085135074296856634) (lf 1884359)) (node (lf 14899962066) (lf 6346382606463792283672) (lf 8634040108973627719756) (lf 14899962066))))) (node (node (node (node (lf 4630618117) (lf 15101305037) (lf 702645112269930520) (lf 1035940071998275660)) (node (lf 87046201075363972919787536) (lf 2023543) (lf 1116978477548503068) (lf 7010483405318030360596)) (node (lf 9076653869361651925158) (lf 3522871) (lf 8486367063997741006900) (lf 9076653869361651925158)) (node (lf 50033081294923) (lf 100067101294636) (lf 954868679756546112) (lf 50033081294923))) (node (node (lf 29139004497941) (lf 1859683) (lf 837753098406936600) (lf 9150639019429028773972)) (node (lf 12148121765) (lf 1153058410315186360) (lf 8634085118581622439964) (lf 96760244813850)) (node (lf 1414164371814629402) (lf 3359067) (lf 9150539922645040398388) (lf 1414164371814629402)) (node (lf 6107603027) (lf 119858847760436) (lf 954868681635692608) (lf 6107603027))) (node (node (lf 1253401) (lf 66527500755017) (lf 8265096191712208519192) (lf 1117015860944175200)) (node (lf 26941055131661) (lf 3318163) (lf 864785693971841068) (lf 26941055131661)) (node (lf 7084401006900703232156) (lf 3408249) (lf 8265096208204882935862) (lf 7084401006900703232156)) (node (lf 135254830145746) (lf 112163071557696) (lf 981901273039798344) (lf 135254830145746))) (node (node (lf 120957017759892) (lf 1957999) (lf 810733702350274588) (lf 87963749056524)) (node (lf 1466419) (lf 3277089) (lf 9150539918246993887276) (lf 1466419)) (node (lf 106115557171361) (lf 116558433779736) (lf 7896125300132025040954) (lf 106115557171361)) (node (lf 5704851481) (lf 126458467762266) (lf 126451354222664) (lf 5704851481)))) (node (node (node (lf 42334217805837) (lf 14832738461) (lf 774702706307989528) (lf 8265105231896812109908)) (node (lf 105563922071704) (lf 7986798679) (lf 8633995046589074866204) (lf 855765297221943316)) (node (lf 1107989974220161190) (lf 3375425) (lf 954862082686779444) (lf 1107989974220161190)) (node (lf 5436448843) (lf 112161729380396) (lf 1053947873035092032) (lf 5436448843))) (node (node (lf 46732801187861) (lf 15772475619) (lf 954846689523990552) (lf 8634085150467459645526)) (node (lf 15503646887) (lf 17181671612) (lf 1053928082228723740) (lf 15503646887)) (node (lf 12752224443) (lf 3408225) (lf 9150593965840568942644) (lf 12752224443)) (node (lf 14430150867) (lf 136351522422836) (lf 8265123235300205346880) (lf 14430150867))) (node (node (lf 2214797333) (lf 7181459499) (lf 9150548914451132366872) (lf 891813890416492552)) (node (lf 3288703013) (lf 3162383) (lf 1008900880974020652) (lf 3288703013)) (node (lf 35738356244511) (lf 3539321) (lf 8043744286519220420662) (lf 35738356244511)) (node (lf 8120885333) (lf 14630469704) (lf 116555749425224) (lf 8120885333))) (node (node (lf 2214846491) (lf 7584161841) (lf 8043618171436002656284) (lf 4966400012)) (node (lf 12550840499) (lf 3244331) (lf 1008900882047959084) (lf 12550840499)) (node (lf 9445602264933595480224) (lf 136349643374616) (lf 8043735281518988918842) (lf 9445602264933595480224)) (node (lf 8120967193) (lf 128657893703776) (lf 7896161338824648720460) (lf 8120967193)))) (node (node (node (lf 5435957261) (lf 15101321435) (lf 7896017195049270280216) (lf 8265123246295321624660)) (node (lf 1008911880453062808) (lf 16712130743) (lf 8265096193911231774748) (lf 87963749056534)) (node (lf 136901614297241) (lf 3522881) (lf 1116991671688036404) (lf 136901614297241)) (node (lf 14765654221) (lf 123156845821996) (lf 8265060184905422045248) (lf 14765654221))) (node (node (lf 117110136316053) (lf 15168209060) (lf 1116976278525247512) (lf 1035945569556414550)) (node (lf 15637881009) (lf 140753998954686) (lf 810742498443296812) (lf 15637881009)) (node (lf 12685107373) (lf 3359079) (lf 954863182198407222) (lf 12685107373)) (node (lf 1744981) (lf 105565599039546) (lf 9150593972437638709312) (lf 1744981))) (node (node (lf 18143888236565) (lf 1925346) (lf 6641602571436743295004) (lf 101165002031116)) (node (lf 12617883812) (lf 3227927) (lf 7822338316140471222316) (lf 12617883812)) (node (lf 105565935583414) (lf 3383707) (lf 1053942375879884854) (lf 105565935583414)) (node (lf 6510272537) (lf 1008922871206674439) (lf 117655261069384) (lf 6510272537))) (node (node (lf 1318945) (lf 679987) (lf 7822284264148849655836) (lf 855765297221779476)) (node (lf 1387137825643986964) (lf 3375413) (lf 1053936878321745964) (lf 1387137825643986964)) (node (lf 11953832472922519257092) (lf 10469572636) (lf 8634040099078023069754) (lf 11953832472922519257092)) (node (lf 1558295504352788506) (lf 15704391786) (lf 9150539935839179931724) (lf 1558295504352788506)))) (node (node (node (lf 1812111379) (lf 6510338081) (lf 7527091320773662916632) (lf 1008922872280514644)) (node (lf 1315075282931302404) (lf 16577650871) (lf 8043744272225569259548) (lf 101165807435802)) (node (lf 16711688377) (lf 3178833) (lf 7896161325630509187124) (lf 16711688377)) (node (lf 62128917192777) (lf 136350985551916) (lf 8043735284817523802176) (lf 62128917192777))) (node (node (lf 116560313417877) (lf 9076870068535266394278) (lf 918817894384107544) (lf 8486511200076538052698)) (node (lf 58827831877675) (lf 17249018049) (lf 7527109346167288709164) (lf 58827831877675)) (node (lf 12953559197) (lf 3359091) (lf 1116992771199664182) (lf 12953559197)) (node (lf 120960574963860) (lf 123157785346106) (lf 954875276826345544) (lf 120960574963860))) (node (node (lf 1279039888305635348) (lf 876589) (lf 810733699665920028) (lf 90162369609740)) (node (lf 3154468903) (lf 3440925) (lf 7896161321232462676012) (lf 3154468903)) (node (lf 175926222913568) (lf 100065759117336) (lf 981886979388538938) (lf 175926222913568)) (node (lf 6510256201) (lf 126458199326806) (lf 1053965465221333064) (lf 6510256201))) (node (node (lf 53330676293661) (lf 2023603) (lf 954848888547246108) (lf 792714901499101204)) (node (lf 34638307581975) (lf 3522869) (lf 8264979113515059462196) (lf 34638307581975)) (node (lf 15436792007) (lf 126454307012636) (lf 1008908578629353530) (lf 15436792007)) (node (lf 15101305051) (lf 702645109585575960) (lf 963882477960216652) (lf 15101305051))))) (node (node (node (node (lf 2483200005) (lf 15101304989) (lf 9150287705672744402968) (lf 1053954470507790412)) (node (lf 123705863938201) (lf 8121147495) (lf 7896125283639350624284) (lf 738671705568083988)) (node (lf 1107989974287311026) (lf 3359035) (lf 864790092018352180) (lf 1107989974287311026)) (node (lf 50032947060803) (lf 102266124582956) (lf 963875879145504832) (lf 50032947060803))) (node (node (lf 46731190542357) (lf 7181492323) (lf 7822257240352062128152) (lf 1117009263874408532)) (node (lf 1368103) (lf 140754200477880) (lf 1008892085954936860) (lf 104457765732378)) (node (lf 1414164371814563866) (lf 3391835) (lf 963869283820683316) (lf 1414164371814563866)) (node (lf 6107619411) (lf 123157382692916) (lf 9150539929242110165056) (lf 6107619411))) (node (node (lf 18143619768341) (lf 66528037642313) (lf 954846691403137048) (lf 1053968764158951526)) (node (lf 3288703019) (lf 3547567) (lf 918828887084433452) (lf 3288703019)) (node (lf 1564735) (lf 3424633) (lf 8634031089679745056822) (lf 1564735)) (node (lf 135254360342726) (lf 119859653066816) (lf 1008922871206674504) (lf 135254360342726))) (node (node (lf 120958896832669) (lf 62129856929895) (lf 9150395794262824747036) (lf 101165807435788)) (node (lf 3691421747) (lf 3195173) (lf 8486466138791496826924) (lf 3691421747)) (node (lf 106115288670369) (lf 119856968712216) (lf 8265060181606887161914) (lf 106115288670369)) (node (lf 8120868889) (lf 128657491050586) (lf 128650377510984) (lf 8120868889)))) (node (node (node (lf 9887797121270329483268) (lf 1826911) (lf 810731500642664472) (lf 8634040113371674230868)) (node (lf 123156108116120) (lf 7986798647) (lf 918820093407363100) (lf 7010555462912068419604)) (node (lf 12953526455) (lf 3408193) (lf 963869282075738164) (lf 12953526455)) (node (lf 5167996997) (lf 116559775957036) (lf 105560633049152) (lf 5167996997))) (node (node (lf 83418980732527781374738436) (lf 15638225093) (lf 963853888912949272) (lf 1008923971792142422)) (node (lf 12416508069) (lf 16040845503) (lf 1116978477548830748) (lf 12416508069)) (node (lf 12617998514) (lf 3490145) (lf 1116991671688364084) (lf 12617998514)) (node (lf 14698586323) (lf 119858981978166) (lf 9150566950839874437184) (lf 14698586323))) (node (node (lf 101165808427156) (lf 7181262891) (lf 8265123213309972791320) (lf 81365337014284)) (node (lf 103365905588388) (lf 3211535) (lf 1053936877918814252) (lf 103365905588388)) (node (lf 12953575611) (lf 3187075) (lf 963870383332311094) (lf 12953575611)) (node (lf 5839167513) (lf 15435874376) (lf 1117009263874179144) (lf 5839167513))) (node (node (lf 2214846487) (lf 7583965233) (lf 8633913981795782049820) (lf 81365605466132)) (node (lf 12550856883) (lf 3244337) (lf 9150593961442522431532) (lf 12550856883)) (node (lf 5033730115) (lf 94568469331996) (lf 8265096210403906191418) (lf 5033730115)) (node (lf 8120770585) (lf 136354475212896) (lf 8265096220299510841420) (lf 8120770585)))) (node (node (node (lf 3288604689) (lf 15101321431) (lf 8043591147639215128600) (lf 981901274516242516)) (node (lf 2885984291) (lf 2023639) (lf 8634031075386093895708) (lf 738678302235164698)) (node (lf 12953526453) (lf 3547567) (lf 7896125296833490157620) (lf 12953526453)) (node (lf 14765629636) (lf 126455380754476) (lf 8633995066380284166208) (lf 14765629636))) (node (node (lf 117110136348821) (lf 15570862244) (lf 7822338305145354944536) (lf 1053959968065929302)) (node (lf 15637815433) (lf 2105593) (lf 7527091331768779194412) (lf 15637815433)) (node (lf 12685107357) (lf 3457383) (lf 981884780365283382) (lf 12685107357)) (node (lf 5704933397) (lf 12482838586) (lf 1053947873438023744) (lf 5704933397))) (node (node (lf 18143888236557) (lf 15973834978) (lf 7822194192156302082076) (lf 855765297221763084)) (node (lf 103365905588388) (lf 3293463) (lf 8265060173910305767468) (lf 103365905588388)) (node (lf 1581121) (lf 85772107743256) (lf 864793387868880954) (lf 1581121)) (node (lf 8120885321) (lf 128657088397396) (lf 1117010363385823304) (lf 8120885321))) (node (node (lf 35736342749213) (lf 1666396739890462770) (lf 7896071240443822080028) (lf 720657306387431444)) (node (lf 169328347742228) (lf 3391797) (lf 9150638997438796218412) (lf 169328347742228)) (node (lf 14295867589) (lf 116558702215196) (lf 963872582355566650) (lf 14295867589)) (node (lf 14899970267) (lf 136355146301546) (lf 8265105227498765598796) (lf 14899970267)))) (node (node (node (lf 1812127763) (lf 1585320401457250336) (lf 7822239225953552613400) (lf 9150593983432754987092)) (node (lf 12148121765) (lf 2039929) (lf 8486466129995403804700) (lf 90162772344858)) (node (lf 16711622809) (lf 3391829) (lf 8043735278220454035508) (lf 16711622809)) (node (lf 101553901283135817486237712) (lf 100067638165556) (lf 8265096213702441074752) (lf 101553901283135817486237712))) (node (node (lf 954862087519273109) (lf 1908841) (lf 9150503878454858579992) (lf 1008926170815397978)) (node (lf 10994736874783114616866) (lf 17248821441) (lf 8633913990591875072044) (lf 10994736874783114616866)) (node (lf 12685058221) (lf 3473779) (lf 8633995060882726027318) (lf 12685058221)) (node (lf 990909030104334484) (lf 128655343566906) (lf 1053954470104891464) (lf 990909030104334484))) (node (node (lf 1279039888305635340) (lf 925773) (lf 7822230220953321111580) (lf 2818785292)) (node (lf 1450033) (lf 3490077) (lf 8265096202707324796972) (lf 1450033)) (node (lf 106115691421881) (lf 102264782405656) (lf 1008908577555415098) (lf 106115691421881)) (node (lf 8120967253) (lf 128657222615126) (lf 123152819290184) (lf 8120967253))) (node (node (lf 53330676293657) (lf 1859795) (lf 963856087936204828) (lf 101165002080276)) (node (lf 11437512784544503578662) (lf 3359031) (lf 9150422829054728552500) (lf 11437512784544503578662)) (node (lf 4899528773) (lf 128653330300956) (lf 9150593969139103825978) (lf 4899528773)) (node (lf 14832853205) (lf 7822122132363240767512) (lf 8634085144969901506636) (lf 14832853205))))) (node (node (node (node (lf 4630814725) (lf 14832804045) (lf 6641602569237720039448) (lf 9150639015030982262860)) (node (lf 123708011454621) (lf 8121147479) (lf 8265060165114212745244) (lf 747678904822841364)) (node (lf 1107986675685277862) (lf 3391803) (lf 9150449850652492824628) (lf 1107986675685277862)) (node (lf 58829979623499) (lf 105564659515436) (lf 981890277923422272) (lf 58829979623499))) (node (node (lf 46732801155093) (lf 1892579) (lf 8264979098121896673304) (lf 8486484176279750525014)) (node (lf 56628540137507) (lf 2105533) (lf 9150593952646429409308) (lf 891820490707484740)) (node (lf 1414162721943142426) (lf 3539291) (lf 9150566944242804670516) (lf 1414162721943142426)) (node (lf 6107586627) (lf 128654940913716) (lf 8265105220901695832128) (lf 6107586627))) (node (node (lf 1677910037) (lf 1908967) (lf 9150539907251877609496) (lf 1117021358502314090)) (node (lf 24741897609229) (lf 3383707) (lf 954857684640268332) (lf 24741897609229)) (node (lf 35738356244535) (lf 3449251) (lf 954863184077553718) (lf 35738356244535)) (node (lf 6510272597) (lf 128655746220096) (lf 1035944469373550664) (lf 6510272597))) (node (node (lf 120958896808084) (lf 16040943847) (lf 8043600157037493141532) (lf 855771894291628044)) (node (lf 3959857203) (lf 3227941) (lf 963864885774172204) (lf 3959857203)) (node (lf 141300197695649) (lf 123155503644696) (lf 8633995063081749282874) (lf 141300197695649)) (node (lf 8120967241) (lf 14630649946) (lf 1117021358502264904) (lf 8120967241)))) (node (node (node (lf 9961593105864873607174) (lf 53332690034767) (lf 7527082313574408159256) (lf 963886876006727764)) (node (lf 123158188531868) (lf 2040055) (lf 7896161312436369653788) (lf 2818785302)) (node (lf 12416639129) (lf 3440961) (lf 981883680853655604) (lf 12416639129)) (node (lf 42336231399437) (lf 117659287601196) (lf 1116998268757803072) (lf 42336231399437))) (node (node (lf 99516339658901) (lf 15571108036) (lf 981868287690866712) (lf 9150593984532266614870)) (node (lf 15637815463) (lf 140753999085790) (lf 7527082324569524437036) (lf 15637815463)) (node (lf 12953559227) (lf 3514795) (lf 9150422830154240180278) (lf 12953559227)) (node (lf 14698602707) (lf 128655075131446) (lf 8634085138372831739968) (lf 14698602707))) (node (node (lf 50031738724379) (lf 15973834978) (lf 9150593950447406153752) (lf 81365605449740)) (node (lf 11812577444) (lf 3227925) (lf 94565516771372) (lf 11812577444)) (node (lf 12953575607) (lf 3219847) (lf 8265123229802647207990) (lf 12953575607)) (node (lf 6510272585) (lf 917576) (lf 1008923970718318664) (lf 6510272585))) (node (node (lf 2080595991) (lf 974931) (lf 9150422815860589019164) (lf 720657306387398676)) (node (lf 169328347856932) (lf 3260721) (lf 8634112148975479734316) (lf 169328347856932)) (node (lf 1613893) (lf 98966515908636) (lf 8634031091878768312378) (lf 1613893)) (node (lf 1558297154224275482) (lf 15435956326) (lf 8634031101774372962380) (lf 1558297154224275482)))) (node (node (node (lf 5436219409) (lf 14967070935) (lf 8264952076524132401176) (lf 9150566961834990714964)) (node (lf 2886000675) (lf 2023607) (lf 954848890426392604) (lf 87963749056538)) (node (lf 12416622745) (lf 3227973) (lf 8265060178308352278580) (lf 12416622745)) (node (lf 5436465227) (lf 128654404042796) (lf 9150503900445091135552) (lf 5436465227))) (node (node (lf 98966516727957) (lf 108203214782563847118798918) (lf 7896125281440327368728) (lf 9150639020528540401750)) (node (lf 32438747504683) (lf 2105569) (lf 7822239236948668891180) (lf 32438747504683)) (node (lf 12953559221) (lf 3285391) (lf 1008906378532159542) (lf 12953559221)) (node (lf 1531270608053633044) (lf 116560715481146) (lf 9150639008433912496192) (lf 1531270608053633044))) (node (node (lf 15944730714125) (lf 925803) (lf 8486276978811053899804) (lf 1745010700)) (node (lf 3288719403) (lf 3375389) (lf 8633995055385167888428) (lf 3288719403)) (node (lf 175926223028272) (lf 94568200896536) (lf 8265006138411358617658) (lf 175926223028272)) (node (lf 5839069209) (lf 14227996756) (lf 1008926169741606984) (lf 5839069209))) (node (node (lf 35736342732825) (lf 2023651) (lf 8265006121918684200988) (lf 738671705165348884)) (node (lf 846777897163571364) (lf 3424565) (lf 1116987273641852972) (lf 846777897163571364)) (node (lf 56630687899719) (lf 117658213859356) (lf 9150566947541339553850) (lf 56630687899719)) (node (lf 14765744338) (lf 16643981424) (lf 8486466156383682871372) (lf 14765744338)))) (node (node (node (lf 1220629) (lf 123710025113761) (lf 8633895965198249279512) (lf 1035944470044786772)) (node (lf 1417381) (lf 206716307161192) (lf 8634040082585348653084) (lf 792723697592205338)) (node (lf 34638576050203) (lf 3424597) (lf 8265096207105371308084) (lf 34638576050203)) (node (lf 1835217) (lf 105565196386356) (lf 8486457142587358347328) (lf 1835217))) (node (node (lf 47832447000599) (lf 66528037642343) (lf 7896161310237346398232) (lf 9150593986731289870426)) (node (lf 1417261) (lf 3195139) (lf 837764096207568940) (lf 1417261)) (node (lf 12685058205) (lf 3252619) (lf 918834387058524214) (lf 12685058205)) (node (lf 120960574849172) (lf 12483166266) (lf 112157702848584) (lf 120960574849172))) (node (node (lf 1279038238836817932) (lf 925741) (lf 8043591149838238384156) (lf 12348243980)) (node (lf 11216124826914795126800) (lf 3522845) (lf 8634031084182186917932) (lf 11216124826914795126800)) (node (lf 106115691389105) (lf 105563317338136) (lf 1053944574500208698) (lf 106115691389105)) (node (lf 6510256153) (lf 14362214486) (lf 1117015860944044104) (lf 6510256153))) (node (node (lf 53330676293649) (lf 1728691) (lf 1008892084880998428) (lf 720657307058569236)) (node (lf 11437512784544503578646) (lf 3408183) (lf 864790089333997620) (lf 11437512784544503578646)) (node (lf 4899528713) (lf 136349911810076) (lf 1053944574903140410) (lf 4899528713)) (node (lf 14832853197) (lf 8043483061248158040088) (lf 1008918474234003532) (lf 14832853197))))))
set_option maxRecDepth 524288 in
private def p11431 : Prog := (q (q (ReplayFast.packedGroup 6 0x10c0b3839102aa086415e8089044208341c481ef03aa06a432f869b0d220044036819d010501460b38391009e03a41848123028a1b941c982d3071e07541c4403f840e00de046838a8013046c0288009010e1b541c18119007e02c41048036816302c41ab403f82320d5c01f80b183ca0e3201fc115023200dc09d82e7065d00de0b38391022a0e0408c835706da00dc011804f0cda00fc1c781eb00f20e4a046c259062a0e5a043c0090daa0e12024c0e5004603c201bc119022a00da004c11b00a20024024406582760192024c119022a0d74024803703d60eec0f283b700f207641dc407984020cfa024c35d02760cbc04381eb0775002608d80510012046408a813b065e021c18a825b06d207ac1f54009822a046408d8051006e00240b2816102c602340248079016207fc0d6820105cd02c601b804f023e02dc32a80c30d1901e6046816302c2059401b8079073a0d6c0118679009e0eb40fd82e680f300dc03c804f03ea02dc32880c9016102de0d6816706ca008c1d140b181a21a2c34280fb015a1a1a03cc65d0d1e1a8c35280fb01921a84056869c80930d5404682d303b20dda004c119022a002402480bb0dc501261aa803700f219fc024867080f30d5402580470d25002608c8115006e0aac05d800903fe02c432b8659008a0c541b44009823204540048037055602ec08f866702be057403c81af02ce05ac1ee83d5039a0da203cc037055602ec18a81fc801300dc15580b9016e02ec004811f03ee013c333825104a60ab413e81f907cd002601b82ab03fe06b410082070162198432b865906a60024036804506ce0d841ac80790052031c0b38364818f060c0c282be8163030c06380590d3202c434a41ff8c9e030c063867b016219da0fbc1fd03fe09841e841f58cd2015c344416b83ee07d413e825505720ab40b54213842607d2155c6970556015402b867e85571a5c32880530cc507f636f837c80cb0814043806482cf07f437740d181a2059c0b08672835b06b4155835900560d8a155c02500460e820d6c35506de009c1ba41678cda193402a866e81a319c408f866c80a30f0402880d106fe013c1f4816703f607f41f683d9038e085c1f0416787820144068837f009e0fa40d781f503ee0f840d683d9038e084c1f640d18276046408a836b065e059c04383ed055608240ef83d880a301441bf813b0232045406886ed07360eac0b2832f865e01821d5c3ab062a0fd405d865d01921a8a1d5c65b0d3a030c34f40d1822a0eac1d880e9013202c436682f30d92049c06886d90735034609d80d08ddf06b40fb46ed8276034a028c6ed0dde014408c811506d600dc1d580230c9e19dc06386788ddf014408c80b1022a0dac01b83ab0046193c33d80c30cf11bb61cd86eb073604e405880d08dd7038406746e9823a0bc236ac1390da90fce12f83f687cf097c1f343998732097c18a83f28dcf0e4c372c1e707111a5e32e869700b219e2371c31506f90ebe1d783828dc3095c12e831507a11b7e02783e48dbb0e641f9825f072d0e6612b825b07311b5607080d08d07027406946678daa1a0c02b8666875f096c1d7419f833e064a0d7c1af03ed0ebe18a83ae8db70a2407481470d7d1b6605d86d7862a0fd21dfc38504be0efa36ac05300aa195210bc1af042e07e2369c29505651b46102806286a7006400e864e86a30c340ac434f85ee0c3a1a6c20b00d103de04e80f6868f07f40d681ba868b03ac096433f835606ea19ec1750465093e114824e83870a6c0e1433b852a070a19cc32502b1017e015805e866f08a4118433581ce049a0b4c0e102d1017603d805c8667068c0f94275863609d2115c22b049d0abe14b82ae865f00e4104806485a70a5415b82150565087e10f808e833b0b4c020400f801e067218ac22904a50b3614782a082130254084427b856e0a5410a82ae82130b3405e4101820209ec084404180120102180c34706010b661a882d880030cfc00042cf867e0b3a007c34d001d0c4e18a831286130c5418442fb862a0bea16fc31505bd0cb6197832c86430cbc19042dd865e0b7218dc33906690b061a982c0862f0d4c19942e3866e0b8a172c34f05c909d619e827485830cec13a400185820002178c2910549018e15b82aa80c3018c154806085cf059c15542cd85d60cfc173809a85970bc40064103821e040a0cec31b0339003e165800e857f000400782cd057d0c1e19f831685e30bc400742e186a20c1a169c2d305c10c961a2830e860b0d4419242c7858e0c121a2c34706890c761a8831c8d9f039c07846cd81ce03ba364c35306091b1e363829e89ef1b2414f42e9869e0ba2178c2cb069a0b22169c33f05a50b0e16182f0859b0d3c166430384ae13da162c2c506051ae635c83048d97013c02d46c981e21b1e1a182f586a20bd2362c27301e11b0e0d181ee8d8301f40ac42c7858e0c2c0ac46bf82b203fc18582fd86a60bf235ec07b02b11aee0d58209006206ea35cc35305e51ade07280f0863f0d1c18f432386a60c8a35ac2db05ef0d1c17b46b3826203ac07b46b184ee09f40e14329869a0ca2357c28f05491ab60a082aa8d57082c155427984060aaa083c27f04f2043c05581068d53061c0f9462d8d52186c0e5862c8d5307440ee860e824303a40a381208b4f169c0e881d50b11169e2c281e70b4d) (q (ReplayFast.packedGroup 6 0x4bc095401d80de0072055c0ab04d1080e101806283af0cf413e816c80b700ac02d416582ca0754181416582ca07640f285c082cb10ac0e5842c825b059409685c50886075c30540f381ce03ca089c11305e10af60a982b280e3045c038423b86aa0a1431d82bd051208ec2a7435585120a1c15e827b0a960a1411d8626857b0af41aa825707c90d56142826707c50af6032863c804b0af4012802708c50af624b80230a410a06140849100461472140c025004e117a119c4350872077421e41c7835605b20c2c1850af1067604f819c830f08a41194161838e04fe14082bd03da079c221405587fa10040ee84048083010402a40fb81f604fc22a802708a504fe0118025096103ee20483f90056101a033c07b0d9500d601a806681770c5436e8161047a02ec1e7823f01f60f3205dc161047a090c12280fb07dd002e005838680cf04fc104806680170dc41e383c507860ecc05d800b0cd619740c3804f07790d4e1038175032905860b0834587ee095c36b413182620d1209bc20702ea04dc19e434f8266034a1a6c09f06790c5e14486c703f906e62e2802b08fd06a614483168313051c0fd815682d30ae409c814f02d105ce00f833e82db081c0ba81b8818f09040d4405983560a6c0e2405782da0624063817280830164020805680b3016402b4341840e06fa02bc66500a6197a020c0570d35007600e804084eb03a4091419d844e06720b0c23d02c108de13a8236867708a40ce432f865e0c32149c14505250ce635a805a865f0b8406640f980561ada066c0e702450116074814701f90066022801880e304fc07c406d82660332035c06b00e100660368018837b06f436740fb813e03ea07bc13d01ed0c9e04c80ce864b00ac36743198d6a1b3a18bc339053d0aae29e825d0aa507de0fb85c903ce1862085c10b0c8e0974303410b84ae0964304410582f20712056c105015a042a117c175045d091e12d82ea8123091c15540318412019c018809080c300c40428060861307ac2f642b5856a072c0f08584818303040ab430784c2096c2b342a584c2096c2ca425584aa15740f0856c84ab0774183401980320102123c25503ce0a92115c2470456185a152c5330a6e077429d427f854a09fa183c1e70ab10aee26581dd098d0abe26884ed03b6138a140c281085607ac2e2428183ca077421841c78576071c140861c81f300bc07c42ab855e1522151c1cf0b1e16940ed85b2839f0aac0f081dd0b1105960b281ce84a3027c06941cd854609440f181cd0ba90c0e0f081ed087d0bae17581e103961322175c4db03aa131a173c2e703c2072c2e842e78b92075430642b58b0607542cc42a38c22111c0eb85cc84a310cc0e4844a807300e403341a984ca06a2123c1a3034a18420e9c3230d8503c6360834f01e1073e0e785c103a610aa096c2a30b9e073421840b9825a057412380b904a1091e096824702b90a060f485cc848f0a0405cc09d01720ad40ee8246859b078c28842a38392078c22441cf839e07a421f414d823a0a8a095c14d02550afe0f78293841a0aca118c29304610aee15d81c6857b07740f081e5086105760ae825704b6138215dc1df03c6177a157c55103b614ea155c2ab0b390ab631f81a30c39058e0b185130a56076c2914163855a058c0f3850a855b14440f0851e8557079c2c142558a86078429b41c7889e10cc0ed844682cf0aac0b381c704a90aae15782ad05550abe305861d03aa1712156c1cb03c2173a155c5df039218ba12ac611039e1732096c25502590a960f581d103ce10b2048c091065d09fe13f81d903da173a13fc43103aa1122096c209037209fc09a812c853309240b0425582ea027604e825904b6095c26c424784aa096c181423b853202ac113824704750a4e12d825909a90a0612d825709d504a60768151025109e62da825f0981027604e825d04be135a12ac64704be13d2128c4e904be1902118c5fd04c213a20d8c07b036107fe06e81fe845706843144213862e0d020ffc07302b507f607280ee83f7037406641f980561b140db4115844a0a1408a41f783ba07842ed41f583ba07842ee416583be05920e3c1d103ce17020dec34f02b506c60ad8325053d06be12b85a2835305dc11b419d848e08c20c2c2570af5060e12b85208303095c31c417f83b60774241417d813e08c20b5c07b00b5059e0ed81dd038e17520b2c1db038e10b20b1c1db03ba144a061c2b90185058615a82cc82bf04f434140c3829e030a0aec4df04be18820aac2af02a5045608a829e827706c4140413784fa06f208fc11f0c960604353411f82fe05f4324411b84ce08aa08cc6c70d6d0456160834081f7089c11840d184fa09dc0e240c982820d32038c06f00e21afa063c3070631030e14b82b08003000417580bc817304d435540b784b214fa04ec60504c213ca046c2590c050196032803f07ae07841e7408984b217c2043c2590875019614383de80a30a4c08882a4806f027407c4009877e00dc00483f30735002615d80090d5d00fe0d58215067500de1cc8009007e0e34028836d03ba0e4c15e803700ca04dc1c080b1007600ac04480558d0219f402a8652810707ec109406584f20e4a028c065008707741c9403f8706002401f835703da0e2201fc03f00860db409d803100cd010e0b38391009e00fc02883270dce) (ReplayFast.packedGroup 6 0x5603d801500ae109200ac21903b6108a008c00302820a9c0ce80530dd2004400a83fc8023077c0f4847a801b01340018217011605041538133027a0674029804b0272003423580e709221ba4049803d07fe01f401380f10d02051c0888466801b04cc09e8141033a014c026804b0116085c006856b054e1ba413e8221002d0036025802b0006013403d82a7026604f40a0819d00a6022c10b81390dd2024c01e800d0ab610bc07380f10d02051c0888534801b076c001c217011605041538133033a014c026804b017e000c30985d703c61ba42264003854e014c00186e90ada109c0f1855c80070a9c00184930dd210040f1847e80070a9c0278003001a008c3748442801b0a9c0148543022600442214003809e07040d1802b04320c9403a82f305f20c8c16e8321066607bc02f81b70332063c001800d04220ca4164404d80960674000808b042e05040998139055201342ab85ab08ee16cc029859d064a00ac0d182f9064206dc0b7819502e1013610b8139033a000402685ad00a6166c0ed8586809b000409c80590b7204e4000804d00b2169412b825d0b6e165c114834c80b30674026813900a601640e6828080b304e40ce804d00a6168a026c08b02720504025813303b61554184804f04320c9410d81d305e5012e09e819d0096014c04582a705e204740264057809e0062026c057009a0b3428f4057881a105c0ed841080a706ac0bc8168809b07a40ef850a8097022c10b813d0282000409981390552012c29684650a0e14ac03d804d065608740cd8512809b13f42328527009e141c295807b05b20c1416586c3003e0cfc291404b827a04e4045820d054e000410b85270a560a54159814502821194283807b06a204f409984fd0282119402782e1060a048c092827303e6093418a83a6808f0c6403340298d6e1ae41aa400783461b0c19981b703b6083c126818d000e015a010c0cd02d6051431f82ad057d006e19f861c8033051c1638354802f039c22086130a82051c078401583be076c1fd400f82f20162000c019001e005c0738001042e0a9c36782f306461b2400d81e7017613dc13782830476013c00a81228037022c0a0837903ce006600780170002085c0a0801900360dcc36782f905ba019c1e5401b842e04e40a08019001e005c000801b035605b42c0825d0b19006e0ee859b0d9e0be416e82f30d920c8c0ee8473009e1b2c19a801b043607c200cc08b002e085c00c8021009e175a010c08b028211fa00cc0190116085c2eb4019801e000400b86cf05e61b240738123028a0cd4191808b054e0a54159820d03e2093418a85da802f0064099808b002e15ec0c2825d04520d342b240198266022c12a401783ce04cc1da400f811604f4099800f09f6079c27c400f811604f41d28217027a003c0f3850e801f0a9c09c813d00020064007807b027204f41cf400f8d960b5c16f82dd06460cc4188800f03ce13fa007c04f02b2056c0a2814b02921b4c10681e703e208740c58197002e09b41d4800e8033022c09e814108c2079c22d40018032022c09e8001053a058a000c01f05520cfc04581390002073a00dc24d062a168200ac29303dd004e044862080030aa400f8047067e006c00a829d0116085c0a08091002606e40f086130926013c000804d0095000600982a9003e011c19f8141011606e40f08493004200a400d8015053a024414d814502920004026c073021e0132000c0bf042e022c0a0861307a6124c02782a705660834073805302b60c3417a82e1060a0002029c2a7056608340a0808b0926085c309804f01ba033c04c86cd05e60bec191834b03de09bc14f826b0c35000636681ef03e2049c0d3824d012a0002009c015053a022c154801f067e024414d82170282006c15380bf03ba079c23d85c3079200a403d804f009605140a4814b05660834009815b01ba0834029821d06560bd419386cc80a709b42e5401380f60c3418882d9060a0cb402e81f1043a004c0c8404b865e0562023c01f053a022c154833f02c100b614d82b280370aa4099801a802b0aa409980150037007c045833f04a9005600a801f055204e414e808b067e0a8a00cc2a902e500560a380e90512007c04581c1028204f415480bf067e0364170812104ea00540ac86db061e0c2c023801d06020b4407e82e901b6025c05e825704960b040da82170032013c30a40198282125a00ac0e90512051c06c82e104ea01ac00d812105ea0a740258053003203fc162830106960c3c14f8157002a09ac06b80df05da0bbc16782e30102077422e802d000a07f200cc2f500320b44172816303fa001404a809a81b3051c074828905fe0c341a180fd01fe05640ab829f0032005406c82d5058609ac06f408b826604e4153808b020f0a5410a82bc8117022c10a827b03861ac4083433984ae096428c42cb8a4e1b2c232410784a6041c13440d182f20342140c2570b410866027802b043108861408441005610520c8c191032e0b2a045c14102720aa4153821501160882008c6cf00ee0ce2006c01100190d560a3827482e3164c0b88588861311c40ed8476860717bc12b85f085230794184427d82220bc210cc31900b50736114824902f907161d3846d005615ba0b4c2910389042606b8108806300d4018416584320d52097c10d02d104ae0b281cc80df))) (q (q (ReplayFast.packedGroup 6 0x2c01c8033004e091c09e8202805302140144033853a059c013c03302ea0d02010c0a1004d002e005805506a600840e581e10a19015619c800b8512004414f834305ea0c5c04c800b0072075c12b804701f207842404049802603e4246403984ae096401ac05103aa16fa005c2890016004414f834305ea0c5c04c834b062600d40eb801900b900d61448011053e0d0c17a86b7003e005c01a80390139011e30781d50b9500e61028085028201a201ac09d006a095c3164035828200c2012c1330405008e09a82028043146c0ea850a801700942d3802100160ad2010c0250022008c010819d01510086144829f06920c6c1a182f5006a00e407c80210b3100e604684fe804702a4008809f03ae0a2414f83430072075404b400b802e008c100803302be06fc0ba800a80730bd427f81fd04b202640eb8580801704c400540078066045c003403588ea072c23940258b4e005c03082b4803b01ac00bc01d002e107c0f68538802f00741b4801d002207940f58025006a00e42d084950c3201dc00b81a8807300940f581ed003a00fc2ed403583ca00741ea8025003a0a2400881ab041200d40dd8037874e007c08c402583da07642e8801d803a00e400e8037004a071c12c841a804b00740124037803a00dc01cc25700c500de0f6801d004a071c039402584ae015a00ec01d004a096c0584025803a016400e81ed004a071c0384025803a076412d825709cd00760af80390022007401b8049004a011c208404980920964207840d03aa071c20940498512004410080e509ee007c03c81bf02ea096421b81d5085100de00e829d00720a24008829f06860bd401b8055013603e40664037817a081c043401d8072004400e81e50742009614480e5035a13da00ec01d03da076401c828900220a7414f834305ea009403c81c7003e1adc03a4025806e012423e401d83d6079401c828900220094249801d0a3d00960f580390512004414f834305ea009410382590a2e0124243401d81ca007201cc1410da200e401a813e807305040088093016e030406382050071021e12b8086818f031c20880cd83ba105a063c289053e0d2c189834305ea0a7400c825904650306008814104121b4405ec0bd082e079c20640bd85120a7c1a182f50d6e007c19f827e816f0504049828900220a7c1a182f506960c4c05b86d103d6079428f801904b20a4205bc28900220a7c1a182f502820824368802583d607b40ec8511004a173a049c35f03da024a012c1730d6d000e0018025088902a612b825b0985016612b8058814f095c05b409b84ae1112010c59f0b4600842c1409784b2164204ac4e504be18ca049c2570b19023e12e85bc811b140428180210a09022e18384bc8113089c068408180860aba010c28b0041010e15d804303ce137200ac29d002901fe15b810680c7151c0f2842080af15340ec842080a714a40ee852080a317ec12c8634807b068c01e401180c608f40088051013e015c11a401180c608f4028805300fa05f403181cb002208fc06885d280a7018c122824303c2187a028c0530486018c028407d8b8e08fc2e5407584b21422031c19d00c501ce12c853080e301c42628259099901c612d82610b79018e04e823d00c6089c117406b814201c2031c19d00bb05740f0805380a6095c12f84cc80b708140a0806280270c0c12e801280a3016c028405782ea015c121823f00b9015e02b808d0c89017602e85e480cf098428c405f89ce09842fd405d84b216fa02dc25704be13ba02cc45104b6102a02bc25704ba1802029c5e504b6133a028c64504b613c200ac1e70029013e0ee81cb0bea0964315404d88ae0984244404b8002034a023c1e503c21032022c02b09ed00f602786a8806f144c20681d90a1900660fe86b70132007c06481ff003100be0a882d2805b03ac08b80f6805300bc0644027822e1aca011c033068d008611280c6803b008c27b401b828e030409040198282035200bc14505a5005632181f50c3500462f182570bc1003612b85e6800f04f401b4003804a100c01584188003050409982a9017e07040458001033a012c0268003000e129c23784a901ce003424c833f003e1b3c17982f505fa1b24186801100fa01fc0078469051a051c1aa812101fe01140ab801d014e02a416882d505d20b0c05e825701bd004600f86cf05ea0c3417c832d094e0a9c0de8159028a0a54159820d043a09b4256400d8002000c0a08007011605fc25340078116000410b8003009a012c0ce8133000e15f4154800d0c3a004400f801a802318fc0278029001e1542006c63f009e0a9c0d9802b064a00a417982f90aa20c8c36482dd05360082003c2170006000400385d903b60032003c007001a00040018133009e076c2b0400780960034015804d00f6000410b800302660a9c02d82db05ae0b7417b831f06461b2418886b702b2051400886c3041a001c016852e800f03cc003833480230c942bb400d809a01ec00082170006012c099800d0c2e15c40278017026605040008003088e04e402685710022043c045808f0d35004600c8548801b06740d582950209000e026804b033a022c0a0813d026604e40298003001a004415386e9012600f400a81df002e07a42ac40178046011a00ac2a70dd201ec00a80170056076c211804f0ce9005e37480510839) (ReplayFast.packedGroup 6 0x5f413b8251001a0a8400d8034801b00ec014825102fa09dc0a68001013e006c19b819d002a00441f8800d048200e40e48624802b000404f8337003606740be8223002a008c00f8001002a04cc1f8800d00720a2c0bb81c90c4a148c2b8826501ce08dc041822a8077027c0148251000205f413b801b025a05340b34039830218da01ac001025500a604f804b013e075c0ce802902f608b41148249013e033c05a80b3023e00d41e74029813e00a4067403584ae0052014c0290072093c05780b301c209241a28101000900a601c824f0166038404f833d049208f401a819d0046034c01d804b055204cc0c9819f02a6055414b8083043e04ec02080e306fe0df4014811506f500e60ce831504d100d602d820b033d00c612b808e803705d411a400381f6097c001401984ce09ea003c007033a001c19d809c800f00640038059003605040188019062a00e200cc007040a0adc356801a801f0a1c14283da800f0c5401a8007001e006201ac03d008a095c01a40458bf207542de403d84ba09640298050800f00f4031804503aa001a022c60f04ba17aa01ec06300360064011804500d200f40998128807b072c0278067010601ac17982fb06460d2c14f828502ca18c424e803d0bed01ae03582590a2a0c94242406b874e0c9424f406980c6006c0118045030e0d3c0b781cb00d20d0c14f82850c6609742fb406985ea0c74034825d0a2a07e424240698a4a15d419284a080cf158c12c857280c7012c00d40398072004a030c05104ba095c2fc4025804a08c202cc019025e006a016c05900590176011805780ae019c259405984be097425a405784ba097c257401980321bac00d403984ae097401c40438026097c0214055802e012612f82ea808f00dc12f825d03c21312022c23d066e0042019c0330976097425f4037806e17c413084e0806f097c12e84d28067098412f8568805b12e4130853e805300a424781a5092100a60d181a10935009e12f80808047057c00e4021802a007e12b8016803b0c5436e401b862a027200cc3150009005e02381cb03c2174a006c00d0bd1005617386370c4607242f3401383ea00542e5400b84260a7a003c5cb04ba16ea002c005000e002c1a9854503c214e2005c007000a0aaa003c005000e002c0534007800a001c12b854703961532005c00b000a01241d7400b800e001414e8090800f0d4c0538005802e002c009800500320084013807f05cd0016003800b051200441d380e5000a006418b829f09ee02641a1801f026e0bd400d825f02ba03e4255401b88b200ac26f400580160e9c00380130022006413c80050046006a00cc0070139004e003800b00320a2400b8011003a00a414f834306960b841898027004200b42bc801309d100b60ee815c8053001c0058278803b001c005801d0512004401b829f06860d2c17083130052022c1188147024205640ab807b018a1162014c0190042005a00ec01d003300640058007074e004413c8005003712f412f857e800b0a2414f834305ea07f41a5831305c2006c00240198016001c1d3828900220a7c07284f7003e0d0c17a81fd013202e400c802904c2032c12f802d026e12ac07c81b10c3100b600882310362122a014c4e903ba137c09b802583ce01c200cc4c10b5e07742d081370549004e0a38121018a055a003c00b0512005c0088013027a028c003802d00320a7c1a58313031215bc0f0855e8033001c2d081e10b15004e0098019017e002c1448011074e03941a9802909ee00cc002802503890016144829f06960c4c1a182e1062e039427b8005028e0484084815680670a24005801100520a7c1a58313074e0c5c04c80e509ee004c1a980330056186435e81b1028e0374036856e8067002c00c801306a612540ee84a28053002c00983a700320d4c0728289002211e402285a08027002c00b8013000e00a42f781e10b7900a60058289006e004414f8013027a0d2c18980a3031209742bf8017005a004e1448011053e0d0c17a800b074e00cc009800b003200cc1448011053e0d0c17a8029074d00ce019828900220a7c1a182f500160e9c35b801f00f21b8431a805383aa1792009c0f9002500a6014825d095500ce0058033007317f40f385bc8067002c019800104ba00e43208289006e00440058057074d00e612e800b003212aa014c48b01f217ba00cc00b05120044014829f06860d2c17a8313007200640af83a68073016c00b800b00721aec02985fd03ba17ba029c00b04ba190400b803903ba1aec0094039801600ce01985fd03a217e2019c25d00a20744320402980160a2400b80110066021401480378016165412e85b48067002c00b80330d7616840ee85ae805300a401b80c88067002c2d481d100b616ba005c6dd02be0044005803900660154024825700b2071c0298289053e0d0c17a80f903ba129202cc1c70002095c144861b092e148402bc317036202640fd405582be00e4019800b038e0004008820305120a7c1a5831306860bd400c818304ae077429440398152002c0198039009300041014039801600cc0e381af04ae07742d84033813a057c1448011053e0d0c17a800b00720154024828900220a7c1a182f5006601e2024c25704b2012419c405580160004368803984ae09642ff825904ae079c2df4033803e1adc19c400b802e)) (q (ReplayFast.packedGroup 4 0xc540024003800600d402e4003800e026401a800106860bd407a8003005600da001c023006a001c04c801500020d0c17a80ef04e203d400682b700420544158826301da00bc05d80130006013400580a50205005601a8005002a00640e5801b0236025200cc035006d005601a8007000a026400c8025002a007a012c03503c2011c1e74021806a008c010834300010086003809905ea003a00dc007013200b418b823f00bd003618a8297001a00160048004801b006c1478295001a18e40e483ce801b008412f802504ae0adc147800d09e9006e14780270c4a006c12f84e2804f006c14a8054802b01f400a82450c3d007e18b854704be12da00dc021056e006c1478021056e1894006801e804b0a3c0854021852a0a3c0b3401f84ba17ca004c2b900360c54004814f018604340558100801301bc004400f80ae1b3401940018002008408d8001001e007a009c11b00410006009803f0026071c000808904a60092009c0010026010c00c86dc80270a7401c8027002500e600f828500ca097c1ca4035856e006a018c29701da0544056402983ee095c009400180020942010c02100520d4c030402983aa00841a98031079d008614e8020803f02ec14f401b813e00340034015847e090c1e7400b850a002c11c4011813e001a006c09f0052) (ReplayFast.packedGroup 2 0x299068a002c000800700090006001835300020d0c17a80090022002e1a980028013008c0044003862a000a003c031000d000e014800300b60072004c0070132003a001c0350006012400b80038046002401a8003000a00bc0a18202800b))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11431 : (runProg 5 (evenMask 217) (s11431,get4 s11431 0) p11431).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h64 h69 h75 h84 h100 h108 h114 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u71 (R u69 Z318 69) 71)
  have u79 := (R u71 (R u69 Z324 69) 71)
  have u87 := (R u71 (R u69 Z325 69) 71)
  have u103 := (R u71 (R u69 Z326 69) 71)
  have u20 := (R u84 Z970 84)
  have u50 := (R u114 Z2560 114)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u63 := (R u127 Z3211 127)
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s11431 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u126 Z2386 126),Z4744,Z5743⟩,⟨Z780,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4999 u100 100) u120 120),(R Z7072 u28 28)⟩,⟨(R Z1388 u75 75),Z3575,Z5343,(R Z1388 u75 75)⟩,⟨(R u44 Z1833 44),(R u69 Z4192 69),(R Z5587 u100 100),(R u44 Z1833 44)⟩⟩,⟨⟨Z446,(R Z2503 u108 108),(R Z4810 u120 120),(R Z5783 u120 120)⟩,⟨(R u114 (R u84 Z905 84) 114),(R (R Z3118 u108 108) u122 122),(R Z5026 u120 120),(R (R Z7320 u77 77) u85 85)⟩,⟨(R (R Z1469 u30 30) u61 61),Z3713,(R Z5379 u120 120),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u57 Z2086 57),(R u69 Z4276 69),Z5613,(R u57 Z2086 57)⟩⟩,⟨⟨Z515,Z2672,Z4860,(R Z5847 u120 120)⟩,⟨Z1077,Z3321,Z5243,Z1077⟩,⟨(R u126 Z1546 126),Z3858,Z5465,(R u126 Z1546 126)⟩,⟨Z2189,(R u69 Z4416 69),(R Z5663 u100 100),Z2189⟩⟩,⟨⟨(R (R Z699 u70 70) u77 77),(R u62 (R u54 Z2792 54) 62),Z4945,(R (R (R Z6926 u70 70) u77 77) u101 101)⟩,⟨(R u84 Z1219 84),Z3471,(R Z5274 u120 120),(R u84 Z1219 84)⟩,⟨Z1638,(R u69 Z4008 69),(R Z5530 u100 100),Z1638⟩,⟨(R u44 Z2256 44),(R u69 Z4616 69),(R Z5698 u100 100),(R u44 Z2256 44)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u126 Z2393 126),Z4774,(R Z5750 u120 120)⟩,⟨Z803,(R u57 Z3022 57),Z5007,(R Z7107 u85 85)⟩,⟨(R Z1392 u75 75),Z3596,(R Z5352 u100 100),(R Z1392 u75 75)⟩,⟨(R Z1894 u5 5),(R (R u69 Z4208 69) u100 100),(R Z5591 u100 100),(R Z1894 u5 5)⟩⟩,⟨⟨Z457,(R u121 (R u114 Z2538 114) 121),(R Z4838 u100 100),Z5794⟩,⟨Z935,(R u126 Z3209 126),Z5049,Z935⟩,⟨(R (R Z1495 u85 85) u125 125),Z3750,(R Z5400 u120 120),(R (R Z1495 u85 85) u125 125)⟩,⟨(R u57 Z2102 57),(R Z4301 u120 120),Z5621,(R u57 Z2102 57)⟩⟩,⟨⟨(R u44 Z553 44),(R u114 (R u84 Z2707 84) 114),Z4869,(R Z6840 u28 28)⟩,⟨Z1088,Z3372,(R Z5249 u100 100),Z1088⟩,⟨Z1555,Z3862,Z5471,Z1555⟩,⟨(R u44 Z2244 44),(R Z4473 u100 100),(R Z5668 u100 100),(R u44 Z2244 44)⟩⟩,⟨⟨(R Z704 u70 70),(R (R (R Z2874 u87 87) u103 103) u120 120),Z4964,(R (R Z6971 u70 70) u85 85)⟩,⟨(R u57 Z1248 57),Z3519,Z5294,(R u57 Z1248 57)⟩,⟨Z1654,(R u69 Z4036 69),(R Z5539 u120 120),Z1654⟩,⟨(R u44 Z2260 44),(R u69 Z4644 69),(R (R Z5705 u100 100) u120 120),(R u44 Z2260 44)⟩⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z2426 u63 63),Z4789,Z5759⟩,⟨(R (R Z809 u72 72) u79 79),(R u121 Z3047 121),Z5013,(R (R (R Z7178 u28 28) u75 75) u77 77)⟩,⟨(R u84 Z1429 84),Z3618,(R Z5356 u100 100),(R u84 Z1429 84)⟩,⟨(R u54 Z1940 54),(R u69 Z4224 69),Z5599,(R u54 Z1940 54)⟩⟩,⟨⟨Z479,(R (R (R u114 Z2608 114) u118 118) u122 122),(R Z4842 u100 100),Z5807⟩,⟨(R u84 Z1007 84),(R u127 (R Z3259 u125 125) 127),Z5198,(R u84 Z1007 84)⟩,⟨(R u126 Z1533 126),Z3764,(R Z5443 u100 100),(R u126 Z1533 126)⟩,⟨(R (R Z2131 u73 73) u97 97),(R u69 Z4364 69),(R Z5635 u120 120),(R (R Z2131 u73 73) u97 97)⟩⟩,⟨⟨Z652,(R (R (R (R Z2769 u85 85) u101 101) u118 118) u125 125),(R Z4898 u120 120),(R (R Z6889 u70 70) u85 85)⟩,⟨(R (R (R Z1126 u70 70) u85 85) u118 118),Z3424,(R Z5256 u100 100),(R (R (R Z1126 u70 70) u85 85) u118 118)⟩,⟨(R u127 Z1592 127),Z3875,Z5492,(R u127 Z1592 127)⟩,⟨(R u44 Z2248 44),(R u69 Z4540 69),(R Z5676 u100 100),(R u44 Z2248 44)⟩⟩,⟨⟨(R u7 Z719 7),(R u57 Z2946 57),(R Z4979 u100 100),(R (R Z7041 u75 75) u85 85)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z3550,(R Z5304 u120 120),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z1723,(R u69 Z4072 69),Z5549,Z1723⟩,⟨(R (R Z2319 u46 46) u61 61),(R u69 Z4704 69),(R Z5714 u120 120),(R (R Z2319 u46 46) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z389 1),Z2454,(R Z4796 u120 120),Z5770⟩,⟨Z864,(R u121 Z3059 121),Z5019,(R Z7296 u77 77)⟩,⟨(R u84 Z1437 84),Z3665,(R Z5370 u120 120),(R u84 Z1437 84)⟩,⟨(R u7 Z1992 7),(R (R u69 Z4244 69) u120 120),Z5608,(R u7 Z1992 7)⟩⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z2635,Z4852,(R Z5814 u120 120)⟩,⟨Z1028,(R u127 (R u126 Z3294 126) 127),(R Z5219 u120 120),Z1028⟩,⟨(R u126 Z1541 126),Z3830,(R Z5450 u100 100),(R u126 Z1541 126)⟩,⟨(R (R Z2183 u108 108) u122 122),(R u69 Z4388 69),(R Z5650 u120 120),(R (R Z2183 u108 108) u122 122)⟩⟩,⟨⟨Z663,(R u62 (R u54 Z2780 54) 62),Z4933,(R (R Z6917 u70 70) u77 77)⟩,⟨(R u7 Z1135 7),Z3452,(R Z5265 u120 120),(R u7 Z1135 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R u69 Z3988 69),(R Z5522 u100 100),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u44 Z2252 44),(R u69 Z4584 69),(R Z5685 u100 100),(R u44 Z2252 44)⟩⟩,⟨⟨Z773,(R u121 Z2956 121),Z4987,(R (R Z7056 u77 77) u85 85)⟩,⟨(R Z1340 u122 122),Z3569,(R Z5328 u100 100),(R Z1340 u122 122)⟩,⟨(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R u69 Z4096 69),Z5568,(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103)⟩,⟨(R (R (R Z2347 u77 77) u101 101) u125 125),Z4734,Z5721,(R (R (R Z2347 u77 77) u101 101) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R u126 Z2388 126),(R Z4748 u120 120),(R Z5744 u120 120)⟩,⟨Z783,Z3018,(R Z5000 u100 100),Z7073⟩,⟨Z1389,Z3579,Z5347,Z1389⟩,⟨Z1873,(R u69 Z4196 69),(R Z5588 u100 100),Z1873⟩⟩,⟨⟨Z452,Z2507,(R Z4814 u100 100),Z5784⟩,⟨(R u114 Z908 114),(R Z3119 u122 122),Z5038,(R (R Z7332 u77 77) u85 85)⟩,⟨(R (R Z1470 u30 30) u61 61),Z3733,Z5380,(R (R Z1470 u30 30) u61 61)⟩,⟨(R u57 Z2089 57),(R u69 Z4284 69),(R Z5614 u120 120),(R u57 Z2089 57)⟩⟩,⟨⟨Z546,Z2674,Z4861,(R Z5850 u120 120)⟩,⟨Z1079,Z3326,(R Z5244 u120 120),Z1079⟩,⟨Z1547,Z3859,Z5466,Z1547⟩,⟨(R (R Z2238 u75 75) u108 108),(R u69 Z4428 69),(R Z5664 u100 100),(R (R Z2238 u75 75) u108 108)⟩⟩,⟨⟨(R (R Z700 u70 70) u77 77),Z2825,(R Z4949 u120 120),(R (R Z6934 u70 70) u85 85)⟩,⟨Z1235,Z3472,Z5275,Z1235⟩,⟨Z1644,(R u69 Z4012 69),Z5533,Z1644⟩,⟨(R u44 Z2257 44),(R u69 Z4632 69),(R (R Z5699 u100 100) u120 120),(R u44 Z2257 44)⟩⟩⟩,⟨⟨⟨Z267,(R u126 Z2394 126),(R Z4781 u120 120),Z5754⟩,⟨(R (R Z805 u72 72) u79 79),(R u57 Z3032 57),Z5008,(R Z7109 u85 85)⟩,⟨(R Z1393 u75 75),Z3614,(R Z5353 u100 100),(R Z1393 u75 75)⟩,⟨(R u54 Z1927 54),(R u69 Z4212 69),(R Z5594 u100 100),(R u54 Z1927 54)⟩⟩,⟨⟨Z459,(R u121 Z2544 121),(R Z4839 u100 100),Z5798⟩,⟨(R u84 Z952 84),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R Z5051 u120 120),(R u84 Z952 84)⟩,⟨(R (R (R Z1497 u77 77) u85 85) u125 125),Z3759,Z5401,(R (R (R Z1497 u77 77) u85 85) u125 125)⟩,⟨(R u121 Z2112 121),(R u69 Z4308 69),Z5625,(R u121 Z2112 121)⟩⟩,⟨⟨(R u44 Z559 44),(R u54 Z2726 54),Z4874,(R Z6841 u28 28)⟩,⟨(R u54 Z1089 54),Z3382,(R Z5251 u100 100),(R u54 Z1089 54)⟩,⟨Z1556,Z3864,Z5473,Z1556⟩,⟨(R u44 Z2245 44),(R (R u69 Z4484 69) u100 100),(R (R Z5669 u100 100) u120 120),(R u44 Z2245 44)⟩⟩,⟨⟨(R u7 Z707 7),(R u54 Z2891 54),Z4971,(R (R (R Z6976 u70 70) u85 85) u101 101)⟩,⟨(R u121 Z1268 121),Z3521,(R Z5295 u120 120),(R u121 Z1268 121)⟩,⟨Z1656,(R u69 Z4044 69),Z5543,Z1656⟩,⟨(R u44 Z2261 44),(R u69 Z4660 69),Z5708,(R u44 Z2261 44)⟩⟩⟩,⟨⟨⟨(R u7 Z338 7),(R u127 Z2430 127),Z4790,Z5761⟩,⟨(R Z810 u72 72),(R u121 Z3048 121),Z5014,(R (R Z7190 u75 75) u85 85)⟩,⟨Z1430,Z3619,(R Z5361 u100 100),Z1430⟩,⟨(R (R (R Z1974 u70 70) u101 101) u118 118),(R u69 Z4228 69),Z5601,(R (R (R Z1974 u70 70) u101 101) u118 118)⟩⟩,⟨⟨Z482,(R (R (R u114 Z2611 114) u118 118) u122 122),(R Z4847 u100 100),(R Z5808 u120 120)⟩,⟨(R u84 Z1014 84),(R u127 (R Z3260 u125 125) 127),(R Z5205 u120 120),(R u84 Z1014 84)⟩,⟨(R u126 Z1535 126),Z3784,(R Z5444 u100 100),(R u126 Z1535 126)⟩,⟨Z2136,(R u69 Z4372 69),Z5636,Z2136⟩⟩,⟨⟨Z653,(R (R (R (R Z2770 u85 85) u101 101) u118 118) u125 125),Z4921,(R (R Z6891 u28 28) u70 70)⟩,⟨(R (R (R Z1127 u70 70) u85 85) u118 118),Z3425,Z5258,(R (R (R Z1127 u70 70) u85 85) u118 118)⟩,⟨(R (R Z1600 u79 79) u87 87),Z3881,(R Z5503 u120 120),(R (R Z1600 u79 79) u87 87)⟩,⟨(R u44 Z2249 44),Z4561,(R (R Z5677 u100 100) u120 120),(R u44 Z2249 44)⟩⟩,⟨⟨Z758,(R u57 Z2947 57),Z4981,(R Z7044 u75 75)⟩,⟨(R (R Z1312 u28 28) u58 58),Z3563,(R Z5307 u120 120),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z1735 u50 50),(R (R u69 Z4076 69) u100 100),Z5555,(R Z1735 u50 50)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R u69 Z4712 69) u120 120),Z5715,(R (R Z2320 u46 46) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z392 1),(R u44 Z2461 44),Z4802,(R Z5771 u120 120)⟩,⟨(R (R Z887 u20 20) u50 50),(R u121 Z3060 121),Z5021,(R (R Z7297 u28 28) u77 77)⟩,⟨(R u84 Z1438 84),Z3689,Z5373,(R u84 Z1438 84)⟩,⟨Z2047,(R u69 Z4248 69),Z5609,Z2047⟩⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z2661,(R Z4856 u120 120),Z5818⟩,⟨Z1032,(R u126 Z3303 126),Z5224,Z1032⟩,⟨(R u126 Z1542 126),Z3833,(R Z5452 u100 100),(R u126 Z1542 126)⟩,⟨(R (R Z2185 u108 108) u122 122),(R u69 Z4396 69),(R Z5653 u100 100),(R (R Z2185 u108 108) u122 122)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R u62 (R u54 Z2781 54) 62),(R Z4940 u100 100),(R (R Z6918 u70 70) u77 77)⟩,⟨(R u7 Z1141 7),Z3454,Z5268,(R u7 Z1141 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R u69 Z3992 69),(R Z5524 u100 100),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u44 Z2253 44),(R u69 Z4604 69),(R Z5689 u100 100),(R u44 Z2253 44)⟩⟩,⟨⟨Z774,(R u121 Z2957 121),(R Z4992 u100 100),(R Z7057 u77 77)⟩,⟨Z1358,Z3570,Z5333,Z1358⟩,⟨(R (R (R Z1815 u67 67) u97 97) u100 100),(R u69 Z4104 69),(R Z5569 u120 120),(R (R (R Z1815 u67 67) u97 97) u100 100)⟩,⟨(R u126 Z2377 126),(R Z4739 u100 100),(R Z5722 u120 120),(R u126 Z2377 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R u126 Z2390 126),Z4749,(R Z5747 u120 120)⟩,⟨Z797,(R u57 Z3020 57),Z5003,(R Z7083 u85 85)⟩,⟨(R Z1390 u75 75),Z3589,(R Z5349 u120 120),(R Z1390 u75 75)⟩,⟨Z1876,(R u69 Z4200 69),(R Z5589 u100 100),Z1876⟩⟩,⟨⟨Z453,(R u57 Z2518 57),Z4816,(R Z5786 u120 120)⟩,⟨Z917,(R (R Z3120 u108 108) u122 122),(R Z5039 u120 120),(R (R Z7334 u77 77) u85 85)⟩,⟨(R (R Z1471 u30 30) u61 61),Z3735,(R Z5387 u120 120),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u57 Z2095 57),(R u69 Z4288 69),Z5615,(R u57 Z2095 57)⟩⟩,⟨⟨Z547,Z2683,(R Z4865 u120 120),(R Z5863 u120 120)⟩,⟨(R u54 Z1080 54),Z3339,(R Z5247 u100 100),(R u54 Z1080 54)⟩,⟨Z1553,Z3860,Z5469,Z1553⟩,⟨(R (R Z2239 u75 75) u108 108),(R u69 Z4440 69),(R Z5665 u100 100),(R (R Z2239 u75 75) u108 108)⟩⟩,⟨⟨(R (R Z702 u70 70) u77 77),Z2826,Z4950,(R (R Z6936 u28 28) u70 70)⟩,⟨(R u57 Z1239 57),Z3489,Z5280,(R u57 Z1239 57)⟩,⟨Z1649,(R u69 Z4020 69),Z5535,Z1649⟩,⟨(R u44 Z2258 44),(R u69 Z4636 69),(R (R Z5702 u100 100) u120 120),(R u44 Z2258 44)⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z2401,(R Z4787 u100 100),Z5757⟩,⟨(R (R Z806 u72 72) u79 79),(R u57 Z3033 57),(R Z5009 u120 120),Z7119⟩,⟨(R u84 Z1425 84),Z3615,(R Z5354 u100 100),(R u84 Z1425 84)⟩,⟨(R u54 Z1930 54),(R u69 Z4216 69),(R (R Z5595 u100 100) u120 120),(R u54 Z1930 54)⟩⟩,⟨⟨Z462,(R u114 Z2589 114),(R Z4840 u100 100),(R Z5799 u120 120)⟩,⟨(R u84 Z998 84),(R u127 Z3257 127),(R Z5054 u120 120),(R u84 Z998 84)⟩,⟨(R (R (R Z1498 u77 77) u85 85) u125 125),Z3762,(R Z5415 u120 120),(R (R (R Z1498 u77 77) u85 85) u125 125)⟩,⟨(R u121 Z2115 121),(R u69 Z4340 69),Z5630,(R u121 Z2115 121)⟩⟩,⟨⟨(R (R Z595 u75 75) u108 108),(R u54 Z2729 54),Z4876,(R (R Z6884 u70 70) u75 75)⟩,⟨(R (R Z1124 u85 85) u118 118),Z3384,(R Z5254 u100 100),(R (R Z1124 u85 85) u118 118)⟩,⟨(R u127 Z1583 127),Z3866,(R Z5478 u120 120),(R u127 Z1583 127)⟩,⟨(R u44 Z2246 44),(R (R u69 Z4496 69) u100 100),(R Z5670 u100 100),(R u44 Z2246 44)⟩⟩,⟨⟨(R u7 Z710 7),(R u54 Z2894 54),Z4975,(R (R Z7037 u75 75) u77 77)⟩,⟨(R u121 Z1274 121),Z3547,Z5296,(R u121 Z1274 121)⟩,⟨(R u1 Z1666 1),(R u69 Z4056 69),Z5544,(R u1 Z1666 1)⟩,⟨(R u44 Z2262 44),(R u69 Z4668 69),Z5710,(R u44 Z2262 44)⟩⟩⟩,⟨⟨⟨(R u7 Z342 7),(R u127 Z2433 127),Z4791,(R Z5765 u120 120)⟩,⟨(R u1 Z817 1),(R u127 (R u121 Z3056 121) 127),Z5017,(R Z7293 u77 77)⟩,⟨(R u84 Z1431 84),Z3620,Z5364,(R u84 Z1431 84)⟩,⟨(R (R (R Z1975 u70 70) u101 101) u118 118),(R u69 Z4236 69),Z5604,(R (R (R Z1975 u70 70) u101 101) u118 118)⟩⟩,⟨⟨Z485,(R (R (R u114 Z2612 114) u118 118) u122 122),Z4849,(R Z5811 u120 120)⟩,⟨(R u84 Z1015 84),(R u127 (R u126 Z3291 126) 127),Z5211,(R u84 Z1015 84)⟩,⟨(R u126 Z1536 126),Z3789,(R Z5446 u100 100),(R u126 Z1536 126)⟩,⟨(R u44 Z2140 44),(R (R u69 Z4376 69) u100 100),(R Z5647 u120 120),(R u44 Z2140 44)⟩⟩,⟨⟨Z654,(R (R (R Z2771 u85 85) u101 101) u125 125),Z4927,(R Z6892 u70 70)⟩,⟨(R (R Z1128 u70 70) u118 118),Z3428,Z5261,(R (R Z1128 u70 70) u118 118)⟩,⟨Z1606,(R u69 Z3976 69),(R Z5509 u100 100),Z1606⟩,⟨(R u44 Z2250 44),(R u69 Z4576 69),(R Z5678 u100 100),(R u44 Z2250 44)⟩⟩,⟨⟨Z761,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4982,(R Z7053 u77 77)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z3564,Z5308,(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u114 Z1755 114),(R u69 Z4084 69),(R Z5556 u120 120),(R u114 Z1755 114)⟩,⟨(R (R (R Z2345 u77 77) u101 101) u125 125),(R u69 Z4716 69),Z5718,(R (R (R Z2345 u77 77) u101 101) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z398 1),(R (R Z2478 u46 46) u64 64),Z4803,Z5772⟩,⟨(R u84 Z901 84),Z3071,Z5024,(R (R Z7308 u77 77) u85 85)⟩,⟨(R u84 Z1440 84),Z3708,Z5374,(R u84 Z1440 84)⟩,⟨Z2053,(R u69 Z4256 69),Z5610,Z2053⟩⟩,⟨⟨(R Z492 u66 66),Z2666,Z4857,(R Z5820 u120 120)⟩,⟨(R Z1046 u5 5),(R u126 Z3306 126),Z5231,(R Z1046 u5 5)⟩,⟨(R u126 Z1544 126),Z3839,Z5460,(R u126 Z1544 126)⟩,⟨(R Z2187 u122 122),(R u69 Z4408 69),(R Z5659 u100 100),(R Z2187 u122 122)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R u62 (R u54 Z2786 54) 62),Z4942,(R (R (R Z6920 u70 70) u77 77) u85 85)⟩,⟨Z1182,Z3456,Z5270,Z1182⟩,⟨Z1633,(R u69 Z3996 69),(R Z5525 u100 100),Z1633⟩,⟨(R u44 Z2254 44),(R u69 Z4608 69),(R (R Z5690 u100 100) u120 120),(R u44 Z2254 44)⟩⟩,⟨⟨Z777,(R u121 Z2961 121),(R Z4993 u100 100),(R (R Z7058 u28 28) u77 77)⟩,⟨(R Z1363 u28 28),Z3572,Z5338,(R Z1363 u28 28)⟩,⟨(R u44 Z1820 44),(R u69 Z4108 69),Z5570,(R u44 Z1820 44)⟩,⟨(R u126 Z2380 126),Z4741,Z5734,(R u126 Z2380 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R u126 Z2391 126),Z4768,Z5748⟩,⟨Z800,(R u57 Z3021 57),Z5005,(R Z7095 u85 85)⟩,⟨(R Z1391 u75 75),Z3591,Z5350,(R Z1391 u75 75)⟩,⟨Z1879,(R u69 Z4204 69),(R Z5590 u100 100),Z1879⟩⟩,⟨⟨Z456,(R u121 (R u114 Z2535 114) 121),Z4819,Z5791⟩,⟨Z932,(R u126 Z3203 126),Z5040,(R Z7741 u28 28)⟩,⟨(R (R Z1472 u30 30) u61 61),Z3741,Z5395,(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2100 57),(R u69 Z4300 69),Z5618,(R u57 Z2100 57)⟩⟩,⟨⟨(R u44 Z550 44),(R u114 (R u84 Z2696 84) 114),Z4866,(R Z5869 u120 120)⟩,⟨Z1082,Z3341,(R Z5248 u100 100),Z1082⟩,⟨Z1554,Z3861,(R Z5470 u120 120),Z1554⟩,⟨(R u44 Z2243 44),(R u69 Z4456 69),(R Z5667 u100 100),(R u44 Z2243 44)⟩⟩,⟨⟨(R (R Z703 u70 70) u77 77),(R u127 Z2862 127),Z4958,(R Z6937 u70 70)⟩,⟨(R u57 Z1242 57),Z3491,(R Z5282 u120 120),(R u57 Z1242 57)⟩,⟨Z1651,(R u69 Z4024 69),Z5538,Z1651⟩,⟨(R u44 Z2259 44),(R (R u69 Z4640 69) u120 120),(R Z5703 u100 100),(R u44 Z2259 44)⟩⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z2403,Z4788,(R Z5758 u120 120)⟩,⟨(R (R Z808 u72 72) u79 79),(R u127 (R u121 Z3045 121) 127),Z5012,(R (R (R Z7176 u75 75) u77 77) u85 85)⟩,⟨(R u84 Z1428 84),Z3616,(R Z5355 u100 100),(R u84 Z1428 84)⟩,⟨Z1931,(R u69 Z4220 69),(R Z5596 u100 100),Z1931⟩⟩,⟨⟨Z478,(R (R (R u114 Z2607 114) u118 118) u122 122),(R Z4841 u100 100),Z5800⟩,⟨(R u84 Z1003 84),(R u127 (R Z3258 u125 125) 127),Z5197,(R u84 Z1003 84)⟩,⟨(R u126 Z1530 126),Z3763,Z5429,(R u126 Z1530 126)⟩,⟨(R u121 Z2121 121),(R u69 Z4356 69),Z5634,(R u121 Z2121 121)⟩⟩,⟨⟨Z609,(R (R (R Z2766 u101 101) u118 118) u125 125),Z4887,(R (R Z6885 u70 70) u77 77)⟩,⟨(R (R (R Z1125 u70 70) u85 85) u118 118),Z3415,(R (R Z5255 u100 100) u120 120),(R (R (R Z1125 u70 70) u85 85) u118 118)⟩,⟨(R u127 Z1586 127),Z3868,Z5481,(R u127 Z1586 127)⟩,⟨(R u44 Z2247 44),(R (R (R u69 Z4504 69) u100 100) u120 120),(R Z5673 u100 100),(R u44 Z2247 44)⟩⟩,⟨⟨(R u7 Z716 7),(R u57 Z2940 57),Z4977,(R Z7038 u75 75)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z3548,Z5303,(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z1712,(R u69 Z4060 69),Z5547,Z1712⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R u69 Z4700 69) u120 120),Z5713,(R (R Z2318 u46 46) u61 61)⟩⟩⟩,⟨⟨⟨(R u7 Z344 7),(R u127 Z2439 127),Z4792,Z5766⟩,⟨(R u1 Z823 1),(R u127 (R u121 Z3057 121) 127),(R Z5018 u120 120),(R (R Z7295 u77 77) u85 85)⟩,⟨(R u84 Z1434 84),Z3635,Z5366,(R u84 Z1434 84)⟩,⟨(R u7 Z1981 7),(R u69 Z4240 69),Z5606,(R u7 Z1981 7)⟩⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z2634,Z4850,Z5812⟩,⟨Z1025,(R u127 (R u126 Z3293 126) 127),Z5212,Z1025⟩,⟨(R u126 Z1539 126),Z3823,(R Z5447 u100 100),(R u126 Z1539 126)⟩,⟨(R (R Z2161 u46 46) u58 58),(R u69 Z4384 69),Z5648,(R (R Z2161 u46 46) u58 58)⟩⟩,⟨⟨Z657,(R u62 (R u54 Z2774 54) 62),Z4932,(R (R (R Z6901 u70 70) u75 75) u77 77)⟩,⟨(R u7 Z1132 7),Z3451,Z5264,(R u7 Z1132 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R u69 Z3984 69),Z5514,(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u44 Z2251 44),(R (R u69 Z4580 69) u120 120),(R Z5680 u100 100),(R u44 Z2251 44)⟩⟩,⟨⟨Z770,(R u121 Z2955 121),Z4984,(R Z7054 u77 77)⟩,⟨(R Z1336 u122 122),Z3566,(R Z5310 u120 120),(R Z1336 u122 122)⟩,⟨Z1773,(R u69 Z4088 69),Z5564,Z1773⟩,⟨(R (R (R Z2346 u77 77) u101 101) u125 125),(R (R u69 Z4724 69) u120 120),Z5720,(R (R (R Z2346 u77 77) u101 101) u125 125)⟩⟩⟩,⟨⟨⟨Z440,Z2489,Z4809,(R Z5780 u120 120)⟩,⟨(R u114 (R u84 Z903 84) 114),(R (R (R Z3093 u28 28) u58 58) u64 64),Z5025,(R Z7309 u77 77)⟩,⟨Z1461,Z3710,Z5375,Z1461⟩,⟨(R (R (R (R Z2081 u72 72) u100 100) u103 103) u120 120),(R u69 Z4264 69),Z5612,(R (R (R (R Z2081 u72 72) u100 100) u103 103) u120 120)⟩⟩,⟨⟨Z503,Z2671,Z4859,Z5821⟩,⟨Z1076,Z3319,(R Z5232 u120 120),Z1076⟩,⟨(R u126 Z1545 126),Z3854,(R Z5461 u120 120),(R u126 Z1545 126)⟩,⟨(R (R Z2188 u108 108) u122 122),(R (R u69 Z4412 69) u120 120),(R (R Z5660 u100 100) u120 120),(R (R Z2188 u108 108) u122 122)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R u62 (R u54 Z2787 54) 62),Z4944,(R (R (R Z6922 u28 28) u70 70) u77 77)⟩,⟨(R Z1205 u20 20),Z3458,Z5273,(R Z1205 u20 20)⟩,⟨Z1637,(R u69 Z4000 69),(R Z5528 u100 100),Z1637⟩,⟨(R u44 Z2255 44),(R (R u69 Z4612 69) u120 120),(R Z5691 u100 100),(R u44 Z2255 44)⟩⟩,⟨⟨Z778,(R u121 Z2963 121),(R Z4995 u100 100),(R Z7070 u85 85)⟩,⟨(R Z1364 u28 28),Z3574,(R Z5340 u100 100),(R Z1364 u28 28)⟩,⟨(R u44 Z1827 44),(R u69 Z4116 69),(R Z5581 u120 120),(R u44 Z1827 44)⟩,⟨(R u126 Z2382 126),Z4743,(R Z5735 u120 120),(R u126 Z2382 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11431 ok11431)
