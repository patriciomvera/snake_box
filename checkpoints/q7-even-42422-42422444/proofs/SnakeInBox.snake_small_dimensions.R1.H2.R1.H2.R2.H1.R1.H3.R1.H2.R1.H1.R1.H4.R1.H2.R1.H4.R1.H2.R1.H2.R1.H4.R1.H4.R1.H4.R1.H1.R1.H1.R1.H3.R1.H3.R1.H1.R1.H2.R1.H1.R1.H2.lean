import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s14242 : Store4 := (node (node (node (node (node (lf 286725) (lf 12282388643) (lf 15906676909) (lf 109962706092076)) (node (lf 1220629) (lf 106115691405495) (lf 16577716415) (lf 12483117114)) (node (lf 1319063) (lf 48933166948361) (lf 3391803) (lf 126458870415456)) (node (lf 12416508069) (lf 6107521051) (lf 100065759117336) (lf 12751405118))) (node (node (lf 10000343173) (lf 1499191) (lf 132507192107217) (lf 7084387492795500675124)) (node (lf 47830433718291) (lf 9445602264933595545776) (lf 3162371) (lf 123158187999296)) (node (lf 15100813469) (lf 5436448837) (lf 3277139) (lf 7305793433487435923464)) (node (lf 90067113590792198824411146) (lf 15101321435) (lf 136349643374616) (lf 90067113590792198824411146))) (node (node (lf 13490004101) (lf 16711622839) (lf 1728691) (lf 102266795671606)) (node (lf 10330573015638421454856) (lf 1613893) (lf 3211535) (lf 125357748158536)) (node (lf 55528357404707) (lf 6107619411) (lf 3408241) (lf 114358605185036)) (node (lf 6936768500368374268044) (lf 7181475939) (lf 105563585773596) (lf 6936768500368374268044))) (node (node (lf 5435957261) (lf 846779546229620890) (lf 2023607) (lf 136351656640566)) (node (lf 14698373275) (lf 127007083520195) (lf 3309863) (lf 123152416637004)) (node (lf 15369412773) (lf 1108003719927611542) (lf 3383707) (lf 10067050518)) (node (lf 11216124835161333678124) (lf 9003074083391570215076) (lf 10469851164) (lf 11216124835161333678124)))) (node (node (node (lf 1597573) (lf 6863008549520194945170) (lf 62129856929871) (lf 1008900880974053420)) (node (lf 83417800140907063963435012) (lf 12953575607) (lf 140753462083774) (lf 8265123232001670463546)) (node (lf 1564827) (lf 110514274869385) (lf 3375425) (lf 126459138850916)) (node (lf 12416508041) (lf 120410617757850) (lf 7896071238244798824472) (lf 936856480538820676))) (node (node (lf 11074117765) (lf 7010591510958326464662) (lf 1153054011597390000) (lf 109963242962996)) (node (lf 118209782161559) (lf 9445602263833815416992) (lf 3293443) (lf 131954281152576)) (node (lf 123705863938201) (lf 5436465223) (lf 3277149) (lf 7674737322161552801800)) (node (lf 12483657899) (lf 14967070935) (lf 774704904928591900) (lf 12483657899))) (node (node (lf 221195) (lf 12416622745) (lf 2007221) (lf 8486367065097252634678)) (node (lf 720660063086346376) (lf 11953832472922519257092) (lf 3490073) (lf 136352864600136)) (node (lf 55528894275589) (lf 14698602707) (lf 3391859) (lf 93468420816916)) (node (lf 8707709976289488437388) (lf 15504023779) (lf 8855301932278463594524) (lf 8707709976289488437388))) (node (node (lf 3288604689) (lf 12685107373) (lf 2039929) (lf 105565599039546)) (node (lf 2214830107) (lf 126457260597442) (lf 3309867) (lf 123159664394326)) (node (lf 125906229436549) (lf 53332287348761) (lf 981890277923356679) (lf 93469494558756)) (node (lf 16174817457) (lf 13208400242012121219142) (lf 8855446047466539712540) (lf 16174817457)))) (node (node (node (lf 106663500726404) (lf 169328347742228) (lf 61030076833871) (lf 125355869110316)) (node (lf 99516339658901) (lf 1564855) (lf 2105569) (lf 8855446063959214129210)) (node (lf 1827007) (lf 114362699776136) (lf 3547567) (lf 136354877866086)) (node (lf 101166882275492) (lf 794701) (lf 10201169944) (lf 13288276038))) (node (node (lf 7231862348606289805445) (lf 9076653869361651826838) (lf 679987) (lf 119858847760436)) (node (lf 13745439023113) (lf 13624713411) (lf 3514795) (lf 8412679173491640680512)) (node (lf 2885984291) (lf 62128917192777) (lf 3457381) (lf 114358336749576)) (node (lf 26941055131685) (lf 1843297) (lf 8264952078723155656732) (lf 26941055131685))) (node (node (lf 80999653353768227677749252) (lf 9150449853405433594008) (lf 8121147447) (lf 12214435894)) (node (lf 828750302635262088) (lf 109964384813188) (lf 3178789) (lf 15301640268)) (node (lf 12148056227) (lf 14698569875) (lf 3424633) (lf 104463537258516)) (node (lf 4228243495) (lf 15504007331) (lf 1026906483658948636) (lf 4228243495))) (node (node (lf 1812111379) (lf 12953559197) (lf 25233924184) (lf 12482871354)) (node (lf 86322065875085) (lf 44535120453701) (lf 3211569) (lf 131955757547606)) (node (lf 10846928735012479320070) (lf 66526963769417) (lf 15033171979) (lf 11140792358)) (node (lf 3959857203) (lf 1108016365720846534) (lf 98967589650476) (lf 3959857203)))) (node (node (node (lf 2483200005) (lf 9002857885867424759956) (lf 1974385) (lf 8265105209906579554348)) (node (lf 810733705035423890) (lf 175926223028256) (lf 17249018049) (lf 12885524544)) (node (lf 53330676293657) (lf 1786059) (lf 3457353) (lf 1008926170412744794)) (node (lf 1400875) (lf 1826911) (lf 125354526933016) (lf 1400875))) (node (node (lf 581639) (lf 12953526455) (lf 2023635) (lf 12080463924)) (node (lf 18143619751945) (lf 14161600707) (lf 3211529) (lf 13422395464)) (node (lf 12013887651) (lf 16107839688) (lf 3391851) (lf 90169349013516)) (node (lf 1351106279510458404) (lf 1153045214564843680) (lf 7084387479601361141788) (lf 1351106279510458404))) (node (node (lf 11543879812) (lf 1414162721943142426) (lf 16712130775) (lf 125356540198966)) (node (lf 14698127515) (lf 56630687899719) (lf 3309861) (lf 16643981388)) (node (lf 12148121765) (lf 103367511432038939215052822) (lf 3539321) (lf 12349259798)) (node (lf 62126769446957) (lf 195719848542244) (lf 119857237147676) (lf 62126769446957))) (node (node (lf 12013707411) (lf 1564735) (lf 2105581) (lf 117660227125306)) (node (lf 846764701413228684) (lf 44535120453641) (lf 3522869) (lf 14630600794)) (node (lf 15503646887) (lf 1794139) (lf 7084324427007554584600) (lf 11409227818)) (node (lf 12550840499) (lf 1630363545429098538) (lf 8043618180232095678508) (lf 12550840499))))) (node (node (node (node (lf 77978150488493595035746308) (lf 12282388627) (lf 131957302001836) (lf 8265042159511796252716)) (node (lf 29138736029715) (lf 12953575611) (lf 140753999085790) (lf 131953878499386)) (node (lf 1564833) (lf 48933703852041) (lf 3440955) (lf 15033253984)) (node (lf 11208532105) (lf 122060489244874) (lf 837753098675372056) (lf 7674737355146901635140))) (node (node (lf 11074084997) (lf 11437512784544503578662) (lf 132507057660081) (lf 102266661453876)) (node (lf 47832447000599) (lf 9445602264933595545760) (lf 3195139) (lf 125357211287616)) (node (lf 15100813465) (lf 44535388872717) (lf 3342675) (lf 7674728314962298044424)) (node (lf 90068884478223274941366282) (lf 15101321431) (lf 6862963500321660567580) (lf 90068884478223274941366282))) (node (node (lf 13490135177) (lf 12953526453) (lf 1108019663920054450) (lf 7379562420672666271798)) (node (lf 84122774184073) (lf 55530236715075) (lf 3293455) (lf 126457259802696)) (node (lf 55528894275619) (lf 5839151171) (lf 3457393) (lf 9395961868)) (node (lf 8707709976289488486564) (lf 6778806339) (lf 7896071240443822080028) (lf 8707709976289488486564))) (node (node (lf 2214731785) (lf 855786745484361882) (lf 16577781975) (lf 8265105215404137693238)) (node (lf 120409073868947) (lf 127008023060679) (lf 3162411) (lf 1080987063388209228)) (node (lf 15369281669) (lf 1108007568553853078) (lf 12214255623) (lf 10335485978)) (node (lf 11216124826914795126800) (lf 1099008066820014244) (lf 131951865233436) (lf 11216124826914795126800)))) (node (node (node (lf 1335443) (lf 1482805) (lf 62129856929839) (lf 117659287601196)) (node (lf 10182728842672787832836) (lf 1581247) (lf 135255903944894) (lf 8412697184591615311930)) (node (lf 1826971) (lf 114912455598217) (lf 3440961) (lf 15301689444)) (node (lf 11879620745) (lf 794715) (lf 8043645190834743672856) (lf 13154058308))) (node (node (lf 13221601413) (lf 9076653869361651925158) (lf 974947) (lf 12080218164)) (node (lf 118209782145171) (lf 4765294659) (lf 3318163) (lf 136352327729216)) (node (lf 123708011454621) (lf 7449731147) (lf 3162463) (lf 891787498916200456)) (node (lf 102266125508770) (lf 14967070935) (lf 8855211860285916020764) (lf 102266125508770))) (node (node (lf 352267) (lf 16711622837) (lf 2023543) (lf 109963377180726)) (node (lf 828750302635278484) (lf 125907571876035) (lf 3162395) (lf 14362001484)) (node (lf 10773132750418740527108) (lf 14430134467) (lf 3252619) (lf 96766955749396)) (node (lf 3288719403) (lf 15369789635) (lf 109961632350236) (lf 3288719403))) (node (node (lf 5436088337) (lf 12685107357) (lf 206716307161176) (lf 7896071256936496496698)) (node (lf 2214830101) (lf 126458200129735) (lf 3391789) (lf 125358687682646)) (node (lf 1368103) (lf 66526426882121) (lf 622599) (lf 96768029491236)) (node (lf 131954281685164) (lf 13208400242012121219110) (lf 9150593952646429409308) (lf 131954281685164)))) (node (node (node (lf 872488965) (lf 101716973740181) (lf 61030076833839) (lf 11543593004)) (node (lf 99516071190661) (lf 1581121) (lf 2105537) (lf 109964048269376)) (node (lf 1318945) (lf 1663051) (lf 3178821) (lf 16107044970)) (node (lf 96768164659336) (lf 794653) (lf 117657945423896) (lf 13556711498))) (node (node (lf 73735) (lf 106115288719541) (lf 1666396739890462770) (lf 123157382692916)) (node (lf 48929945346069) (lf 14161584323) (lf 3547567) (lf 8412697187890150195264)) (node (lf 2886000675) (lf 132506252353737) (lf 3539301) (lf 9127526408)) (node (lf 26941055131661) (lf 6510223393) (lf 100066027552796) (lf 26941055131661))) (node (node (lf 95118293049477) (lf 34638576050203) (lf 7986798679) (lf 117659958689846)) (node (lf 1269787) (lf 125357547602052) (lf 3195173) (lf 15435874380)) (node (lf 15369281699) (lf 981902380672499858) (lf 3449251) (lf 114359142055956)) (node (lf 1450033) (lf 1035953273856082082) (lf 1080949679992700956) (lf 1450033))) (node (node (lf 5570207763) (lf 12685058221) (lf 140754200477940) (lf 963872580610654266)) (node (lf 88521223348365) (lf 48933166964805) (lf 3244337) (lf 136353804124246)) (node (lf 10847144907794593103878) (lf 53332287234073) (lf 868363) (lf 96768432144426)) (node (lf 3557187603) (lf 1108012517094375590) (lf 100067101294636) (lf 3557187603)))) (node (node (node (lf 4630683653) (lf 9002839869819446395028) (lf 202317723713616) (lf 8265123224305089069100)) (node (lf 810731505810817156) (lf 175926222913568) (lf 17248952545) (lf 1008911876090331200)) (node (lf 10625756950164750401552) (lf 44535388921925) (lf 3195211) (lf 1080987063388291168)) (node (lf 58827831877675) (lf 1576312652513886286) (lf 126454038577176) (lf 58827831877675))) (node (node (lf 9739988966106397196292) (lf 106115288719513) (lf 2023603) (lf 131953475846196)) (node (lf 48930482233365) (lf 15235342531) (lf 3227913) (lf 117661166649416)) (node (lf 15235113123) (lf 16107962577) (lf 3441003) (lf 93467883945996)) (node (lf 1351106279510458380) (lf 140752589553824) (lf 102265050841116) (lf 1351106279510458380))) (node (node (lf 11544002701) (lf 855787295844221098) (lf 16712130743) (lf 126456051843126)) (node (lf 102814874558611) (lf 56630687948871) (lf 3162407) (lf 1008923970718318668)) (node (lf 11611185285) (lf 1108007568553951430) (lf 3187075) (lf 107762206408726)) (node (lf 62125695672337) (lf 1099008066820260036) (lf 123155772080156) (lf 62125695672337))) (node (node (lf 14161191059) (lf 35738356244535) (lf 2105533) (lf 119859250413626)) (node (lf 846763051944411276) (lf 48933166964745) (lf 3359031) (lf 131956025983066)) (node (lf 127005875298467) (lf 6376087635) (lf 94568200896536) (lf 12349472816)) (node (lf 12148170915) (lf 1630361895557480490) (lf 837764095804915756) (lf 12148170915))))) (node (node (node (node (lf 1204357) (lf 12550824099) (lf 1957999) (lf 11543347244)) (node (lf 29139004465171) (lf 12953575611) (lf 140753999085758) (lf 136351925076026)) (node (lf 1826977) (lf 12101460473106039095364) (lf 3473723) (lf 131956428636256)) (node (lf 12416589991) (lf 122060489244826) (lf 102264782405656) (lf 891820484265033796))) (node (node (lf 13221568645) (lf 11437512784544503578646) (lf 1153054011731837136) (lf 105565196386356)) (node (lf 100615582834835) (lf 9445602264933595480224) (lf 3227907) (lf 126456722931776)) (node (lf 15101075617) (lf 5167947789) (lf 3359063) (lf 882780299661443080)) (node (lf 102815948431523) (lf 15101321431) (lf 94568469331996) (lf 102815948431523))) (node (node (lf 109961364447364) (lf 106115288703129) (lf 2040053) (lf 105565330604086)) (node (lf 101715094462613) (lf 55530505183301) (lf 3195157) (lf 13422641224)) (node (lf 55528894341157) (lf 5839151123) (lf 3482023) (lf 84672327663636)) (node (lf 8707655931444491223180) (lf 7181492323) (lf 8265006121918684200988) (lf 8707655931444491223180))) (node (node (lf 3288473609) (lf 12953559227) (lf 16577781943) (lf 8486466144289054965814)) (node (lf 1286173) (lf 127008023044291) (lf 3195179) (lf 1117015860944044108)) (node (lf 125906229502117) (lf 53332287348809) (lf 12214255627) (lf 101165807894560)) (node (lf 12953460909) (lf 1892455) (lf 136349911810076) (lf 12953460909)))) (node (node (node (lf 1597587) (lf 169328347856932) (lf 62129856897103) (lf 119858310889516)) (node (lf 99516071190675) (lf 12819325111) (lf 2105593) (lf 8412724206189379584058)) (node (lf 1564823) (lf 110514207752328) (lf 3473729) (lf 136354743648356)) (node (lf 12416491657) (lf 745549) (lf 8412580072309605793816) (lf 936857580050448454))) (node (node (lf 13221666949) (lf 9076653869361651925142) (lf 974899) (lf 1008905279020564532)) (node (lf 963870386017198226) (lf 5570601027) (lf 3326211) (lf 8043744292016778559552)) (node (lf 123708011454617) (lf 1712209) (lf 3318163) (lf 108860778528776)) (node (lf 12483649698) (lf 1827035) (lf 810733699934355484) (lf 12483649698))) (node (node (lf 614411) (lf 12953526425) (lf 8121147495) (lf 7896107283534492270646)) (node (lf 828746454143238280) (lf 125907571875973) (lf 3195163) (lf 14630469708)) (node (lf 10773348927599370608674) (lf 14430134419) (lf 3375481) (lf 101165002588180)) (node (lf 3154468903) (lf 15369789603) (lf 10469605404) (lf 3154468903))) (node (node (lf 5436219409) (lf 12953559221) (lf 25233924214) (lf 8043645209526441345082)) (node (lf 88521223397525) (lf 126458200121538) (lf 3522861) (lf 126458199326806)) (node (lf 56628540137507) (lf 48934106505241) (lf 622603) (lf 12349374500)) (node (lf 1466419) (lf 13208400238163494748198) (lf 1080949679992946716) (lf 1466419)))) (node (node (node (lf 1409359877) (lf 99517816152213) (lf 16175194343) (lf 131952938975276)) (node (lf 99516339626117) (lf 35738356162593) (lf 17249018097) (lf 7896107289032050409536)) (node (lf 35736342732825) (lf 99739700883462732043010058) (lf 3342661) (lf 16643981418)) (node (lf 101166211170440) (lf 630813) (lf 119856968712216) (lf 13959364688))) (node (node (lf 188423) (lf 12416639157) (lf 2007251) (lf 125356405981236)) (node (lf 18143619768329) (lf 15235326147) (lf 3383707) (lf 1008911876761583680)) (node (lf 11476967587) (lf 131956429430984) (lf 3359079) (lf 81373255860236)) (node (lf 24741897609229) (lf 140752589668560) (lf 7896026204447548293148) (lf 24741897609229))) (node (node (lf 94568470126724) (lf 1414164371814629418) (lf 7986667575) (lf 119858981978166)) (node (lf 10404368996933625331722) (lf 125357748953220) (lf 3227941) (lf 868428)) (node (lf 125905692565667) (lf 103367511432038939215151126) (lf 3473785) (lf 9932832788)) (node (lf 62126769446959) (lf 1876069) (lf 1116978477548535836) (lf 62126769446959))) (node (node (lf 1812127763) (lf 12685058205) (lf 1153058410315284664) (lf 981886979388571706)) (node (lf 720662262378037388) (lf 40136939708425) (lf 3391797) (lf 123159932829786)) (node (lf 12282290339) (lf 66526963769369) (lf 6346382606463792283672) (lf 12349423658)) (node (lf 3959873587) (lf 61030076604459) (lf 102266124582956) (lf 3959873587)))) (node (node (node (lf 4630814725) (lf 9002857884217955877012) (lf 202317723713584) (lf 8855446056262632734764)) (node (lf 810733704834072708) (lf 106115691323553) (lf 17248952513) (lf 117660629778496)) (node (lf 10805813401) (lf 5436448843) (lf 3244363) (lf 2007224)) (node (lf 58827831894059) (lf 123710025195735) (lf 10201415704) (lf 58827831894059))) (node (node (lf 79791760533807327459983364) (lf 136902151184567) (lf 1859795) (lf 136351522422836)) (node (lf 10330573015638421454868) (lf 14161633475) (lf 3244301) (lf 119860189937736)) (node (lf 8338730055520019054755) (lf 131956429430984) (lf 3457387) (lf 96766418878476)) (node (lf 1351104630041640972) (lf 1859683) (lf 8855274910680699322396) (lf 1351104630041640972))) (node (node (lf 9961593105863934033926) (lf 855787295844221082) (lf 2023655) (lf 12214681654)) (node (lf 120407060603027) (lf 98530627489893313900199942) (lf 3211559) (lf 119853881704524)) (node (lf 15369347237) (lf 999917328870719638) (lf 3219847) (lf 936831191771381782)) (node (lf 62126769446929) (lf 1099008066820260004) (lf 125354795368476) (lf 62126769446929))) (node (node (lf 12013723795) (lf 35738356244527) (lf 1941693) (lf 123157785346106)) (node (lf 846764701413179532) (lf 48933703852101) (lf 3522871) (lf 136354072559706)) (node (lf 126456052375714) (lf 6107586635) (lf 7084360455804573614104) (lf 11811881008)) (node (lf 12148170899) (lf 16175177957) (lf 105564659515436) (lf 12148170899))))) (node (node (node (node (lf 1335429) (lf 12550824083) (lf 62129856929895) (lf 963864884029259820)) (node (lf 29139004497941) (lf 12953575607) (lf 140753998954686) (lf 8265105217603160948794)) (node (lf 1269911) (lf 114912455614661) (lf 3350935) (lf 136354475212896)) (node (lf 11879637129) (lf 122060489179290) (lf 105563317338136) (lf 108864805060676))) (node (node (lf 10000375941) (lf 11437512780695877238806) (lf 1153054011731837104) (lf 7896071253637961613364)) (node (lf 14429659287) (lf 9445602264933327044768) (lf 3260675) (lf 12885770304)) (node (lf 106113677893785) (lf 5436465227) (lf 3178845) (lf 107761266884616)) (node (lf 11544125602) (lf 1843423) (lf 7895981168451274506268) (lf 11544125602))) (node (node (lf 106507) (lf 136902151184565) (lf 2007269) (lf 7896071254737473241142)) (node (lf 6789122479188201341064) (lf 55530236715013) (lf 3277077) (lf 131954818023496)) (node (lf 55528357404677) (lf 12470404365078690807826) (lf 3359091) (lf 90169885884436)) (node (lf 8707709974640019669132) (lf 7181459523) (lf 8412580074508629049372) (lf 8707709974640019669132))) (node (node (lf 5435957257) (lf 12685107381) (lf 16577650871) (lf 8855446061760190873654)) (node (lf 18143888236565) (lf 117661167575234) (lf 3244331) (lf 119861129461846)) (node (lf 125905692565637) (lf 66526963769431) (lf 12885426183) (lf 10738139168)) (node (lf 16174686381) (lf 61029808136231) (lf 8412724189696705167388) (lf 16174686381)))) (node (node (node (lf 1597603) (lf 169328347856916) (lf 62129856897071) (lf 123156845821996)) (node (lf 99516339626131) (lf 1564859) (lf 2105585) (lf 1008908578226700346)) (node (lf 1826967) (lf 114362699792520) (lf 3522881) (lf 15435907174)) (node (lf 12416589961) (lf 745501) (lf 109961363914776) (lf 114362497499206))) (node (node (lf 13221798021) (lf 9076626847213796245654) (lf 811059) (lf 117659824472116)) (node (lf 1253401) (lf 13356277955) (lf 3482023) (lf 8265105220901695832128)) (node (lf 2617548835) (lf 62127843434569) (lf 3391845) (lf 936823495189987336)) (node (lf 1417261) (lf 1827031) (lf 98966515908636) (lf 1417261))) (node (node (lf 1155085) (lf 16711688377) (lf 8121147479) (lf 8265042165009354391606)) (node (lf 828750302635278472) (lf 125357748953282) (lf 3178785) (lf 15033172044)) (node (lf 10773348923200854310916) (lf 14698569923) (lf 3408249) (lf 12349243412)) (node (lf 7449468971) (lf 15504007363) (lf 963856087936237596) (lf 7449468971))) (node (node (lf 1543675923) (lf 12953559213) (lf 206716307161176) (lf 109963645616186)) (node (lf 103914654638235) (lf 1646665) (lf 3178801) (lf 14362165334)) (node (lf 56628540203047) (lf 66526426882073) (lf 15033171975) (lf 11006574628)) (node (lf 3691421747) (lf 131407143297191) (lf 7084360466799689891884) (lf 3691421747)))) (node (node (node (lf 2483101701) (lf 9002857885867424759972) (lf 16108085478) (lf 136350985551916)) (node (lf 702645114753925252) (lf 175926223028272) (lf 17249018081) (lf 8265042170506912530496)) (node (lf 35736342700049) (lf 1663170) (lf 3293511) (lf 1008923971389489238)) (node (lf 101166882259080) (lf 1567305452923486236) (lf 123155503644696) (lf 15972810840))) (node (node (lf 319495) (lf 101717107974297) (lf 2023651) (lf 126455917625396)) (node (lf 48930482233367) (lf 13624729795) (lf 3178761) (lf 8855446067257749012544)) (node (lf 11476983971) (lf 15034097864) (lf 3457383) (lf 82472767504396)) (node (lf 26941055082509) (lf 140752589668512) (lf 8855256896282189807644) (lf 26941055082509))) (node (node (lf 10470137988) (lf 1414164371814629402) (lf 2040055) (lf 123157516910646)) (node (lf 12550643867) (lf 1630279) (lf 3260709) (lf 16107044940)) (node (lf 125906229436579) (lf 103367511405016791359471638) (lf 3506553) (lf 101165136805910)) (node (lf 35737416605713) (lf 195719848542276) (lf 117658213859356) (lf 35737416605713))) (node (node (lf 10134659219) (lf 12684992669) (lf 140754200461496) (lf 1008908577555447866)) (node (lf 846764701413228692) (lf 48933703852103) (lf 3424565) (lf 125358956118106)) (node (lf 15503515811) (lf 66526426767385) (lf 85772107743256) (lf 882798991359115306)) (node (lf 12282405043) (lf 1630363545429098570) (lf 7896044227642150830124) (lf 12282405043)))) (node (node (node (lf 9463472261) (lf 9002857885867424645268) (lf 202317723467824) (lf 100067638165556)) (node (lf 810733705035423876) (lf 7121298999747529801888) (lf 17248821441) (lf 119859653066816)) (node (lf 12953329821) (lf 5167996997) (lf 3260747) (lf 101164197281800)) (node (lf 58827831861283) (lf 15101321435) (lf 131951596797976) (lf 58827831861283))) (node (node (lf 9740205138888510980100) (lf 12416639129) (lf 1859763) (lf 837769591349788726)) (node (lf 10330573011789929414664) (lf 15235375299) (lf 3162383) (lf 123158724870216)) (node (lf 1351717) (lf 1728595) (lf 3285391) (lf 12349177868)) (node (lf 97318390243469) (lf 6913040483) (lf 864776895462899740) (lf 97318390243469))) (node (node (lf 1140957193) (lf 855787295844155546) (lf 2023639) (lf 131953610063926)) (node (lf 120409073885339) (lf 118210990497987) (lf 3227943) (lf 1026943867054456908)) (node (lf 12148056197) (lf 1108007568553951382) (lf 3416479) (lf 114359276273686)) (node (lf 11215908654132681342992) (lf 1099004218327990436) (lf 126454307012636) (lf 11215908654132681342992))) (node (node (lf 14161240211) (lf 35738356211759) (lf 140753864851644) (lf 125356808634426)) (node (lf 1319067) (lf 44535120437257) (lf 3359035) (lf 125359358771296)) (node (lf 11879637157) (lf 6107586587) (lf 98966247473176) (lf 1507416)) (node (lf 12550856883) (lf 16175177901) (lf 7896071249239915102252) (lf 12550856883))))))
set_option maxRecDepth 524288 in
private def p14242 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xffc23f48398f9e1ef241bc0df03fe09723c7c78f06061e4241ac4330a9920ce1e483dc80bb017418a427d84fa0952418c4f5041911ce1df83d688af115c239482f84d6037c07b482d87920fca3dfc7bf053120a621e84410279007e00f8044904f118424244c3806a130a412c50b08e1112e413882508960d241d18829013d20ae15f831690530e8c083835e904f1bec1c686d6904b113c37847e184ca1f8220ac415104711742414821889a11aa40fc46708852076176830c88b7116c120847490370f041eb481988ce0d7a40bc2370fc51fde23082890fed205616283d68fb311f423c87d88a8711f42a1481388ce0d6a408c407078a0fda407c2cb059a0042406c3c107b206ee0dd8532838305640e0480b82b2087a404c7750e7e06cc3bd44fd88ba13f2403c279090920161368216900704b41544801880a12223ffc3fd08fd1ff6171830c8ff707bc043820e8ff3153c27a87d689930f041ec445588aa13223fbc493090d141628c850489671144112846f096615622b0c4490ac112661d183b688b3116409dc49908e904e609c813b0885008e011804487cf1e5c3b883e70f211fd61e087a28fe71e8423647f185be00423f7c3490a951fb637c838d0da91fae29683f88fd3107425dc4af0aa91236285879a88e7123423940518976014200dc01b01151f9e24884828fcb125c23942a78396077c15381a08fc707dc13a82188fc30a040ff825a8fbf0efc1ec424f849e131a3eec09104311f360ac8216813f0d241c24099813e001404c42e9856e0ba227cc3b702220a8a16ac3fd08510b3e167800905a906ee27c820c808f011c02581ba82cb059410e47ad893611fa3d5c04301a11ea624d833307751586136847e8abf07dc10d455d84da08622adc12b0545154623380a906bd152e06f83848a93010c1884547893a07a415445458a9e11ba29fc3cd0796004229ec26908fd14ee09083b88a17142c14c41bb83b206ea29bc279053114d60f882588a63013402583fa8a5b154429d452983ca0a82240c48104b90fee1e083fa8a4f0d241c142bb87460ed215cc2bb0572110a291c275042d0aae0fb82168453117c24883a3090d06fe0df8058823704c40d18229029d00e6155803880ab015408d45218116146e25b84a6838b0abc17641c1838a11f40e04511856a0acc2214363891a0d8a118c49108be0e8c241422989aa139a038c229087608c200ac071002904ce0e6813285bb0c0c3d6403f806600fa01dc033007505c601b81708347012c0d140d580920352028c04700a100e601c82dc862b013418a44eb8abe13aa252c54b094913562a584d480ab156c02a44a18ab61282287c5110a1d13e628884f889db144427645198a8a14f228ac5450a6d141e2a2851889d3151429844338ac210ca272c5610a690d1e283834689b3141c28a44d38a5a1362265c53f099512b629f84ac8947157425144cf8aba134a219c54708650e5e2938396899714a41cb43478a460d1a256c521068d000e2568002895312a400144a7894e000a252c4a50005128e25180028943128400140578056015a23bc44508ed131e22287a887bb111c1ee421b8892086a10ec44904390f6e22383da87c7111c1f143df888e0f7a1f0c44707c108662248218843f112410f42178892085a23ac44508e9131622487aa8983124423f42a78f9a1392044c0f301110a7e153847b053d12fe2ad84ca82e700dc0b944b78a7e131a255c3330851017602e84c10aba146a000c03300ba12fc2ad84b7007e000425544bd80ba12fc2ad84b7007d12ae255817281cf157c2a484328113009c02b40638006017426784a2807b14b42744015802a00cc03180e7007a131404444bb897612f20d0c04b03411f6e07f80fc8a03157c2804553825a0eea285c50b0aa3154c2a844c38986017227fc1f1041d12d614b84b509fd1426284820c8fb304ac15247d783e2083209ac13503551316262855d09711f56086822e8fa7040c15444e38ab6138a26fc54b09bd12ee2a584ba8f9f142423647c18f8211b202ac4bf00b900a601480548267012c01b81330f9e068c26e855d09c91f4601b87cf826605ca3e6c55d09e11f2e0e187c9826e06b226dc55b09b513362ae84cc899f1574260411b899e046a3e3c01f00b114e609583b889c3157c29c44ab89c2017425584c289df077c02e84ef0ab612fa2a1c0f901ee009c02c44af895e150a27ec48f082a1212259c4b309f91ee63dc84fe8f8b07c43e1c46f0f83083c284c54f09eb157c27a423d88b6111424c823d08e912d625a85088f7f142427dc56109f51ef60f7820e8f77010c18744c981460892258c4b109911ee62b0854c88e7111423945258ac2149212fc25d04be08140d344f78aa613da3dbc00b001a0f4a289c2c90006144c2ad84a08f6b001400682d08f6709843d8c135034d1ebe224824304da085a23bc49708ed1eb617b872c8f57099c0fc82168f53126423b452b8ab614aa1b1c44508ae11d21aec36308720d723d3c44902c20f8a3d2c34b069a110421a821702af05a40ab80108f4711b41ec87a18a9e14be2af852e8f3f113c1b7846e8f3b1c141b386f08f371144237479983b2107a34bc1f504f6095234ac13702f9193e327836706d61a5a327c69506e21aba326c64f0c9a0dc4331464f86ce0dac32741b983b206e2182c2d90609) (q (ReplayFast.packedGroup 6 0x3761a880dd1181243606c838492170cdc214415782ae1f54047821892130abc3ea490786e219ba1a6c467069924161ee843f07960f3410e8903811e00423eac1fb03fa0042383c2010406004235fc58f06ea1afa1b9c5a106e61c1a115c7d5045523d606c811d01ed1aae47a86aa9203047407e40a9815201c247fc091043d217e42f86aa91fb043c038407980f201ec22148fb82521ea247cc34f062d23de1b7859e91eb1a741b785868dcf16541b786e68b270ddc2c948f38c160dbc2bd48bd8dde0dbc2ce489d8c160dac300436d8d260dac34e40c9820e03221b0c6f30b420db4364435b86c2043c1ad488f8782205243ec10701ed120e24883b50842120a3abc3c107ed151e12185468ac3127c130c4030ac1097e051875683ff21540ff81f904c221f412f888f0c1921f644e887c911f18c44478654913b0e3431581450a12194243ec38d0c091f96472821684c309843f2825f0df91f9621d87e51111215e1c686308fdf101c42b4543850a08a215dc491057511161ce87ee84c3111413086fc888b035c444826b088a150c12e46fd913a1bf242ac26b051e22f2429c88909220e7c42a885310f923c61ba859891df0d9c37548ed872219420ddc1bb07b123ae231844300bf0f3c02f48bd81ae09721e8c3d1117923a606f825c9123127444848e786ce182a1d9c1d90f320ecc14d45e7851a11842f348e582a2057c00844ed88ca05e41e782e107e5097e220825e837313b40dc48e382220c62470c41d036214ca2a2c4510a89237e19583148f4311ac3d084c890a30e442c845e783fe179c42848dd81a603da459c1d91165236e1c5860c8a670f041fc44ed89da132212fc0df04d6097c2a5426181be09ac13044ed89da14ca46cc1ef101b0514406450d83b21e64286829691af07ac0c946d187221b4246ac24b06c521ae32c859901461baa42dc2b905d90e6607b80f9004e026a15ec44f10b50986130825f057a0e1a1aac39906a90dce1b986c88a1b12bc286434b869621aa3eec2490fb9234e12287dc91a305841ef48cf8696110a466c09502d20872465c02b01f52226135889901be097c44445438206150a464c1d90839231e16683de918b0e4431548c38e0e0e4436c48c1862e0e22444c0df11120e1a45fc3910da922f60bb83f291770f241ef48b987fa20ca45bc3fd07c522d612680d09167046414d48b180b203ea457c025032522b635c83910d7d22ae0b183e291530ea43f747eb8fd611b242fc6a106e21a4a42dc3c5080e224a1b2c85f10b60d92453c38b0df50816102825a914b049c07b81070195217e374870706d61afa1b2c6f306ca1b22422c3c5080e0fe2418c25d040b081410380108e330f3409e46e588a2113c32346e1850a0a8a331c44f08a2198a36fc44707fa211236ec85f062d186e17383f284bf044412f46098c360e34304442d8f46153c2178830837710b40dd469b89d6153a316c62d07220e2c36e462d8e320e3437045eb880a109a29ec3ff0a79179e028825a834f069c13045d58f4211aa0a9c3cd02a60f722e8c463088517162e285d5072217aa2e2c39507261b922d8c5b107220e4c2e845bf8b7e1a6c1ca85c48b7f0e441c985be8b631b7c1ca85e68b5b16b431683950b6116b61c883930b59217e1fe885e914719541c586568b9b0e342e648a191420e2c1c785da91431bd41c985d8913f1a7c1c686988def1bdc1c686d08fe71fcc40d489d871a1b6244cc899071a0e2c367489b8da60e4438048998d9a0e4437a48978dee0e2c37f48958c620e34315454583de039c2a245af8c560e542d74853857a214a449c2d906d6224a070c0e1051e0e1421c84869127224c23744e589ca1532449c5550a2a0fa229bc1130a6d22460f482a0911f0514284c5090f3521f613580df10f9116e24a845a911b118c171835a91170e543684889857a14d2443c44d08d9221609683b691070514440c1ef041914d6135853490ff13540a5487d870a10d423f487b84ca07fc140825c8017002c0d3487990ee17341c885da90ef0e4c1ca86ce90eb17941ca86d890e71a641ca85c090e31b541ca85e090df074c0e142bf857e0f4a436c2b7062d14260f7850890d7117c2214869847201c224bc37106d61c5a246c27b09191116222849708fd219e1a5801090cb079c0e448638922208a430c32d083520d61e2844d1069217e15f82b107b5217621e843706b5216e1b383710d750d361a6844290b30b8c3e8485785b20fa241ec0430191209e1b385928aa30d242a84787907a1e1a24cc491093112ae24d84aa802b02e400a47dd84ea1f7240bc493104d105604888168633123c20a42bd86320c5c00782bd0a9606aa42ac0df070d214e23e853581be0e14220826080930124025853490a307fc115484f865a0eea413c289104d213621f83f29097107c25d84708fa3117c1a483a906b51e3e1d4809e8e63124424342dd8b2a0e3c2bb403b80761cc416e873280771f443c74013802600ea09bc02100ee030c04b405f87a20042028c137034d00ee02f8051007520ee13b849b1075212626784dc908f012403a806286d30da41b78706906b20d42364845891e11fa421c1d90535210625d841a907f04bc0b8479183361a5a3c3c78706021e4241ec2f505f61e2a3e8c2fb05f21e52396c1cd0fa113c626784f08e4f1cb417987269077) (ReplayFast.packedGroup 6 0x423fcc3950dad1fae248873102060eda1fcc46d0a9e13843d581b107f11b8e29784e110360c7c40845e9889a1faa2e9c27310150fde2f485d307261b8a18dc31b07ed1f8e3fc846a8a5b208429688448f9f0e542e5478586d6182a3c1c3950d9519862c0865306de1982395c2e908c60d7a119c493050a0a920b3c7f7051208cc43341558802059c0aa880e87b708d43f1438988f60e220b3c3db0a7e059c1f145d98206256a24cc45f0746121c08184988b9b17342ec44e5889a13922f4c391072a17a2394c27b12a11c8623d87208e47072c08d438390560e0a390c3a90f1e117c0848486809b10ec220804c883b127c4424329893e259a01cc32900710fc623183f087df0fbc20b440f84921f3a1b0c463128d0c0e13a8904860309bc49142fb889e224a17bc035108d0bd62c7836081c30eb407042f386020bd417d82f705e61c8a180c40f06060c0417e872886071e0c1818720881f1cac3c241d583aa103c20e481984f61fc2409c2390aa102f605180bc8aa3124c2a847ff888e1ffa0bdc17b02791fc60fa84548fd304442ad47ab8fd211b23c6c08111b9018e050806284bf0dbc12f472b8e561e3235dc33907690eae1d5890c8b271184115458f8b1e0dac2c9458f8b1e0dbc35d41a784d6037c0d34475842e10ec23a455190ce121a245c0910f550f6613c848a841b07d4073414587521542060c1450a5e13d410683d8806700d401980c08b83021c2e040ab9032204c05587f090cf124c08282a28a0b0ae417342a7812a023c02f425388ba121a07cc253054d009e07c802701ed01ee03d886684ab0fe42828254918f0e844864865849223fa0adc3ff02b62192455c095035921f613d81150a15209e49881530a7e203c455478984e61f5410e42378792231a049c1f7046e024c10d4773822a209239ec27701ed02f623880bd0962155a1f8c3cf05ca0fc239dc27302b20aaa39cc10d06b91bce0cd877486d30da437983750dd106ce0d9873d0e7206c439d476b88f211f415046f386d21bca3b4c265054516862d088270b2d156e24f82710ab51cae17a82ff0e55059613981fd011e0592397c44912591c96203841a87c310041f042f984d60be2193c87d018d0be6489854a85e310040ae8832854b09c415241b383661dcc0da876a836706dc0d98768835b07e44a741a3847e0a7a09cc1cf034500e61788038809b04e40d64001809a0c9c00042f585ea1c9417c878885eb0bc417a872e86e70dcc35fc6bf12e30ddc1b8859692df0ffc0f381f289cb221c27283bf07d925064a0861692db15ec2d280870be1135e247895a896f12dc26b409d805a0272091c123076d1b4e1ca86d2884b10141968424923322e448c496b8336076425a47b98f361ee434b484d887610fc1f84831833612d2294c43b109908261378528801f003c00682088f9f056447f42698b760e4c33e420f8baa206a102c67b071e16ea071c26901c6069410240e38022038c41841f384e605640e1408583e60214107442f88a21f3c440420d885e08324b4c0df10f5259e09583b6868f0ab41a3800292cb0e542c8405780ae0c32478c3a70e61142e228850a87770ed408283ba8c7b23c437f45e58c7a168404385e492c70b8c1ad48b5824e22d2368c6d10dfd25860f8819b04b11fae1e284070fd521be0cc886e92bf09e412a4807852e101440341bb828a06ea4aec40107b90d361a6801092b7117c1d78486884b0ff421249598322064c02182509227042c48942ab846a0aaa25ac69704f612d24abc4930516121a4aac43106ad12ee25d841e899b133406a495384e203e24a8c1f504ad0a9e09881b1054d13be007800d04121442216c04b039606c4277442b815a001402242b7856e0bb2214c035006e089a1c4c47d08510e161cf8384818b0314158c07701590a0e132838905620a0c41841bb885a10ac0dd442d885a11b215ac2490569253e133821c929b08d40fb894b88ca05e4115494982c20f2410b847d07b9251e1e782e507e50ad61fe816102a61e9c1ee821b056a00b40468010928b10f441583889287110421d835e928315ec1ba860e926723cc30b4519847209bc15044e9878213a428c893307b124fe1d48526897b00cc25e4481887610e406f854b04d612020b7c16f07d524f606f825d84d6097249dc1f104ad24e62808254926f093406744bb897611b249ac1f10865088e0fa827b044524ce299813f0332070a370c4930dc123fe13a88fe8a8f09b42a348cd84ea233229cc49f0a7105562008154921f099c48749278922249a3e6c2730f99238e24883b689fb238c27e493187b6054c407492f880a106a496c27308fd24ae01682d09253040c398450b8a1611b2493c39f07711b8613286e0924b1b141b88702924706b40e340f5805600b407a49218f0e1cca1a6c7070699247e052822e923b0f8c1ee83cb05a1246e21f843704591f6e08783b681f71f6c07d491982fa064a467c68911112306460866082ab0f340aa83dc813700b404d4467879a24520b4c467119d055e0b481568edb0dd4367439d873a027a39fc76d0e7e06d43ba468984d61eb233bc1b1052d19d633a8689071a19da33ac38b072219d248bc47b01f924561fe83dc9227044412e491187221a6240fc349103d243e0fc8218920f241c33e41a387ea068a460c65706e2192a0abc27502ad))) (q (ReplayFast.packedGroup 6 0x12bc066862d112e158409f83f1080a23823fac49908ba18f44a9813f0ac311443fa862c8933124424c42bb8576158443c407b8b420b8c23183d100f50aee15d88790bdb099c2e6c4490b93100c26043af8146255422a425b8492096a147c6ef01461672129c28f1226094a15dc3af11e2117415d435186a21a72099c4510aba1ee413d822302660a5a2d3c39f1252249a15dc95110e221cc228846d0a9e15542a68501095e13ec2d384050836232419682bb11e615742fa45a78fce15d62e682dd10fa08121d7c3e504d3243c45085bf04d211441bc827b03ea11b4285854f0a9a140427d86970e520ebc111413d8022239409e455d8c1a1ca413d848d01d2169c3f88574886705740f2819680ff110c03c807e834b05dc0d2442385c6118c1e885d0878f13ec0518455044e04bc0e8817309ba128c1e38343086501ee46d82430f5e15740af807a81b303642114551917e1c0a09ec177035204f222fc45f0aa116f60b085270492086c10b808d1261149e21f81fb03fa203c46841c3848609b4224815903ca149c3e6804d038516de170830c8b5716dc2f685ab0b921e442de47eb825a232c0868936834b069409e4553893e154a0b1c163046d1f2e47b86f08e731174471472b8cae0dd42c046cd8b9a0e541c786cc874f0e9c3f540d1825a034235ec3a710c509be13781e50e55033e11483a30e7101de0688077019d13360d286bc875f1cb411280e900ea133426e431192b21a540e1415b84ee014c0ad430f861e0c4417082d283271f2c0c9435f88be04341d7835e92c30eac44c495b8cfe222e32c870b0c221e443514665889a1992413c827001a222a462c8c50c6523b647686568fa721340af81510fa5255e08f889889170924245495384ea236c10e809500f701ec1ad48db88820d6a426c2750a46087c04a87d487e309d41f8884d11ba08723e9c27511ba1f5410c47b1893a1f4c448425b83f2099c26288db03f2099c26287b104b5254632883950b6524e628882d28ff309cc1ff896f02b2079c34a81c903260644124801e8ccb113c22886648f8b014c48e471b873e1c6a237c7c508de02042a780f70a0224e238dc1090e611ade0b088648d231fe42f1466784861fa230ec8890e361adc333861d0c1a1a424a7c36b0f071e0c2eb490f8cae0e4c2d948db82121eca416c36b0dd518360cd87b88a7311240ac8539049225bc026821680bf092422481f9098a243c0a8815f011a017c2e8422d812e01dc1164383887a0e7c1c14609871a1832101c7c701f9033646d8608814b02941018183019908b6148822c8c370f2441682af0c3520ae415893e906f124441b402f83d600ba4a3c8f90e0a0dc4363493981a62582498c47d104d24be0b082aa8f5b09d43d6488b81ba22623b2c67906ce19f238fc71f0e9a02e43b247b78f6e01e241bc46105220e9c24346b38d661baa3ddc88b0bb91526376836f0b35071619987bb038a1522369c6d30bbd14de29b8836925b00b4169411f823e09c406c8027804e01644a943ab86920eaa491c11f054523be47786fe915f01e410e402f805e22ba48fc57f06de18ba1a6c1e7069915de4b28576920b0434067485190a2165a481c70507221b5a29bc537105d23a60bc88e9032923e61d187ea8ed30a043b443a187420eda359c36f0b31171e2e3838f0d65080e101891e8243048424883a7076d23c62488122851b0a3441b48e989da05e423280410e0e08aa049c15f0125174603d85d091cf0a940e984ba8e570934401452783f2090c3e6435d8f7a18e204fc09f0692149c083872b06b90a9624f812b0549174e12185d29007127c40148c781fa1f1c068413383b204ca3f4c7e90651095613d825482470e9c091438187020fea443c24d041120ee20b848481c312440704829822a210a409c32d125d1f660cd83fa8f9f124419c83b88f7f0e9c20b84888d8b042447843d984e20f62361c27b02321efc3f846bd82ee20a235dc1950a0b0094022400f87e6186c00785048d73047c1524601874e0ca218cc31911d21ae41c686010d7919be41d81fe8c03123c07045cb8b960e5435c453983f209243e6443587461aea211c39f08460e1218cc4570631108e47c8386863323a433788e70d721f3c21186b90f9e1b2434986c5115a0e7c21a8319102620ec361864b0c0207d413d8887033624e42a74423915a09c41cf8539086a1304211828b0fb1204e23082910e6110d621a88c6897f04fc264425583360952259c3390a750f662308812853310141ec40d583ea1ca413d84b3053201d407480d5097e0e5a474c8e7115a0e7c35dc4910d75218e22e89568e5f123c39748138512204a0b3c26d02cd21862488863080a218429d48e78d720e3435e48e3873e1faa3f3c39f0fcd14d61cf88e2869f14d42a581a5069d237604a89028fdf0f143f740bd86de02f2465c24504da127c09682a285ab127416a4087810e1f02442c0d30e51219e20388c8906f09ac41b467784f619dc34b484786de045405e47ab889a101c3d5484583f223a2397c3ff0e5d208e1968724904306644b74619805a232a2a8c28b0aa1180e30c836b0c0501fe03f88b0865f1024197841a8637101c18d841a89af0a4426b480b91ce183a255c11110450d361ff84aa82d305a41a645a186d216821a8c3410d3d0d3e1a8834e8e7b04a439e434f869e) (q (ReplayFast.packedGroup 6 0x10ec026803f11b621b4025837306be08a201fc469007d00d600b82f104e60564027873b035e00d421a809e80971e2c3b787790f260074098814b09a2138c26d81390e5a1e5c1f78770806b0b3c234831905ea1e2c3b78035043a0ac43b0847110d6153416284fb0d321b2c33880650b2100d600e8449041607f40268213015a1de43aa8761009604c403780350296134425082c310d5019640c8650809f0ffc0f38193003e072200bc04f02c2005c35b883308f2048c43c401788ba013c0b0883308fa0f244688469002e252410f81fb03fa00b4293809712560abc4a9803f85ea1dfa00bc45d009e05841e488d1089201e400b81f9035a1444495401780f211740278161106611f4497847911720f2446883d5041611a40d480cf0c3606140c482f50f6a1de43b7877d0e6602b40258131039606c403280170ec2052c08d84d5099e134c23884f3097215540f1803f095e0cbc26140cf813e0e8c2ec87ce813f027c44c407988ba013c0b083c911a211240b182cb019e07e40d68423088601e404b885306a5033e027845d07922344165816302c220cc23e84490a4e22bc09e4063858a19c2027c4fd009d017e3b382950f01013e02f8063082a013c348405f80c6017c06781339196044420e40cf809e240a02fc063009e017c47880cf0f3a060202fc063009e126402f818107ee118c245894680c7253403140cf91120fda031c063009e033c0de844902661f2c0c041bd8f960fdc44481818d52197c38986150c1a1a0a099c2670b91033e0678319009e0604099804f089611ac2ac850f0a9e0ec42e6850104ce09d439085ab03ba08141c7839501aa1aa20c0c0cf0632013c4b883f70c3a027c453413386ee167a067c04f05c604cc0c080cf03b6148c1fb4181837a0b8c22e844902be060c3fe88db127104ce0de82e308ba0f44027818103b604cc13a87210447126445041db85c6117446d4133889208740ed84990265076e1e7834a837b0b8c22e83f3087a0d6a099c8dd07ed0476136824910f2024445240e9897e2192027c45d009e07dc0bc82350455013e031804e80f7057c016821e80c7124c130404f80f606f402785ed04b62224031844f08a20474331406380c6222418c846b0aaa12bc2df80e907260cc43cc85a481d311ac2ac850f1112165c30788290bb5018e2348364809f06f422e807b0632018c027813301d219740ed839f0fce169c3988405065a042420d83870a820c4c28084e10eae256a0edc1db03bb19541c785b281d311442358555095e03a43f388130b4d03a624883b1015e03a40edc275012204a436280f681d31144235854f0a02256c10281f501d21a9c235854f07820d4407340e983ea114423585590a1e153427d8555095e153c28087b9091a09ec39480cd0852088c025829701d216a40e681dd065e0152099c49106320dac329845106da1e14066846c809f018c0de807b009d04761c985b4809f0c6408e83e504d209d40488865027e23d4027411d8c9e19341b58371092e180c4b5868680c706f422e807b0632018c2c788e3023a191424886530b02076c2f9411d88ba12441f28355023a04cc35341db819a1e7a08ec45108d6153c270854d023a171c1e087a1041e14c416381db071e170c2dc83410419076e22886ad0cda162c2b481f5041a0d141e3413388a211ac2ac850f0a9a13ec2a78501026603342fd411d88a211ac2a684fb0a9e14042ae80cd0b460e3c2fc40cd8ab2143c2aa84af03b2201c464406386320f944b880630cba114423585550a9a12bc27d80cd06621a9c3cc8674819b1a3c2cb4063819a0de413480e500c6195c1988645109607642f9406388a211ac2a785550a9a14bc27084af09f60cbc08e853107821e8440d8815058e0b0c1d9867507f614cc0a083150816147428f84df099605cc198841f0f32076c34e86690b0e159c03181f5044d0476351861108a211ac2aa84af0c1a1e64198868c819b158445180cd08a211ac2a785590a021384287811d0c5a09643348585116619f208ec6a30f7204720dec2bb0492017c0de826d08bd06f622e88f900f60aec124831907ca0b7413482750122219409f87d305ca1f44027c5611202228c066804f08a206f434d846a85bb11a442f88c1124a0dc4483827b08a2183c37f87f305fa143215dc07b057617b4444809f11410aee03d82bb09220e8c11485d902120e742598231080a0e8c248831905ba0ee4238832d10810b761bb82dc857711a41b981a90ef2158404fc3a9013d0476346838b0d1501ee4a6807a802b1d8c3aa8767002a1cca03dc2bb023a199c03d8043064f024445a407b848611a403d877e823b0aec13a83f10702010c0488249023a0c9a245c7dd0882122c082888c87e309d422485c911110e0615d827508920fc42e486b486ab1144235854d0a4a13ec2aa84af0a9e1384280867506aa222c12c86a70b3a2064377425983ea1e440cd825907021a7a1aac6790cf616141a080a306aa218235ac4690b421ad423885590a1e195c2c08645116617ca35ac4690b4206a41d987788d1f1ad438b88190d1d0ece23485a108a211ac2ac850f0a9a13ec2aa84af0cea0ecc38186a70b3a1bbc36186808ceb17f42fa860b103215ea1d9c19b0cd20ecc33e4561819a18b40cd867487e30b8c42c8499114611741e884510fea11ac2a7855509c2) (ReplayFast.packedGroup 6 0x24ac05c80250eaa02c439940338016046c04f8067000200543cd854d09f6153c280855d0ab2143c2ab84b10a4a138429784510f7615dc36985cb10f21b343d0888f0112048c1bc8032813f019c13a86df0236019c000800b0f36153429284fb0a9e140422880150632027c2cc86eb0e12222c33f86f705b2046413c83ae813f114404f820e82371cbc033409f8f36153427d854f0a0207fc18c86750f22018a034c09f0c5100560058067000200544a8865b078a19942358555095e153c27080690cbe219c2f981650cb2194418d820e80d3199413a846b0a9e138432880690be623b424d87ff0cb2083c0ff831f0fb21902034c34d0722195a00ac01500161e6c2aa84af0a9e13842978067000201a403640c58296134c28b406d8de21bb41e288670bd21eac305819903a607cc36584010636206c375406980ce002c00a8783018a19e40fc806900da1baa034c0c50cf201a436540c58c1a1ee4410860a80d31124337805f87221ba201bc62f0c161fec3c881bb0bae19e437583fd0d110056005879b0aaa12bc2a784e10a5e019c0008015006e01762cd859f078a219c2f487ab0af606640e981f30b22100418d881b0b3100de2cd857700ba0ff40b08527006d0176228879b0aaa145408d805d078a153c2cc805f106a08340f688550b09017e228820f0f4200743cd85590a1e153427d854f0a020cfc21883430682165402f858504f61ca424687b9033e0a5c112806905ed017e0fc82f8802b028c033820b00160bbc3bf8761020e0434062810100be00540c7877c80af0ff43d3400b88d2002c09780570c86191c372846b0aaa145432483c505b2224c1f6840502d60bac1f340578002015a097c69d0b0e002c08bc0a3017201e2087c6a50d52036434940b98ec2031421581010eaa1ccc05c876680f3043c215825e8017002c322406d82c20ff401bc8cd0605002e03c869d00ce002c37280370d4a05841ea820b0dca11ac2aa84af0a2a1aa408b876e806f1a9435486a308d6155428a83c5080e0fac01b84af0e4a1eac03685e9023610b43d04117878a01742f484070f561c9409883f900da077c278814c821f097c15881010e3d002e08b834d0666002c0b183fd10e601f622487ac8017126c372846b0a9e13d423482510e3a01f41fe8153025e002c2c3407d88d2094403e800b0bfe1ac40dd862680fb15f42c681bb0af1002e0518759015a041c086810f056201f400582630e9e14ec2e08138822f11a43bf825102c605841fe87a7059a05b43b0816f0606045a0b6c161122a10fc1fe87a704160bbc08380c50202005410e830b031e0e220b2c16502a9058e372846b0a9e14bc35281630582206c35141638d3a11a43bf82510f161b9423585550a2a01740b183c502da0b5c15b83e90f260fd43bc800b0ec205be051858682db0c340c7818d0f8e1df43b78743036e17f20b1c20b083206bc0ac81e712de1dbc3be8695003a07843b884f302da21fa0abc2d9060a10941f4412f8bfe04bc344866b03561bca09ec40710220c7420d41398c7215f42f786210146066c3ac800b0ee9045e08b85c2825f162431387fb0b85045e1c986ae817f028c05e80bf022e12f208dc3c508220b6c1f4405d878a104c0b7400b801602b2019c13f0a620f1408a8773053600cc13f805d04f2126c08d85f70bf20bec1cf8800823706b408d860682470f141d885cf05b2028c17d835906ae10441bd839b0a560e5a02ec1d703620fec299832b00b9046e04080bc823309ac42240dd801a0372084c5490e21036622987ee819f055c426409f911e18aa044c2c307860f5a03cc00100cf11a402bc2510efd013e24d853c809b07bc3e1404b8bb60d9c2eb403f8e0619742ce81190179005e2c2836f0cf1000600b800104921f34207843b10f201e4366403584e614e2000c01702b200040d684c503f200fc1538035034a237417082a703f2112422e83f30a22019a01ac0170e76056400081ad089207e401f88ab011e0a9c02582b105e211a417a8761059e11a417a878b063221ac16280350ca1012e2e884cd11d500fe00b8273000207e443c849104a500d62c880a30d95000600b815904e6112400081c30486174c3d781e508f201340e080890551000601a801700021f34220843b12c6005c00087cd087611a41d380318b421dfa000c035002e0564000846305c60f441ad843d07e61f240c281890382254c02b4001802e000401a873b02b209cc0d783e500620874025803f04d2005c39d8739009d00fe22e820b07ca11a415380cf07e61684436803f11320444084838680971f2406c4031802e13f422e8001006a1cec0ac81af0892082c1f28469009a084c06c852905c221b43c4804b008200c4029809f0b41036627e845d030a06240f9830d08f20fbc2558484819f1174224808f054e036422183f305c20d4a04fc04f00f31104037c71b0709019e0bb81890b6e2372000c035002e056413982f1089211a422e8001043a0196288892c80030bbc0ac827305e211241f2804d00ca14a41708309060e21b4169802b038e11e41dd85a10ee21de43c987330f2a0734033800080cb13f422e82f1030a06240e0802b061e0e9c19d404f913e15d44a8403f8ee21e043b7878b025e074400e814b109205ca01ac01704e6056402782f108d206bc224820b07ca0b3c01a87cd0882)))) (q (q (ReplayFast.packedGroup 6 0x18342f840b791f611442368555095e153c31d862b0dc60e3431b808f0c6101a6228846d0a9e14bc03440b3801600cc228803908da153c27a87bd010202bc072801d001604a4228803908da153c28086f7016620bc39e88850cfd02ce228846d0a9e140437b882f12b500ce01985ad006600e400580af0b6221dc00e40338da2039401c800b015e231400ec4510f42083c00e846d0a9e138429883c10a9a13ec28084f503de1ef40a18545085200cc1a183450a4101b633f860d0c2100e601c887280af13f40e2404d856a058421f8914807300dc00580570d6e1a74094845100721894026806d06da028423585fd0aaa142428a813f021e20cc23e846f113e20bc33440a1888e02f2036c44707fa126c27e869d0c4a0db434986890d4a11ac33483c50aaa1f8c2838515027e055c16088b6809b1144040862506da013201cc451010e00e43124057801600dc228806d010e0db42ea80570d45021e094883d020e03dc23d87da80db1144040809110721892027c6b7001500de48886a080371144235854f0a5e03a2005c01b0cba006c2ce801b00160dd401b804f0d4e178438181150a1609e4114404f806e002c1ba801b0d4e1c0c05b8681088a1fb201cc081107100de005836f0dde006e00d800b08d2198424c872a803700dc2bb800b003600dc01c806d0932013a036c45108da153c2808469128222243c88584809f002c01c845108da153c280801b08d224cc3c880170b4200dc2c8838d0b2a120447140398b0e00de00580370072017405b837506de1ba42eb838f017100e643980378142002c00d8375016e01b424c804f088e006c0058375014202dc036845108da1564287836f002e00dc0fc88cd04d6182c365838d0dce037408c80df0a7e09e43d98915052e07643e5403786de182c228846d0ab2143c2a7850109ea247c01b87bd00721f2a027c00b08a2006c1b78375014202dc027849900db222433e404f88da1554257854f09c214bc23482f50c161ba4359801703761fcc264826b0c5e04fc365800103f20874190832500da0ccc3d480f30e8100e605d88428037006c02785768037006c01c8401010e09cc22484c08073002c1bb8319001602cc05b8451010e0dbc00d804f007204542858279071e08a405cc01701c21b9a01cc46d0aaa12bc28a820b035e17741e087f30f4600041a685df0072178a059c087001611a424c86aa810f002c1ba804f0bb60e543b6401b809e021c2bb400388a211b42a784f50f7a10bc00c854d09f607bc21484e1078214c43f981430036039c0428395071e0ab42538003095a13641b582c8810f013c00580b306de1264228862f010e175a059c00b06ea013c22885db0c66021e0f78086809f09dc0598449017e02e405f804f08a202cc24c846d0aaa12bc2a784e100161acc1e087f30e5e11a400587cb0b220c6c0008108817f013c42840b184ee1b7a027c451016602c400580b7017e0dbc24c846d0aaa12bc2a784e10a5e002c2248017009e000403640bf80161afc0b2800b06ea11b42aa84af0a9e138431e83c10fe600043b6870106361cbc38240b3816615fc059845108da153c27a87bd01ca07bc440854d09f610a400d8599088e214405ec27701731004260401b803211b42a784e1078214c43f9814301ce01cc156851b003502ce0598447080209dc00580b1016e13041ba846906d219f43b6838d11521bd2059c00b016211a412880b3017102de228846d0a9a13ec0fa827b044a02dc28540b38166126448f40b388a211b42ac850f0a9a13ec2a784f503de22043de813f016602ec113829b02d6074c0c840b986ea0dbc228846d0a9e13d431e86330ae215bc1e087f30f4607bc3de801d0286039c041876d071a0d1a058c5870143002c1ba84690d561264350409f85ca0d6a047c39f10c101e63db809680cf0cc43924039803a101c2f4872507d204c406280388017002c03c806681131f44174893e80f312644b040678016017624c887880af1a4c4478698807f079c1ff848f0bd613a201ec43b11b60b7c3ea40339106005600e8531078211440f787bd0286151421482ad00e612a4253803d095a0df41bf875707f61ca40e781a080170054005865c802b002c377800b00ce0004332846b0a9a00542aa84af09f600cc0b0859d0d4e184c40c8681035a020401f80bd022604542f0808f115614fc48a87130f320cb449387ec8067019c00a816100021994005846b0a9a13ec20082730892167435386ef10321a040d68081098200fa00ac06700021994005846b0a9a13ec2a7852f002a1c2c2ce86a70dde1c3c3ef8819027e1a040ff81ad0bc202044234015801600cc2ce828f01720052019c00b00ce000435382ef0cca11ac2ab84b10a9a13ec2aa84af0a2a153c29781590e1615cc2ce86ef0e1e20641df8681035a020401f834d0e26075423987df003a02fc16d840d07d100562ce80790ddd002e00a800b00ce000402e80570066254202ec0670002002c00a80570ff20c64332846b0a9a14942aa85150a9e14bc2c085630aca194c32c865b0be61e841e0808905f60b640a3814108260fb40b884dd09460d14050835680af192c329865b057a197a019c2750dbd002e005879b0aaa12bc2a784e10a5e00540338001006601b408b805c8067019c00a809f00660ff40b08057122a1dfc1e58577123a) (q (ReplayFast.packedGroup 6 0x114010821e8097090c43c801f04da012c0938091081e080a025c7d30012011400fc16700ae090c3f480570486007c067826d003a1e94121801d00960584033404b88c6027a00fc24304da012c3d880570486007400f81270122029c063401f8486007422c8373003d012e0f4804b00ae090c469801d08b20dcc3bf404b80c6085421d805704860074136815f0276012c09381bf01f9018e0f4824300ae148c21d826d003a23fc09d804b8876110418c837306b60cf4025806280af21e402b8879093e090c1368069024a0aa2034c01d048621e4034829d093e01aa034c49f04da01a2035c339074a0ee2034c1250545019e402819503f605f2025c07b1211011e01a8920803f0cd41678063063100760258243008e0074136821f0316019c154829f122e0434065801e80cf049c011404b808e007404880950089011e023801d064e012a031c78b0f2a0bfc3994057824a151a02ac49f09f1013e3af875b06461cda026c7670e6602d43b0401d803a11a4026804b85ea012a006c00d0012025a026c01d048a11a43bf813306c900d63c38726803b007401a804b05ea091c23b404b84861dfa023c247098d00d612184c70b89007600e803510e900e60cd8616806b09b41228803093e11d40c587ea803b171412284c6802b019c06c86da8017067413e4003802a000c0058951025219441c685350ca900564768003802a00d4001845100161a9c236854f0a0221c4094809104ea00e444280f6802b000c31c81ef08a21f040408035002a0f5400586a7003a21c401cc1290fda20bc340401d88a211b42a784f51102156428785010cee00e200ac00310e2011c0058035003a0052023c01d000618e438581bb0c2500e6228846d0ab2143c2a78501085e07bc3e0801904f61a5c3918296803b00740018870803b000c36a801d08a211b42a7800b006a000c27a80390e7a1144236854f0a02034c3948003071a1a0406f86f880730204048835c806b000c2a8401d8d4e000e00e84990005006e00d8898803b21e44b08002803703740aa400f927e21b43e84003801e002c001801b002a0074026804a8037003c00d8451007211b42a7850110161e4443c88890ec90076007801b000600e4005801d002a0924228846d0a9e14043dd83c10f4604fc2628035072a18143c88670806b16943c885ba802b04a4048827501fa005407b401d88a223bc1e087a3027e219443c400f806a0074007804a806b000c01a800a8037015400d80690005006e023804f008e006c1d8800308a200e423685590a1e153c280852f00161eec366820f0f420de409f8249098a015c18c888f01aa018a034c04d00150156023804f8096006a023c00304ea006c0058129012203dc08380fd001e1f1c12480c6803721e400d804f0005006e00180390016007443c8889003601b200ec00f10f100563e380c8801f002c20780038006003c00e800a8007005400780470006012e228846d0aaa12bc03440038016000c0078015008e012c4a785ca809710bc09f88b90389011e025839500771b3c1b386ca802b00ec0728451007211b42a784f50f7a0204217813f001e000c00580af002a0ec4043805500d6011c44e406b8de20dac3634055810e04a420082770f8a03f200ac45108da153c28080551112005202ac4690802209c1b2403b88a200e4236854f09ea1ef4040842f027e003c001800b016201540948087007501561fe8447119e1144236854f0a02005640587910ec9003e00a85af002a003c228846d0aaa12bc02a80698d221b341cf84910e720ed441186d280ab10bc09f8015001e000c48a83830d99005600780030072002c00a805500d218ec094845108da155425785f10f3212444274069800602840074055888e0ff436f868904ee02e200ac00f001604a407283b100060f54228803908da153c27a80af0f7a020404380690142021400a804788a211b42a684fb03de10a42ac850f0aaa12bc2a784eb008e210c464879900d6102c2048054802b1144236854f09ea1ef404080e5002a18144178608810b1b5c0c0838d105e1bea034c42f027e002c094803b87fa245445b891d086e1b1407a400f90f201a400183d50072002c05780e501160cd40428889115a2314481842f016604fc44d845d0792111c45d84ef0efe003c173818900750216462827700061004034842f027e0bc4481889b010a21bc296408b81ca01a400183d508a200e4236800b015e022c44488c5120610bc09f80b3113620cc22e8479019a0052059c45108da155425788670029022e13b8003080201a423482f102ba0c440e9808591361eac481406980d221e200ac0150be901a603488c480eb0ff40ad891c80d3000c01c80e507aa002c05786df04d60054019c67d072219c200ac42f08a211b42a784f50f7a00640f7854d09f61404306827b0e521ee411280750262053c25b808a8007002c00a8003003b16bc00e812909220edc1cf8894803b18bc1b3863280071144236854f09ea02bc00187bd11de020400e80870f75007641686c0802b00e4005803300d216bc05783b10f761144236854f09ea1ef421780190a9a13ec0f784290ab2143c27085010782083c298801d11b2050c2a28395010a0e3c07580150686035441284a504fe139c28e81a10a66237c1fd4069816618d40598033001602dc03440b98c46) (ReplayFast.packedGroup 6 0x17c431d861f005e188c11986e10a86074c126862f1096009c011857f01460cb406d810701e2026c027402f88a21554257854f0a0214bc0fa8857073e249c047832d0c6e106c25d87df080a06c44af8488805b09c449e802f088204142a5402b805a00aa017c0df04ba081c1cc402d805a006c0f282a502220ca400d402d8036009c0858328804b006c1458024805723140dd80138026183a012c1e9093a1ae200dc879106e006a010c23f11d1006e001801b10f1007647986b30376247a00dc6cd093e04941d04017858a0c62008c27911cd002600682f1000f001c006846511720f240048011117605e41f9830911ad0046003800d08ca22e400481791176186c1b0802f05a1003600e802d001a006c0084015801e2262008c01d001a0054016889901ba0f7c1e683cb10560044020881c802b007444c8007005a00740068889059a0b2c06e8707101e06a4012400d803a00342348007002e11c444c8555095e14542a784e10029005e1b28373028a226200ac089002900360168075003a226445b802d08d2007400b844707fa123c23f8373111206a4072891d122a1414015876f0ef225143a1810701de06d4026800c802f005c00e8898802f001c00e84690dba24fc1b2823f0efd00260038021001209c400b83c9117608dc232895d0d7a22240d480350596111c383807f101d00e609382a8802f001c1438007047200241388891092600e2004c879000e0a1c00b81e50002001c010800900b6010c0d4823901321cfc0234017800e127c28c8001000e005c04c8021052608e40cb805b03221dac02883dd07c606cc48d830b12da041c39a874b0e921d4c3a287470ea2018407c4043893e1f84028823910d204043b44009893e08ec096855300860c2c00480d0808f25b43a74021800e0084144881703d2011c20b4027825609c4013404788ca05e411c88bb0d7602a430d4043854611f41f1403988c220ea01ac20102f500960ba8718802b240c2a888ad113604f400a4021800e00d40108025006b08e4003402d803a21e2012c197123a00941f1402185121daa00ec837000d005e09681a2800f00b444c8021000e03740018017003a257200bc27701be005c4a283e10c320b4415982828043008444c802d800e18040014023825609c406b80f68043001c08f8002803b10041e6853f00a60c0200bc0df128a0f8416682cb069e0444071400980ee0272003c003000e22dc48a846703d20b541e58919004a0c2c168400790f2000c3668009000d004e1c88604801b1ccc009874280130e7c431400789260a2c3df400191aa0004004800d03f21f34262815100aa001a006c8d5001200343e680010046230a006c8d5005a11240038275098212440048001009600740b0815f0806008400682310746108429d400d826a003419986fd002e249a006c2cf05ea003401c8776804309d410c88b108761b1200ec0010012001c13a8023042d003602186c8800f00241b180068013092c00088c3001200840068535002f0e7c24880ed003a005a010c0010496230c00482750042056410e824b0002008e01186fc80430084125802d8002230a011c441087601ba010c00904ea00840af80228043002413a8491043a10ec36280f7020a005a00fc8e300c614d200ec4390709005e0818486801b092c00086fc8013092c003c00110e900161d6890c8003000400e873b00050006000801f000a24bc23e87a6800b007c230800102c208d42af81f7089200b428880050b7a0b42002c01f03ee00042308161046a157c016852304590006000800702a2007c0fb800508921184004800d00d2226403e83a30905003602e8009803e118400381f700b2112400683db0b26019442d818300110036033801e800f007c00284d70892007c0fb80590abe11840328523000e01e4006802105da002618680470631001e02c801f03ee157c2308007045e030c0ca4007803e01642af81f708920014155847b08fa1184032885b00120c6441b890b030e001a004c1f70a46071443c4007866e0bca002c01f03ee01644a5801f00b2001413385e6800b00d400f846100d607dc02c84690892005c003800500121f4c1e987e5088601c41118352802f00d4035801f03ee016400e806d0a4604fc00b8469003e01ac0fb80590a46054403d846108921f4c0b482b910ba0e8c44c406d806a007c230806b03ee0164234801d0892021403c821b027e228424c801788d2005c45e86b30d5624cc03687ca810b01ec0388151055500d600f805903ee1184042801f00b201ac2308087012607dc22480110a220ae404580350455022e00f8461055611ec148883a810f07dc04680a5043502160ba822a80f7118447185a106e60ea41a480aa80e3118447187210b4100d60c18035061a0c62036c19b037101ae02c877e80d3207c15f893e80cf20dc43c404b84ea012a031c43901fe0e1202cc235003d015e1c8867c80ab069c37e404b812204a446340398e2a00e434240458006230a021c70d058a1b6200fc003003b007c121804511960074021812d1209011608e801e807b0a840bf8070803f007c1368243024a0152011c05901f5007e00f815912ae21e200fc243100a10ec09d8031048609b400e821f100a21e404a803c803b012c00f801d04da090c011880303161fa410f8805026e0e944a140238046))) (q (q (ReplayFast.packedGroup 5 0x2644c8879000a06bc08f4005800a004c12780011186002c011854f09ea002401988c509fe020444c887907560054006400b8022006a004c89910f225a400888ed0da20024000813f085e2312002c87911320074146803308ae0074011854f0aa2138428084f51132230c0008461118a1f5c09f80090da200143c7893f0752034c189893b05321d5a002c45700260074011854f09ea000446287d7027e13fc007852f0aa2230c00486d11036050c01b850103e2002c02485550442006444d8005002e0c7c27683170f25001600e845711860004011854f09ea23143eb813f00121544368887911320f042a686cb089e001449a40198a5e04fc00486d11036006441a8073055a00842b586cb0a26128c16c84dd107e1392010c87904ee1b8c01f8902801f008c2a7852f0aa2230c00486d1103613842aa889910f209dc00785a100760d9418f803f00421d5c48184071135008e44c88c308da11c4226844f1136008c02f803a8047051442c8372803b115c022401b8da20574004400d8472003414488fd0fed003600e823d047205e400d8183001a008c11e88c28037006c11e823901321fa4018401b803a08f411c8433004e1d3c018849f003608e411e8031093e05e44b6800d02fe009409a80291011009e11e8239004608f411c85a10e9a0f642f2401d804e127c11c801d0036026200ec287093e08e4104802b003a1dfa015c2390ab608f42f2874e804f08e411e8030804b21ec1408265020e00f2011c7e910e9006e13882871245005613b88f480230004008802b0036124c0f280350c0211a400a85a08023006c249801103ca00d401284710a9e13d4280854d09f6008c017802700720a14016403988e2153427d854f09ea14bc00d88ed08a207bc21489030d9e15b433885910daa1f5c27f83c1103622640a181490106083406e83ab055a02b4365851301460bbc19883350eb900d6138824d0071009e0f28271025609bc152823304f2009c2c1863f03de115424c8672805f11c42a784f50a02153427d8023002200bc249801b006a0a14443802d805a226201ac4710a9e13d4280854d09f600bc00d88ed08a2015c44c83910e060f041068005867e0012017c1e5003609c4095826f054a08cc13c80270c8216140f78455093219e2013c4ff0f1a24ea008c4710a9e008c00880c10c090046012802308e2153c060801b0c2a17cc00883910c1d00460f78451018200440ff85f4802304ac28084f504e213fc040860901ee249c069832d0022095a011c4710a9a13ec00d8023118a0794095826f054a08cc13c861f0c4615fc3f884990c5d008e462862b003604ac01284710926) (ReplayFast.packedGroup 2 0xcc0cd880d0a06125425a86d109ee074c1fe8881084e04fc2028915077a0952005c009006e00140d78879111215443c88032800f001400480370002231400388c308b6240c0ec8241035e07ac3bd4007801200dc44c8005035e21e423481bb00461b442a78559000e13d4287813f04221f5c04085370065)) (q (ReplayFast.packedGroup 1 0x1b32000c005001200dc000890303b2001c47681af10f222242a888310065000600088c5001200dc00388ed03de00140d78879000622242a8800b1186) (ReplayFast.packedGroup 0 0x8121003e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14242 : (runProg 6 (evenMask 217) (s14242,get4 s14242 0) p14242).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h52 h64 h79 h84 h102 h106 h108 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s14242 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u121 Z1276 121),(R u126 Z2816 126),(R (R Z5248 u42 42) u106 106)⟩,⟨Z440,Z1580,(R u127 Z3256 127),(R (R (R Z5547 u42 42) u106 106) u117 117)⟩,⟨(R u79 (R u71 Z736 71) 79),Z1833,Z3591,(R (R Z5769 u42 42) u106 106)⟩,⟨(R u84 Z998 84),(R u46 Z2304 46),(R (R Z4803 u42 42) u106 106),(R (R (R Z7792 u52 52) u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z63 65),Z1341,Z2907,Z5327⟩,⟨Z497,Z1654,Z3317,(R (R Z5610 u42 42) u106 106)⟩,⟨(R u79 Z788 79),(R u46 Z1935 46),Z3703,Z6856⟩,⟨Z1044,(R u79 Z2431 79),(R (R Z4866 u42 42) u106 106),Z1044⟩⟩,⟨⟨(R u84 Z183 84),(R u84 Z1429 84),(R u121 Z2963 121),(R (R Z5421 u42 42) u106 106)⟩,⟨(R Z571 u28 28),Z1712,Z3384,(R (R Z5666 u42 42) u106 106)⟩,⟨Z871,(R u57 Z2095 57),Z3827,(R (R Z7029 u52 52) u116 116)⟩,⟨Z1123,(R u57 Z2512 57),(R (R Z4981 u42 42) u106 106),Z1123⟩⟩,⟨⟨(R u7 Z338 7),(R Z1498 u125 125),(R u127 (R u121 Z3057 121) 127),(R (R Z5471 u42 42) u106 106)⟩,⟨(R u79 Z641 79),Z1794,Z3505,(R (R Z5734 u102 102) u117 117)⟩,⟨(R u84 Z905 84),(R Z2239 u108 108),Z3881,(R (R (R Z7288 u52 52) u108 108) u116 116)⟩,⟨(R Z1204 u20 20),Z2611,(R (R (R Z5017 u42 42) u106 106) u117 117),(R Z1204 u20 20)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1282,Z2828,(R Z5261 u102 102)⟩,⟨Z461,(R u127 Z1586 127),(R u127 (R Z3261 u125 125) 127),Z5559⟩,⟨(R u79 (R u71 Z745 71) 79),Z1848,Z3614,(R (R Z5774 u42 42) u106 106)⟩,⟨(R u84 Z1004 84),(R (R Z2346 u110 110) u125 125),Z4829,(R Z7808 u108 108)⟩⟩,⟨⟨(R u65 Z67 65),Z1388,(R Z2930 u116 116),(R (R Z5353 u42 42) u106 106)⟩,⟨Z529,Z1658,Z3325,(R (R Z5614 u42 42) u106 106)⟩,⟨Z797,(R u7 Z1984 7),Z3746,Z6864⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),(R u127 Z2439 127),(R Z4933 u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u84 Z1434 84),(R u126 (R u121 Z2998 121) 126),Z5438⟩,⟨(R Z594 u108 108),(R Z1734 u42 42),Z3437,(R (R Z5670 u42 42) u106 106)⟩,⟨Z884,(R u121 Z2121 121),Z3835,(R (R Z7116 u52 52) u116 116)⟩,⟨Z1128,(R u121 Z2535 121),Z4988,Z1128⟩⟩,⟨⟨(R u7 Z342 7),(R u126 Z1535 126),Z3071,(R (R Z5511 u42 42) u106 106)⟩,⟨(R u46 Z656 46),(R (R Z1814 u67 67) u103 103),Z3524,(R (R Z5754 u42 42) u106 106)⟩,⟨Z910,Z2249,Z4437,(R (R Z7510 u52 52) u116 116)⟩,⟨(R u84 Z1226 84),(R Z2634 u52 52),Z5039,(R u84 Z1226 84)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R Z1314 u28 28) u30 30) u58 58),Z2837,(R (R Z5271 u42 42) u106 106)⟩,⟨Z478,(R u127 (R u79 Z1598 79) 127),(R u127 (R u126 Z3293 126) 127),Z5569⟩,⟨(R u79 (R u71 Z751 71) 79),(R (R Z1870 u108 108) u116 116),Z3620,(R (R Z5781 u42 42) u106 106)⟩,⟨(R (R u84 Z1018 84) u116 116),(R u62 (R u46 Z2362 46) 62),(R (R (R Z4849 u42 42) u102 102) u106 106),(R (R (R Z7828 u52 52) u108 108) u116 116)⟩⟩,⟨⟨Z87,Z1392,(R u57 Z2947 57),(R (R Z5374 u42 42) u106 106)⟩,⟨Z548,(R u65 Z1692 65),Z3337,Z5619⟩,⟨(R u1 Z817 1),Z2047,Z3780,(R (R Z6876 u52 52) u116 116)⟩,⟨Z1077,Z2454,Z4945,Z1077⟩⟩,⟨⟨Z268,Z1443,(R u57 Z3022 57),(R (R (R Z5454 u42 42) u102 102) u106 106)⟩,⟨(R Z598 u108 108),(R (R Z1760 u102 102) u106 106),Z3488,(R (R (R Z5711 u42 42) u102 102) u106 106)⟩,⟨(R u84 Z892 84),(R u121 Z2128 121),Z3860,(R (R Z7143 u52 52) u116 116)⟩,⟨(R u7 Z1146 7),(R u121 Z2548 121),(R Z5006 u102 102),(R u7 Z1146 7)⟩⟩,⟨⟨(R u1 Z392 1),(R u126 Z1542 126),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R Z5532 u42 42) u102 102) u106 106)⟩,⟨Z683,Z1819,Z3546,(R (R Z5758 u42 42) u106 106)⟩,⟨(R Z938 u20 20),Z2259,(R (R Z4563 u42 42) u106 106),(R (R (R Z7628 u52 52) u108 108) u116 116)⟩,⟨(R u57 Z1242 57),(R Z2660 u116 116),(R (R Z5198 u42 42) u106 106),(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1337,Z2878,Z5278⟩,⟨(R Z489 u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u126 Z3303 126),(R (R (R Z5598 u42 42) u102 102) u106 106)⟩,⟨Z777,(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),Z3656,(R Z5819 u117 117)⟩,⟨Z1023,Z2401,(R (R Z4862 u42 42) u106 106),Z1023⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u84 Z1425 84),(R u121 Z2956 121),(R (R (R Z5378 u42 42) u106 106) u117 117)⟩,⟨Z557,(R u65 Z1700 65),Z3352,(R (R (R Z5653 u42 42) u102 102) u106 106)⟩,⟨(R u65 Z854 65),(R (R (R Z2079 u72 72) u102 102) u103 103),Z3803,(R (R Z6957 u52 52) u116 116)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z2504 u110 110),Z4966,(R (R Z1098 u30 30) u54 54)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R Z1472 u30 30) u61 61),(R u121 Z3047 121),(R (R Z5467 u42 42) u106 106)⟩,⟨(R u79 Z629 79),Z1773,Z3495,(R (R (R Z5715 u42 42) u102 102) u106 106)⟩,⟨(R u84 Z901 84),Z2214,Z3864,(R (R (R Z7255 u28 28) u52 52) u116 116)⟩,⟨Z1197,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z5013 u42 42) u106 106),Z1197⟩⟩,⟨⟨(R u65 Z421 65),Z1553,(R u126 Z3201 126),(R (R Z5542 u42 42) u106 106)⟩,⟨(R Z702 u110 110),Z1825,Z3570,(R (R (R Z5764 u42 42) u106 106) u117 117)⟩,⟨(R u84 Z952 84),Z2295,Z4771,(R (R (R Z7683 u52 52) u108 108) u116 116)⟩,⟨(R u121 Z1268 121),(R (R Z2741 u54 54) u61 61),Z5227,(R u121 Z1268 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u121 Z1277 121),(R (R Z2821 u102 102) u117 117),Z5251⟩,⟨Z443,(R u79 Z1582 79),(R u127 (R Z3258 u125 125) 127),(R (R Z5548 u42 42) u106 106)⟩,⟨(R u79 (R u71 Z739 71) 79),Z1836,Z3593,(R (R (R Z5770 u42 42) u106 106) u117 117)⟩,⟨(R u84 Z999 84),(R (R Z2342 u110 110) u125 125),(R Z4815 u102 102),Z7798⟩⟩,⟨⟨(R u65 Z64 65),(R Z1363 u28 28),Z2920,(R (R Z5330 u42 42) u106 106)⟩,⟨Z503,Z1655,Z3319,(R (R Z5611 u42 42) u106 106)⟩,⟨(R u79 Z791 79),Z1937,Z3706,Z6858⟩,⟨Z1046,(R u127 Z2433 127),Z4923,Z1046⟩⟩,⟨⟨(R u84 Z187 84),(R u84 Z1431 84),(R (R u121 Z2964 121) u125 125),Z5431⟩,⟨Z574,Z1715,Z3388,(R (R Z5667 u42 42) u106 106)⟩,⟨Z873,(R u57 Z2097 57),Z3829,(R (R (R Z7032 u52 52) u108 108) u116 116)⟩,⟨Z1124,(R u57 Z2515 57),Z4982,Z1124⟩⟩,⟨⟨(R u7 Z339 7),(R Z1499 u125 125),(R u121 Z3058 121),Z5474⟩,⟨Z644,Z1799,Z3517,(R Z5735 u102 102)⟩,⟨(R u84 Z906 84),(R Z2240 u108 108),(R (R Z4329 u42 42) u106 106),(R (R (R Z7393 u52 52) u108 108) u116 116)⟩,⟨(R Z1205 u20 20),(R Z2612 u116 116),(R (R Z5018 u42 42) u106 106),(R Z1205 u20 20)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1288,Z2829,(R (R Z5268 u42 42) u106 106)⟩,⟨(R Z462 u42 42),(R u127 (R u79 Z1589 79) 127),(R u127 (R Z3263 u125 125) 127),Z5560⟩,⟨(R u79 (R u71 Z746 71) 79),Z1857,Z3616,(R (R (R Z5775 u42 42) u106 106) u117 117)⟩,⟨(R u84 Z1008 84),(R u62 (R u46 Z2351 46) 62),Z4830,(R (R (R Z7813 u52 52) u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z68 65),Z1389,(R u57 Z2939 57),(R (R (R Z5363 u42 42) u102 102) u106 106)⟩,⟨Z535,(R u1 Z1663 1),Z3326,(R (R Z5615 u42 42) u106 106)⟩,⟨Z800,(R u7 Z1993 7),Z3750,(R Z6865 u108 108)⟩,⟨(R (R Z1074 u69 69) u117 117),(R u79 Z2440 79),Z4934,(R (R Z1074 u69 69) u117 117)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u84 Z1435 84),Z3018,(R (R Z5444 u42 42) u106 106)⟩,⟨(R Z595 u108 108),Z1741,Z3441,(R (R (R Z5708 u42 42) u102 102) u106 106)⟩,⟨(R Z885 u20 20),(R u121 Z2123 121),Z3854,(R (R Z7126 u52 52) u116 116)⟩,⟨(R u7 Z1132 7),(R u121 Z2541 121),(R (R Z4992 u42 42) u106 106),(R u7 Z1132 7)⟩⟩,⟨⟨(R u7 Z343 7),(R u126 Z1536 126),(R (R (R Z3092 u52 52) u58 58) u64 64),Z5512⟩,⟨(R u46 Z665 46),(R (R Z1816 u67 67) u103 103),Z3528,(R (R Z5755 u42 42) u106 106)⟩,⟨Z917,Z2250,(R (R (R Z4513 u42 42) u102 102) u106 106),(R (R Z7520 u52 52) u116 116)⟩,⟨(R (R Z1232 u72 72) u87 87),(R Z2635 u52 52),Z5040,(R (R Z1232 u72 72) u87 87)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1317,Z2838,(R (R (R Z5273 u42 42) u106 106) u117 117)⟩,⟨Z480,Z1606,(R u127 (R u126 Z3294 126) 127),(R (R Z5588 u42 42) u106 106)⟩,⟨Z758,Z1871,Z3632,(R (R (R Z5783 u42 42) u106 106) u117 117)⟩,⟨(R (R u84 Z1019 84) u116 116),(R u62 (R u46 Z2364 46) 62),(R (R Z4859 u42 42) u106 106),(R (R (R Z7838 u52 52) u108 108) u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1421,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5375 u42 42) u106 106)⟩,⟨Z550,(R u65 Z1694 65),Z3339,Z5626⟩,⟨(R u1 Z823 1),Z2073,Z3783,(R (R (R Z6879 u52 52) u108 108) u116 116)⟩,⟨Z1079,(R u46 Z2469 46),(R (R Z4956 u42 42) u106 106),Z1079⟩⟩,⟨⟨Z290,Z1461,(R u57 Z3032 57),(R (R Z5464 u42 42) u106 106)⟩,⟨Z599,(R (R Z1763 u102 102) u106 106),Z3489,(R (R (R Z5712 u42 42) u102 102) u106 106)⟩,⟨(R u84 Z894 84),(R Z2131 u106 106),Z3861,(R (R Z7165 u52 52) u116 116)⟩,⟨Z1182,(R Z2556 u117 117),(R Z5009 u102 102),Z1182⟩⟩,⟨⟨(R u1 Z396 1),(R u126 Z1544 126),(R (R Z3118 u108 108) u116 116),(R Z5533 u102 102)⟩,⟨Z689,Z1820,Z3547,(R (R Z5759 u42 42) u106 106)⟩,⟨(R Z940 u20 20),Z2260,(R (R (R Z4575 u42 42) u106 106) u117 117),(R (R Z7641 u52 52) u116 116)⟩,⟨(R u57 Z1245 57),(R Z2663 u116 116),(R (R Z5212 u42 42) u106 106),(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1338,(R (R (R Z2899 u52 52) u54 54) u64 64),Z5285⟩,⟨(R Z490 u106 106),(R (R (R Z1632 u28 28) u30 30) u64 64),(R u126 Z3304 126),(R Z5601 u102 102)⟩,⟨(R Z780 u15 15),Z1925,Z3663,(R Z5847 u117 117)⟩,⟨Z1032,(R (R Z2425 u15 15) u63 63),(R (R Z4863 u42 42) u106 106),Z1032⟩⟩,⟨⟨(R Z162 u20 20),Z1426,(R u121 Z2957 121),(R (R Z5379 u42 42) u106 106)⟩,⟨Z559,(R u65 Z1701 65),Z3353,(R (R Z5663 u42 42) u106 106)⟩,⟨(R u65 Z856 65),(R (R (R Z2080 u72 72) u102 102) u103 103),Z3805,(R (R Z6980 u52 52) u116 116)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z2506 u108 108) u110 110),(R (R Z4969 u42 42) u106 106),(R (R Z1100 u30 30) u54 54)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R Z1495 u125 125),(R u121 Z3048 121),(R (R Z5468 u42 42) u106 106)⟩,⟨Z631,Z1782,Z3498,(R Z5718 u102 102)⟩,⟨(R u84 Z902 84),(R Z2236 u108 108),Z3866,(R (R Z7270 u52 52) u116 116)⟩,⟨Z1198,(R Z2607 u116 116),(R (R Z5014 u42 42) u106 106),Z1198⟩⟩,⟨⟨(R u65 Z422 65),Z1554,(R u126 Z3203 126),(R (R Z5543 u42 42) u106 106)⟩,⟨(R Z703 u110 110),Z1827,Z3572,(R (R Z5765 u42 42) u106 106)⟩,⟨Z958,(R u46 Z2296 46),(R (R Z4774 u42 42) u106 106),(R (R (R Z7695 u28 28) u52 52) u116 116)⟩,⟨(R u121 Z1270 121),(R (R Z2744 u54 54) u61 61),(R Z5231 u117 117),(R u121 Z1270 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z1279 121),Z2825,(R (R (R Z5258 u42 42) u102 102) u106 106)⟩,⟨Z446,(R u127 Z1583 127),(R u127 (R Z3259 u125 125) 127),(R (R Z5549 u42 42) u106 106)⟩,⟨(R u79 (R u71 Z740 71) 79),(R Z1839 u52 52),Z3594,(R (R Z5771 u42 42) u106 106)⟩,⟨(R u84 Z1001 84),(R (R Z2344 u110 110) u125 125),(R (R Z4816 u42 42) u106 106),(R Z7799 u108 108)⟩⟩,⟨⟨(R u65 Z65 65),(R Z1364 u28 28),(R Z2925 u116 116),(R (R Z5342 u42 42) u106 106)⟩,⟨Z522,Z1656,Z3321,(R (R Z5612 u42 42) u106 106)⟩,⟨(R u79 Z794 79),(R u46 Z1942 46),Z3716,(R Z6859 u108 108)⟩,⟨Z1054,(R u79 Z2434 79),(R (R Z4927 u42 42) u106 106),Z1054⟩⟩,⟨⟨(R (R Z189 u67 67) u72 72),Z1432,(R u126 (R u121 Z2992 121) 126),(R (R Z5433 u42 42) u106 106)⟩,⟨Z575,Z1724,Z3413,(R (R (R Z5668 u42 42) u106 106) u117 117)⟩,⟨Z882,(R u57 Z2099 57),Z3830,(R (R Z7066 u52 52) u116 116)⟩,⟨Z1125,(R u57 Z2518 57),Z4984,Z1125⟩⟩,⟨⟨(R u7 Z340 7),(R u126 Z1530 126),(R u121 Z3059 121),Z5476⟩,⟨Z652,Z1805,Z3519,(R Z5736 u102 102)⟩,⟨Z908,Z2247,(R (R Z4331 u42 42) u106 106),(R (R Z7449 u28 28) u108 108)⟩,⟨(R u84 Z1219 84),Z2613,(R (R Z5019 u42 42) u106 106),(R u84 Z1219 84)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z1310 u28 28) u30 30) u58 58),Z2831,(R (R Z5269 u42 42) u106 106)⟩,⟨Z469,(R u127 Z1592 127),(R u127 (R u126 Z3291 126) 127),Z5566⟩,⟨(R u79 (R u71 Z748 71) 79),(R (R Z1868 u108 108) u116 116),Z3617,(R (R Z5777 u42 42) u106 106)⟩,⟨(R u84 Z1010 84),(R u62 (R u46 Z2356 46) 62),Z4832,(R Z7823 u108 108)⟩⟩,⟨⟨(R u65 Z70 65),Z1390,(R u57 Z2941 57),(R Z5366 u102 102)⟩,⟨(R Z543 u67 67),(R u1 Z1668 1),Z3327,Z5617⟩,⟨Z803,Z2030,Z3756,(R (R Z6867 u52 52) u116 116)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R u127 (R u79 Z2443 79) 127),(R Z4941 u102 102),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u84 Z1437 84),(R u57 Z3020 57),Z5445⟩,⟨(R Z596 u108 108),Z1754,Z3443,(R (R (R Z5709 u42 42) u102 102) u106 106)⟩,⟨(R Z886 u20 20),(R u121 Z2125 121),Z3858,(R (R Z7133 u28 28) u108 108)⟩,⟨(R u7 Z1141 7),(R u121 Z2542 121),(R (R (R Z5002 u42 42) u102 102) u106 106),(R u7 Z1141 7)⟩⟩,⟨⟨(R u7 Z344 7),(R u126 Z1539 126),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z5513⟩,⟨Z679,(R (R Z1817 u67 67) u103 103),Z3534,(R (R Z5756 u42 42) u106 106)⟩,⟨Z932,Z2251,(R (R (R Z4515 u42 42) u102 102) u106 106),(R (R (R Z7529 u28 28) u52 52) u116 116)⟩,⟨Z1235,(R Z2637 u52 52),(R Z5051 u117 117),Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1322,(R u127 Z2856 127),(R (R Z5274 u42 42) u106 106)⟩,⟨Z483,Z1614,(R u126 Z3301 126),Z5589⟩,⟨Z770,Z1893,Z3641,(R (R (R Z5784 u42 42) u106 106) u117 117)⟩,⟨(R (R u84 Z1020 84) u116 116),(R u62 (R u46 Z2368 46) 62),(R (R Z4860 u42 42) u106 106),(R (R (R Z7844 u52 52) u108 108) u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u84 Z1422 84),(R u121 Z2952 121),(R (R Z5376 u42 42) u106 106)⟩,⟨Z551,(R u65 Z1695 65),Z3341,(R Z5634 u117 117)⟩,⟨(R u65 Z843 65),(R (R Z2077 u102 102) u103 103),Z3784,(R (R Z6899 u52 52) u116 116)⟩,⟨Z1082,(R (R Z2501 u108 108) u110 110),Z4957,Z1082⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z1469 u30 30) u61 61),(R u57 Z3034 57),(R (R Z5465 u42 42) u106 106)⟩,⟨(R Z621 u15 15),(R (R Z1764 u102 102) u106 106),Z3491,(R (R (R (R Z5713 u42 42) u102 102) u106 106) u117 117)⟩,⟨Z897,Z2212,Z3862,(R (R (R Z7168 u52 52) u108 108) u116 116)⟩,⟨Z1191,Z2560,(R Z5010 u102 102),Z1191⟩⟩,⟨⟨(R u1 Z398 1),(R u126 Z1545 126),(R Z3120 u108 108),(R Z5534 u102 102)⟩,⟨(R Z700 u110 110),Z1822,Z3564,(R (R Z5761 u42 42) u106 106)⟩,⟨(R u84 Z945 84),Z2261,Z4734,(R (R (R Z7650 u28 28) u52 52) u116 116)⟩,⟨(R u57 Z1248 57),Z2735,(R (R Z5225 u42 42) u106 106),(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1339,(R (R (R Z2900 u52 52) u54 54) u64 64),Z5295⟩,⟨(R Z491 u106 106),Z1640,(R u126 Z3305 126),(R (R Z5608 u42 42) u106 106)⟩,⟨(R u79 Z785 79),(R u46 Z1926 46),Z3665,(R (R (R Z6562 u28 28) u52 52) u116 116)⟩,⟨Z1038,Z2428,(R (R (R Z4864 u42 42) u106 106) u117 117),Z1038⟩⟩,⟨⟨Z163,Z1427,(R u121 Z2961 121),(R (R Z5380 u42 42) u106 106)⟩,⟨(R Z569 u28 28),(R u65 Z1703 65),Z3375,(R (R Z5664 u42 42) u106 106)⟩,⟨Z859,(R (R Z2081 u72 72) u103 103),Z3806,(R (R Z6990 u52 52) u116 116)⟩,⟨(R (R Z1101 u30 30) u54 54),Z2507,Z4976,(R (R Z1101 u30 30) u54 54)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R Z1496 u125 125),(R u127 (R u121 Z3055 121) 127),(R (R (R Z5469 u42 42) u106 106) u117 117)⟩,⟨Z632,Z1787,Z3500,(R (R Z5728 u102 102) u117 117)⟩,⟨(R u84 Z903 84),(R Z2237 u108 108),Z3868,(R Z7283 u108 108)⟩,⟨Z1202,(R Z2608 u116 116),(R (R Z5015 u42 42) u106 106),Z1202⟩⟩,⟨⟨(R u65 Z427 65),Z1555,(R u126 Z3208 126),(R (R Z5544 u42 42) u106 106)⟩,⟨(R Z704 u110 110),Z1829,Z3579,(R (R Z5766 u42 42) u106 106)⟩,⟨(R (R Z969 u67 67) u87 87),(R u46 Z2300 46),Z4786,(R (R (R Z7728 u52 52) u108 108) u116 116)⟩,⟨(R u121 Z1271 121),(R u126 Z2809 126),(R (R Z5237 u42 42) u106 106),(R u121 Z1271 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z1280 121),Z2826,(R Z5259 u102 102)⟩,⟨Z452,(R u79 Z1585 79),(R u127 (R Z3260 u125 125) 127),Z5552⟩,⟨(R u79 (R u71 Z742 71) 79),Z1845,Z3613,(R (R Z5772 u42 42) u106 106)⟩,⟨(R u84 Z1002 84),(R (R Z2345 u110 110) u125 125),(R (R Z4828 u42 42) u106 106),(R (R Z7801 u52 52) u116 116)⟩⟩,⟨⟨(R u65 Z66 65),(R Z1365 u28 28),(R Z2926 u116 116),Z5343⟩,⟨(R u79 Z526 79),Z1657,Z3323,(R (R (R Z5613 u42 42) u106 106) u117 117)⟩,⟨Z796,(R u7 Z1981 7),Z3742,(R (R Z6861 u52 52) u116 116)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R u127 (R u79 Z2437 79) 127),Z4928,(R (R (R Z1072 u69 69) u87 87) u117 117)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z1433,(R u126 (R u121 Z2996 121) 126),Z5434⟩,⟨Z593,Z1728,Z3417,(R (R Z5669 u42 42) u106 106)⟩,⟨Z883,(R Z2105 u42 42),Z3833,(R (R Z7093 u52 52) u116 116)⟩,⟨Z1127,(R u57 Z2524 57),Z4985,Z1127⟩⟩,⟨⟨(R u7 Z341 7),(R u126 Z1533 126),(R u121 Z3060 121),Z5491⟩,⟨Z653,(R (R Z1813 u67 67) u103 103),Z3521,(R (R Z5753 u42 42) u106 106)⟩,⟨Z909,Z2248,(R (R Z4429 u42 42) u106 106),(R (R (R Z7484 u52 52) u108 108) u116 116)⟩,⟨(R u84 Z1221 84),Z2632,Z5036,(R u84 Z1221 84)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z1311 u28 28) u30 30) u58 58),Z2832,(R (R Z5270 u42 42) u106 106)⟩,⟨Z472,(R u127 (R u79 Z1595 79) 127),(R u127 (R u126 Z3292 126) 127),(R Z5568 u117 117)⟩,⟨(R u79 (R u71 Z749 71) 79),(R (R Z1869 u108 108) u116 116),Z3619,(R (R (R Z5779 u42 42) u106 106) u117 117)⟩,⟨(R u84 Z1013 84),(R u62 (R u46 Z2358 46) 62),(R (R Z4839 u42 42) u106 106),(R (R Z7825 u52 52) u116 116)⟩⟩,⟨⟨(R u65 Z71 65),Z1391,(R u57 Z2946 57),(R (R Z5373 u42 42) u106 106)⟩,⟨Z546,(R u65 Z1689 65),Z3335,Z5618⟩,⟨(R u1 Z814 1),Z2036,Z3776,(R Z6874 u108 108)⟩,⟨Z1076,(R u127 (R u79 Z2446 79) 127),(R (R Z4942 u42 42) u106 106),Z1076⟩⟩,⟨⟨Z247,(R u84 Z1438 84),(R u57 Z3021 57),Z5447⟩,⟨(R Z597 u108 108),(R (R Z1759 u102 102) u106 106),Z3469,(R (R (R Z5710 u42 42) u102 102) u106 106)⟩,⟨(R Z887 u20 20),(R u121 Z2126 121),Z3859,(R (R (R Z7135 u28 28) u52 52) u116 116)⟩,⟨(R u7 Z1145 7),(R u121 Z2547 121),(R Z5003 u102 102),(R u7 Z1145 7)⟩⟩,⟨⟨(R u1 Z389 1),(R u126 Z1541 126),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z5522 u42 42) u106 106)⟩,⟨Z681,Z1818,Z3545,(R (R (R Z5757 u42 42) u106 106) u117 117)⟩,⟨Z935,Z2252,(R (R Z4561 u42 42) u106 106),(R (R (R Z7562 u52 52) u108 108) u116 116)⟩,⟨(R u57 Z1239 57),Z2658,Z5195,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1336,(R (R (R Z2874 u87 87) u103 103) u117 117),(R (R Z5275 u42 42) u106 106)⟩,⟨(R Z488 u106 106),(R (R (R Z1628 u28 28) u30 30) u64 64),(R u126 Z3302 126),Z5591⟩,⟨Z775,(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),Z3649,(R Z5798 u117 117)⟩,⟨(R (R u84 Z1022 84) u116 116),(R u46 (R Z2370 u42 42) 46),(R (R Z4861 u42 42) u106 106),(R (R (R Z7851 u52 52) u108 108) u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1423,(R u121 Z2955 121),(R (R Z5377 u42 42) u106 106)⟩,⟨Z553,(R u65 Z1698 65),Z3351,Z5635⟩,⟨(R u65 Z849 65),(R (R (R Z2078 u72 72) u102 102) u103 103),Z3789,(R (R Z6915 u52 52) u116 116)⟩,⟨Z1088,(R (R Z2503 u108 108) u110 110),Z4963,Z1088⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R Z1470 u30 30) u61 61),(R u127 (R u121 Z3045 121) 127),(R (R Z5466 u42 42) u106 106)⟩,⟨(R u79 Z628 79),Z1765,Z3493,(R (R (R Z5714 u42 42) u102 102) u106 106)⟩,⟨Z899,Z2213,Z3863,(R (R Z7253 u28 28) u108 108)⟩,⟨Z1196,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z5012 u42 42) u106 106),Z1196⟩⟩,⟨⟨(R u65 Z415 65),(R u126 Z1546 126),(R (R Z3123 u108 108) u116 116),(R Z5535 u102 102)⟩,⟨(R Z701 u110 110),Z1823,Z3566,(R (R Z5762 u42 42) u106 106)⟩,⟨(R u84 Z947 84),Z2262,(R (R Z4741 u42 42) u106 106),(R Z7663 u108 108)⟩,⟨(R u121 Z1265 121),(R (R Z2740 u54 54) u61 61),Z5226,(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1340,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z5317 u42 42) u106 106)⟩,⟨(R Z492 u106 106),Z1653,(R u126 Z3306 126),(R (R Z5609 u42 42) u106 106)⟩,⟨(R u79 Z787 79),(R u46 Z1929 46),Z3666,(R (R Z6844 u28 28) u108 108)⟩,⟨Z1041,(R u127 Z2430 127),(R (R Z4865 u42 42) u106 106),Z1041⟩⟩,⟨⟨(R Z164 u20 20),(R u84 Z1428 84),(R u121 Z2962 121),(R Z5420 u102 102)⟩,⟨(R Z570 u28 28),(R u65 Z1704 65),Z3382,(R (R Z5665 u42 42) u106 106)⟩,⟨Z864,Z2083,Z3823,(R (R (R Z6999 u28 28) u52 52) u116 116)⟩,⟨Z1114,(R u57 Z2509 57),(R Z4980 u102 102),Z1114⟩⟩,⟨⟨(R u7 Z335 7),(R Z1497 u125 125),(R u127 (R u121 Z3056 121) 127),(R (R Z5470 u42 42) u106 106)⟩,⟨Z635,Z1793,Z3501,(R Z5732 u102 102)⟩,⟨(R u84 Z904 84),(R Z2238 u108 108),Z3875,(R (R Z7285 u52 52) u116 116)⟩,⟨(R Z1203 u20 20),(R Z2610 u116 116),(R (R Z5016 u42 42) u106 106),(R Z1203 u20 20)⟩⟩,⟨⟨(R u65 Z431 65),Z1558,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R (R Z5545 u42 42) u106 106)⟩,⟨(R u79 (R u71 Z733 71) 79),Z1831,Z3589,(R (R Z5768 u42 42) u106 106)⟩,⟨(R u84 Z997 84),(R u46 Z2302 46),(R (R Z4789 u42 42) u106 106),(R (R (R (R Z7764 u28 28) u52 52) u108 108) u116 116)⟩,⟨(R u121 Z1274 121),(R u126 Z2813 126),Z5238,(R u121 Z1274 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14242 ok14242)
