import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s38208 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506545) (lf 891817192172601406) (lf 57349)) (node (lf 55528894341157) (lf 1117024657037197323) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630403) (lf 9150620983040286703660) (lf 1630403) (lf 1630403)) (node (lf 1071986469458690218) (lf 8634112172065223917654) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 253963) (lf 864776894657298443) (lf 253963) (lf 253963)) (node (lf 26941055082509) (lf 8633941001194523066392) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731147) (lf 8855473082258443518004) (lf 7449731147) (lf 7449731147)) (node (lf 16510632114) (lf 101164197281800) (lf 16510632114) (lf 16510632114))) (node (node (lf 47832447000599) (lf 100059450884107) (lf 47832447000599) (lf 47832447000599)) (node (lf 16174686353) (lf 7379517370382741323804) (lf 16174686353) (lf 16174686353)) (node (lf 66526963769417) (lf 1026926274868150330) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211535) (lf 6125039690877872898070) (lf 3211535) (lf 3211535))) (node (node (lf 2080595991) (lf 1008916274136809479) (lf 2080595991) (lf 2080595991)) (node (lf 12953526425) (lf 7379508371979579588652) (lf 12953526425) (lf 12953526425)) (node (lf 15772442787) (lf 9150593972437638709312) (lf 15772442787) (lf 15772442787)) (node (lf 3375425) (lf 8191210140623480274976) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1335435) (lf 3383707) (lf 130854232637528) (lf 1335435)) (node (lf 56628540203047) (lf 774702702684110872) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217785703672605851654) (lf 98961147248692) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584211023) (lf 9150621013826612281444) (lf 7584211023) (lf 7584211023))) (node (node (lf 1433759) (lf 1116978477548142603) (lf 1433759) (lf 1433759)) (node (lf 8707655931444491223180) (lf 1080947480969445400) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62127843434569) (lf 864791189114060854) (lf 62127843434569) (lf 62127843434569)) (node (lf 16577781943) (lf 1071931485487562760) (lf 16577781943) (lf 16577781943))) (node (node (lf 7896026205551422750854) (lf 1116992771199516679) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1482805) (lf 1080949679992553500) (lf 1482805) (lf 1482805)) (node (lf 6510338127) (lf 128649974612026) (lf 6510338127) (lf 6510338127)) (node (lf 3440925) (lf 7305703369191469744150) (lf 3440925) (lf 3440925))) (node (node (lf 1318945) (lf 126452897726540) (lf 1318945) (lf 1318945)) (node (lf 864795044384964764) (lf 8633895976193365557292) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 65427854647335) (lf 1117002666804346952) (lf 65427854647335) (lf 65427854647335)) (node (lf 3490121) (lf 855774095059959844) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1368199) (lf 819738704125280280) (lf 1071971067906162768) (lf 1368199)) (node (lf 1450151) (lf 8264952076524132401176) (lf 1450151) (lf 1450151)) (node (lf 48933166964745) (lf 9150449850652492824628) (lf 48933166964745) (lf 48933166964745)) (node (lf 8855513644349823500462) (lf 7674521149379438624776) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10805715085) (lf 98959939239947) (lf 10805715085) (lf 10805715085)) (node (lf 12819243183) (lf 8634112137980363456536) (lf 12819243183) (lf 12819243183)) (node (lf 1080987069898670280) (lf 963870381587398710) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 210014640652382) (lf 828755799320117260) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 12416458905) (lf 126452897726522) (lf 12416458905) (lf 12416458905)) (node (lf 11437512784544503578646) (lf 8633977032190565351452) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510338081) (lf 1117018059967332410) (lf 6510338081) (lf 6510338081)) (node (lf 3162411) (lf 936831191771381782) (lf 3162411) (lf 3162411))) (node (node (lf 123708011454623) (lf 1080981565829988359) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691372719) (lf 8412580083304722071596) (lf 106115691372719) (lf 106115691372719)) (node (lf 16711999717) (lf 8634112164368642523208) (lf 16711999717) (lf 16711999717)) (node (lf 3178845) (lf 999900283486847014) (lf 3178845) (lf 3178845)))) (node (node (node (lf 352267) (lf 1026904284635267083) (lf 352267) (lf 352267)) (node (lf 58827831894059) (lf 864774695634288664) (lf 58827831894059) (lf 58827831894059)) (node (lf 12175328513094792527882) (lf 8265105214304626065460) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 141303419363505) (lf 738665111585325064) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1466515) (lf 1026919680147488820) (lf 1466515) (lf 1466515)) (node (lf 11215908654132681342992) (lf 8855211860285916020764) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 103367511432038939215052822) (lf 8855446061760190873654) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3449251) (lf 7674701295563557027852) (lf 3449251) (lf 3449251))) (node (node (lf 1279039888305635340) (lf 1026926277217255488) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 9076653869361651925142) (lf 8486511165991677591580) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 140752589553824) (lf 1008911876090331200) (lf 140752589553824) (lf 140752589553824)) (node (lf 3391797) (lf 7453340374375221149722) (lf 3391797) (lf 3391797))) (node (node (lf 1335331) (lf 1035953267681312868) (lf 1335331) (lf 1335331)) (node (lf 106115691389089) (lf 1080958476085723180) (lf 106115691389089) (lf 106115691389089)) (node (lf 1117024664420122824) (lf 1035953265466703948) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3408231) (lf 936842186887659562) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 548869) (lf 3252619) (lf 1071961177267748926) (lf 548869)) (node (lf 10773348927599370608644) (lf 702645108646051864) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 15235375299) (lf 819754092120686644) (lf 15235375299) (lf 15235375299)) (node (lf 16175177963) (lf 9150666042126304673878) (lf 16175177963) (lf 16175177963))) (node (node (lf 81605370723245044590002182) (lf 85767007469579) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1351106279510409228) (lf 7896107267041817853976) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14027448523) (lf 9150666023434607001652) (lf 14027448523) (lf 14027448523)) (node (lf 8121147479) (lf 7674701293364533772296) (lf 8121147479) (lf 8121147479))) (node (node (lf 84023517546408279848181766) (lf 900819990092513334) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3691421747) (lf 8412535038512355262492) (lf 3691421747) (lf 3691421747)) (node (lf 12691792317210438467608) (lf 109956263641146) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3326223) (lf 7305631311597431685142) (lf 3326223) (lf 3326223))) (node (node (lf 6375596055) (lf 1026930675263766600) (lf 6375596055) (lf 6375596055)) (node (lf 9150449853405433594008) (lf 8412526040109193527340) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 195719848542244) (lf 9150611986836148224064) (lf 195719848542244) (lf 195719848542244)) (node (lf 3522881) (lf 936836689329520672) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597603) (lf 3539327) (lf 8191246185913173721150) (lf 1597603)) (node (lf 10847144912193109417990) (lf 8264916047727113371672) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 118211393167559) (lf 1035926877187293236) (lf 118211393167559) (lf 118211393167559)) (node (lf 61030076833839) (lf 9150639029324633423974) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1187857) (lf 94561892663307) (lf 1187857) (lf 1187857)) (node (lf 1433647) (lf 8634040080386325397528) (lf 1433647) (lf 1433647)) (node (lf 62127843418129) (lf 8486367065097252634678) (lf 62127843418129) (lf 62127843418129)) (node (lf 206716307161176) (lf 8781325796003048243212) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 48929945346057) (lf 105557411708939) (lf 48929945346057) (lf 48929945346057)) (node (lf 20669964324) (lf 7896071240443822080028) (lf 20669964324) (lf 20669964324)) (node (lf 12913153249393488019486) (lf 1026938369496236090) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3277089) (lf 891813891356016662) (lf 3277089) (lf 3277089))) (node (node (lf 53328528777241) (lf 131950455947340) (lf 53328528777241) (lf 53328528777241)) (node (lf 35738356211759) (lf 900814488306401324) (lf 35738356211759) (lf 35738356211759)) (node (lf 13208400242012120989734) (lf 8634040106774604464200) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3391821) (lf 8781541981979301953572) (lf 3391821) (lf 3391821)))) (node (node (node (lf 9739988966106397196292) (lf 864774695634010119) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11879620745) (lf 8855247886883911794712) (lf 11879620745) (lf 11879620745)) (node (lf 12101460473106039095304) (lf 8412616116499787612212) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1974385) (lf 693629115311538184) (lf 1974385) (lf 1974385))) (node (node (lf 11879456905) (lf 864790093830291508) (lf 11879456905) (lf 11879456905)) (node (lf 16040452267) (lf 9150638986443679940632) (lf 16040452267) (lf 16040452267)) (node (lf 8855446076609906933904) (lf 1053942375476985910) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 17249018097) (lf 8191120057635816423436) (lf 17249018097) (lf 17249018097))) (node (node (lf 1269787) (lf 136347495383047) (lf 1269787) (lf 1269787)) (node (lf 135802505339063) (lf 1026906483658948636) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510288929) (lf 1080992560946430010) (lf 6510288929) (lf 6510288929)) (node (lf 3309867) (lf 7010483408616565243930) (lf 3309867) (lf 3309867))) (node (node (lf 123705863938193) (lf 1117010363385823243) (lf 123705863938193) (lf 123705863938193)) (node (lf 105565935550622) (lf 900814488574951468) (lf 105565935550622) (lf 105565935550622)) (node (lf 16711999689) (lf 9150666034429723279432) (lf 16711999689) (lf 16711999689)) (node (lf 3244383) (lf 8191210143922015158310) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1400971) (lf 1116976278524854279) (lf 1400971) (lf 1400971)) (node (lf 129204361732267) (lf 1008889885857628184) (lf 129204361732267) (lf 129204361732267)) (node (lf 1053955576127045770) (lf 8855401024664405458996) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16174948529) (lf 7674593206973476683784) (lf 16174948529) (lf 16174948529))) (node (node (lf 1253523) (lf 1035926879402246196) (lf 1253523) (lf 1253523)) (node (lf 106114751783085) (lf 7084360458003596869660) (lf 106114751783085) (lf 106114751783085)) (node (lf 135804653068439) (lf 8855464076158700388406) (lf 135804653068439) (lf 135804653068439)) (node (lf 3383707) (lf 891789697939456012) (lf 3383707) (lf 3383707))) (node (node (lf 10537361549) (lf 1053947874981527616) (lf 10537361549) (lf 10537361549)) (node (lf 12416639157) (lf 8486529180390187106332) (lf 12416639157) (lf 12416639157)) (node (lf 6778806339) (lf 1080969471202000960) (lf 6778806339) (lf 6778806339)) (node (lf 3522869) (lf 738678305724858400) (lf 3522869) (lf 3522869))) (node (node (lf 11208532131) (lf 1117018060974129252) (lf 11208532131) (lf 11208532131)) (node (lf 106115557171361) (lf 8486466138791496826924) (lf 106115557171361) (lf 106115557171361)) (node (lf 1630363545429098538) (lf 1117019159478976588) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3391851) (lf 101166881636400) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 548875) (lf 3449251) (lf 999907981276201030) (lf 548875)) (node (lf 125905692565667) (lf 8264843990133075312664) (lf 125905692565667) (lf 125905692565667)) (node (lf 15302459586) (lf 7896026217641687826484) (lf 15302459586) (lf 15302459586)) (node (lf 16175177901) (lf 9150612004428334268512) (lf 16175177901) (lf 16175177901))) (node (node (lf 1433745) (lf 1008892087766876188) (lf 1433745) (lf 1433745)) (node (lf 103915460059301) (lf 8633977029991542095896) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893198023) (lf 963870381587251254) (lf 13893198023) (lf 13893198023)) (node (lf 974903) (lf 7674737322161552801800) (lf 974903) (lf 974903))) (node (node (lf 118208171548823) (lf 963870381587218443) (lf 118208171548823) (lf 118208171548823)) (node (lf 3959873587) (lf 9150404801462079504412) (lf 3959873587) (lf 3959873587)) (node (lf 14899822746) (lf 1035937872303685690) (lf 14899822746) (lf 14899822746)) (node (lf 3277079) (lf 738672808166719510) (lf 3277079) (lf 3277079))) (node (node (lf 12819112095) (lf 1117002667811340360) (lf 12819112095) (lf 12819112095)) (node (lf 1414164371814563866) (lf 819749694074175532) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1876195) (lf 9150639008433912496192) (lf 1876195) (lf 1876195)) (node (lf 3227975) (lf 828753601907441700) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483134469) (lf 131950455947275) (lf 8781587032269226901566) (lf 2483134469)) (node (lf 15503515811) (lf 8855211858086892765208) (lf 15503515811) (lf 15503515811)) (node (lf 7896134315035445444742) (lf 7379562419573154644020) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 110620845065368920025317422) (lf 630578720528236552) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5435957261) (lf 1035922481355735084) (lf 5435957261) (lf 5435957261)) (node (lf 7449485359) (lf 8486511163792654336024) (lf 7449485359) (lf 7449485359)) (node (lf 101553901350691461298454544) (lf 900819986133090358) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16712130745) (lf 720652912099065868) (lf 16712130745) (lf 16712130745))) (node (node (lf 10330573015638421454856) (lf 9328754746) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 12685090997) (lf 8633941003393546321948) (lf 12685090997) (lf 12685090997)) (node (lf 123710025162959) (lf 1026943867054456890) (lf 123710025162959) (lf 123710025162959)) (node (lf 3227941) (lf 1071957876451164182) (lf 3227941) (lf 3227941))) (node (node (lf 87045020344130017658339344) (lf 136347495530507) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 4362592287) (lf 1026915279751823404) (lf 4362592287) (lf 4362592287)) (node (lf 16040911047) (lf 8486511190180933402696) (lf 16040911047) (lf 16040911047)) (node (lf 3244369) (lf 8781415882289246978086) (lf 3244369) (lf 3244369)))) (node (node (node (lf 10268844169) (lf 900803497418096664) (lf 10268844169) (lf 10268844169)) (node (lf 1351817) (lf 7379517368183718068248) (lf 1351817) (lf 1351817)) (node (lf 14027399367) (lf 9150485879449511854132) (lf 14027399367) (lf 14027399367)) (node (lf 202317723467824) (lf 7010483398720960593928) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 14027202705) (lf 98961147199495) (lf 14027202705) (lf 14027202705)) (node (lf 1450033) (lf 774704901707366428) (lf 1450033) (lf 1450033)) (node (lf 52232775721031) (lf 8412679167994082541622) (lf 52232775721031) (lf 52232775721031)) (node (lf 17248952513) (lf 7674638245168773726220) (lf 17248952513) (lf 17248952513))) (node (node (lf 10537361555) (lf 900825483422728199) (lf 10537361555) (lf 10537361555)) (node (lf 105015642841239) (lf 1116978477548535836) (lf 105015642841239) (lf 105015642841239)) (node (lf 141302345490641) (lf 7896107289032050409536) (lf 141302345490641) (lf 141302345490641)) (node (lf 3457325) (lf 7010528444612839030810) (lf 3457325) (lf 3457325))) (node (node (lf 123708011454617) (lf 1035951066443415563) (lf 123708011454617) (lf 123708011454617)) (node (lf 1581121) (lf 8486403088396713525292) (lf 1581121) (lf 1581121)) (node (lf 1974501) (lf 1053959967663112268) (lf 1974501) (lf 1974501)) (node (lf 3490145) (lf 8191246172719034187814) (lf 3490145) (lf 3490145)))) (node (node (node (lf 80999653353768227677749252) (lf 774704900767711243) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8633859947400709554314) (lf 1080947480969297944) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1495239061920104460) (lf 8634085131775761973300) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 974899) (lf 765686709349597192) (lf 974899) (lf 974899))) (node (node (lf 1482905) (lf 1053941275965161483) (lf 1482905) (lf 1482905)) (node (lf 132504104607919) (lf 8264952078723155656732) (lf 132504104607919) (lf 132504104607919)) (node (lf 135254360244374) (lf 9150620988537844842550) (lf 135254360244374) (lf 135254360244374)) (node (lf 3260681) (lf 8191291194421656813580) (lf 3260681) (lf 3260681))) (node (node (lf 12684894365) (lf 1116998269764829248) (lf 12684894365) (lf 12684894365)) (node (lf 136902151184567) (lf 8634112140179386712092) (lf 136902151184567) (lf 136902151184567)) (node (lf 15504023779) (lf 8486466149786613104704) (lf 15504023779) (lf 15504023779)) (node (lf 3522871) (lf 792721501253402656) (lf 3522871) (lf 3522871))) (node (node (lf 11476983971) (lf 1080990363466727526) (lf 11476983971) (lf 11476983971)) (node (lf 7121298999747529801888) (lf 8855446056262632734764) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 131407546245347) (lf 8412724221582542372950) (lf 131407546245347) (lf 131407546245347)) (node (lf 3285391) (lf 8781505959779352690736) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 114361558040656) (lf 77978150488493595035746308)) (node (lf 15369412773) (lf 8855139800492854706200) (lf 15369412773) (lf 15369412773)) (node (lf 56630687899719) (lf 8855256909476329340980) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129856929895) (lf 9150639026026098540640) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1695883) (lf 1053928081825431563) (lf 1695883) (lf 1695883)) (node (lf 97318390243469) (lf 1008889885857775640) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714439) (lf 1053942375476838454) (lf 16040714439) (lf 16040714439)) (node (lf 16712130791) (lf 909801897425715208) (lf 16712130791) (lf 16712130791))) (node (node (lf 6715326495144419672198) (lf 1026920779659116598) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12148170899) (lf 963856087936090140) (lf 12148170899) (lf 12148170899)) (node (lf 630813) (lf 117653516156986) (lf 630813) (lf 630813)) (node (lf 3162395) (lf 747680007421476886) (lf 3162395) (lf 3162395))) (node (node (lf 14966579355) (lf 123154362794060) (lf 14966579355) (lf 14966579355)) (node (lf 12953559197) (lf 7896026213243641315372) (lf 12953559197) (lf 12953559197)) (node (lf 1876133) (lf 1026930672914759752) (lf 1876133) (lf 1876133)) (node (lf 3375433) (lf 855785095276511268) (lf 3375433) (lf 3375433)))) (node (node (node (lf 319495) (lf 810731499300257799) (lf 8781587036667273412678) (lf 319495)) (node (lf 11879637157) (lf 7084360455804573614104) (lf 11879637157) (lf 11879637157)) (node (lf 8486466157489704943750) (lf 8412580087702768582708) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407411994831) (lf 6493929528659879837704) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 3288604689) (lf 1116987273641295883) (lf 3288604689) (lf 3288604689)) (node (lf 4228243495) (lf 8486529178191163850776) (lf 4228243495) (lf 4228243495)) (node (lf 132506252353737) (lf 8486403093894271664182) (lf 132506252353737) (lf 132506252353737)) (node (lf 2105533) (lf 828753600296828940) (lf 2105533) (lf 2105533))) (node (node (lf 12416393367) (lf 123151745237003) (lf 12416393367) (lf 12416393367)) (node (lf 1499191) (lf 7896107269240841109532) (lf 1499191) (lf 1499191)) (node (lf 1008928926440472734) (lf 1117015860944044090) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3227943) (lf 7674737329858134196246) (lf 3227943) (lf 3227943))) (node (node (lf 106113677910173) (lf 1026938369496236043) (lf 106113677910173) (lf 106113677910173)) (node (lf 4228341791) (lf 7379562415175108132908) (lf 4228341791) (lf 4228341791)) (node (lf 131407143526599) (lf 8486529204579442917448) (lf 131407143526599) (lf 131407143526599)) (node (lf 3424599) (lf 891813892429758502) (lf 3424599) (lf 3424599)))) (node (node (node (lf 900803498022609030) (lf 963853892201398296) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1515657) (lf 8412535036313332006936) (lf 1515657) (lf 1515657)) (node (lf 1663051) (lf 1035926877187440692) (lf 1663051) (lf 1663051)) (node (lf 17248952559) (lf 8191075019440519381000) (lf 17248952559) (lf 17248952559))) (node (node (lf 3422740499) (lf 963869285364187188) (lf 3422740499) (lf 3422740499)) (node (lf 35737416605713) (lf 8264916049926136627228) (lf 35737416605713) (lf 35737416605713)) (node (lf 47834326425623) (lf 9150548930943806783542) (lf 47834326425623) (lf 47834326425623)) (node (lf 3195139) (lf 936849886958714892) (lf 3195139) (lf 3195139))) (node (node (lf 18143888236557) (lf 963875882433953856) (lf 18143888236557) (lf 18143888236557)) (node (lf 135802505322647) (lf 8634040082585348653084) (lf 135802505322647) (lf 135802505322647)) (node (lf 140752589668560) (lf 8633977051981774651456) (lf 140752589668560) (lf 140752589668560)) (node (lf 3244337) (lf 855785094605422618) (lf 3244337) (lf 3244337))) (node (node (lf 8265006124671624773784) (lf 1117015860944044039) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1441187619047604256) (lf 963864884029259820) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 16712081609) (lf 1035951066443415628) (lf 16712081609) (lf 16712081609)) (node (lf 3424613) (lf 828759099868315690) (lf 3424613) (lf 3424613)))) (node (node (node (lf 774704907479523466) (lf 819740903148535836) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1417261) (lf 7896071238244798824472) (lf 1417261) (lf 1417261)) (node (lf 6376005711) (lf 8634103146174271488052) (lf 6376005711) (lf 6376005711)) (node (lf 1666396739890462770) (lf 8781442887394336833544) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 30238247673875) (lf 1116991672695062580) (lf 30238247673875) (lf 30238247673875)) (node (lf 106114751766673) (lf 8855247889082935050268) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287348761) (lf 900825483422728250) (lf 53332287348761) (lf 53332287348761)) (node (lf 3195149) (lf 5903651740395191353366) (lf 3195149) (lf 3195149))) (node (node (lf 2214846491) (lf 109956263641099) (lf 2214846491) (lf 2214846491)) (node (lf 12953526453) (lf 9150638988642703196188) (lf 12953526453) (lf 12953526453)) (node (lf 15772475619) (lf 8412724209487914467392) (lf 15772475619) (lf 15772475619)) (node (lf 3473723) (lf 101165807894560) (lf 3473723) (lf 3473723))) (node (node (lf 15235113123) (lf 1117021358502264843) (lf 15235113123) (lf 15235113123)) (node (lf 9445602264933327044768) (lf 8855464070661142249516) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 131407411962027) (lf 9150593984532266614870) (lf 131407411962027) (lf 131407411962027)) (node (lf 3408241) (lf 8781541988576371720240) (lf 3408241) (lf 3408241)))))) (node (node (node (node (node (lf 90117) (lf 3539313) (lf 936853188446388286) (lf 90117)) (node (lf 10773132750418740527108) (lf 6346382606463792283672) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1663171) (lf 8855491092258906521644) (lf 1663171) (lf 1663171)) (node (lf 1071986469458493610) (lf 8855473100950141190230) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 385035) (lf 864776899690758172) (lf 385035) (lf 385035)) (node (lf 1351106279510458404) (lf 8855301930079440338968) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6375989319) (lf 9150620987438333214772) (lf 6375989319) (lf 6375989319)) (node (lf 2023543) (lf 999900281473581064) (lf 2023543) (lf 2023543))) (node (node (lf 47832447049751) (lf 864791193073483830) (lf 47832447049751) (lf 47832447049751)) (node (lf 132504104607889) (lf 819740899189112860) (lf 132504104607889) (lf 132504104607889)) (node (lf 53332287234073) (lf 1035933474257109050) (lf 53332287234073) (lf 53332287234073)) (node (lf 3244303) (lf 6493974572352735019030) (lf 3244303) (lf 3244303))) (node (node (lf 4228112411) (lf 1008916276754251848) (lf 4228112411) (lf 4228112411)) (node (lf 16711688377) (lf 810742496027377708) (lf 16711688377) (lf 16711688377)) (node (lf 8634112179769926238370) (lf 8486529200181396406336) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3408193) (lf 7674737335355692335136) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597579) (lf 3408255) (lf 1071978769453793374) (lf 1597579)) (node (lf 10846928735012479320070) (lf 7379472332187444281368) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98531217821735768226848774) (lf 963869282075623476) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7584210991) (lf 8855491123045232099428) (lf 7584210991) (lf 7584210991))) (node (node (lf 1695903) (lf 810742494416699399) (lf 1695903) (lf 1695903)) (node (lf 8707709976289488486540) (lf 1116976278525280280) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53331750395977) (lf 7896071254737473241142) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577650871) (lf 6272568601973985820684) (lf 16577650871) (lf 16577650871))) (node (node (lf 1253401) (lf 1116992772206690358) (lf 1253401) (lf 1253401)) (node (lf 169328347856932) (lf 1116978477548388380) (lf 169328347856932) (lf 169328347856932)) (node (lf 6510338079) (lf 131948912148538) (lf 6510338079) (lf 6510338079)) (node (lf 3178785) (lf 792716003695263766) (lf 3178785) (lf 3178785))) (node (node (lf 35736342749213) (lf 126450682920971) (lf 35736342749213) (lf 35736342749213)) (node (lf 1564735) (lf 8855256905078282829868) (lf 1564735) (lf 1564735)) (node (lf 13208400242012121219142) (lf 8265105225299742343240) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3539273) (lf 8781505953182282924068) (lf 3539273) (lf 3539273)))) (node (node (node (lf 1630343) (lf 83571943882776) (lf 1630343) (lf 1630343)) (node (lf 1515687) (lf 8412526029114077249560) (lf 1515687) (lf 1515687)) (node (lf 48933703852041) (lf 900818886621462580) (lf 48933703852041) (lf 48933703852041)) (node (lf 1080995317913600174) (lf 675614716802023432) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 11879456909) (lf 98965375107124) (lf 11879456909) (lf 11879456909)) (node (lf 16040468655) (lf 8855473066865280729112) (lf 16040468655) (lf 16040468655)) (node (lf 1008921229322158224) (lf 1008906378532192310) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 210014640652350) (lf 7010528436916257636364) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 12416393353) (lf 126450682773515) (lf 12416393353) (lf 12416393353)) (node (lf 105015777091763) (lf 8855337961075482624028) (lf 105015777091763) (lf 105015777091763)) (node (lf 53332690018385) (lf 1053968763756265530) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195179) (lf 8781587010278994346006) (lf 3195179) (lf 3195179))) (node (node (lf 106113677893785) (lf 1080981565829988363) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115691372703) (lf 8486367059599694495788) (lf 106115691372703) (lf 106115691372703)) (node (lf 1892581) (lf 8855473093253559795784) (lf 1892581) (lf 1892581)) (node (lf 3342685) (lf 1071957877524906022) (lf 3342685) (lf 3342685)))) (node (node (node (lf 614411) (lf 1035911486239457304) (lf 614411) (lf 614411)) (node (lf 90067113590792198824411146) (lf 900803493190123544) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893198019) (lf 8412679166894570913844) (lf 13893198019) (lf 13893198019)) (node (lf 16175177937) (lf 8781388844198808289288) (lf 16175177937) (lf 16175177937))) (node (node (lf 10403111059) (lf 1026919677798285323) (lf 10403111059) (lf 10403111059)) (node (lf 11216124826914795126800) (lf 9150359765465805717532) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 103367511432038389123694614) (lf 9150593966940080570422) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3482023) (lf 855760900920426508) (lf 3482023) (lf 3482023))) (node (node (lf 10805813403) (lf 1026926274868150283) (lf 10805813403) (lf 10805813403)) (node (lf 9076626847213796245654) (lf 8634085118581622439964) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1859683) (lf 1026926274868248640) (lf 1859683) (lf 1859683)) (node (lf 3424565) (lf 7674701303260138422298) (lf 3424565) (lf 3424565))) (node (node (lf 2617548835) (lf 1053967664244621323) (lf 2617548835) (lf 2617548835)) (node (lf 106115691323553) (lf 1116987273641558060) (lf 106115691323553) (lf 106115691323553)) (node (lf 1925227) (lf 1080989262411497548) (lf 1925227) (lf 1925227)) (node (lf 3424615) (lf 855785096081817648) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 548871) (lf 3375481) (lf 909835988728627270) (lf 548871)) (node (lf 11611185315) (lf 7084252369413516525592) (lf 11611185315) (lf 11611185315)) (node (lf 1646787) (lf 7084369478396991160372) (lf 1646787) (lf 1646787)) (node (lf 15906726117) (lf 8486529217773582450784) (lf 15906726117) (lf 15906726117))) (node (node (lf 1187979) (lf 963856091224653852) (lf 1187979) (lf 1187979)) (node (lf 97318390292645) (lf 8265042148516679974936) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448519) (lf 864791188308705334) (lf 14027448519) (lf 14027448519)) (node (lf 8121147447) (lf 855758701897170952) (lf 8121147447) (lf 8121147447))) (node (node (lf 84023517546408279781031942) (lf 900819985864507403) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3959857203) (lf 8486322014807327686684) (lf 3959857203) (lf 3959857203)) (node (lf 14966939803) (lf 963880277192015930) (lf 14966939803) (lf 14966939803)) (node (lf 3162391) (lf 720658409657204758) (lf 3162391) (lf 3162391))) (node (node (lf 6375858207) (lf 1035937874518523976) (lf 6375858207) (lf 6375858207)) (node (lf 34638576050203) (lf 8486313016404165951532) (lf 34638576050203) (lf 34638576050203)) (node (lf 195719848542244) (lf 8634112159970596012096) (lf 195719848542244) (lf 195719848542244)) (node (lf 3547567) (lf 8781587015776552484896) (lf 3547567) (lf 3547567)))) (node (node (node (lf 873787397950750854) (lf 105562176487435) (lf 8781541996272953114686) (lf 873787397950750854)) (node (lf 88859811120685952352403462) (lf 8412490000317058220056) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127008023060679) (lf 1053941275965210676) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449960495) (lf 9150666050922397696102) (lf 7449960495) (lf 7449960495))) (node (node (lf 1140957193) (lf 900814488306286599) (lf 1140957193) (lf 1140957193)) (node (lf 3288719403) (lf 8855401009271242670104) (lf 3288719403) (lf 3288719403)) (node (lf 62128917192777) (lf 8633941017687197483062) (lf 62128917192777) (lf 62128917192777)) (node (lf 25233924214) (lf 6272586616372495335436) (lf 25233924214) (lf 25233924214))) (node (node (lf 48930482233353) (lf 109960223064122) (lf 48930482233353) (lf 48930482233353)) (node (lf 12416622771) (lf 8265006121918684200988) (lf 12416622771) (lf 12416622771)) (node (lf 15101321431) (lf 1035945568885194810) (lf 15101321431) (lf 15101321431)) (node (lf 3326241) (lf 936849887629803542) (lf 3326241) (lf 3326241))) (node (node (lf 53330676293661) (lf 131948912148491) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738356211743) (lf 94563100737580) (lf 35738356211743) (lf 35738356211743)) (node (lf 16040911075) (lf 8855401035659521736776) (lf 16040911075) (lf 16040911075)) (node (lf 3440973) (lf 936838888352776228) (lf 3440973) (lf 3440973)))) (node (node (node (lf 79791760533807327459983364) (lf 864774700399067160) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1450149) (lf 9150395792063801491480) (lf 1450149) (lf 1450149)) (node (lf 14027399367) (lf 8486403092794760036404) (lf 14027399367) (lf 14027399367)) (node (lf 62129856716849) (lf 6125039683181291503624) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14026940553) (lf 900818886352863239) (lf 14026940553) (lf 14026940553)) (node (lf 12819226791) (lf 9150666008041444212760) (lf 12819226791) (lf 12819226791)) (node (lf 1080987069898621072) (lf 1080963973643862070) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 17249018081) (lf 828759097855049740) (lf 17249018081) (lf 17249018081))) (node (node (lf 85231410240267290920763402) (lf 136348502523962) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 101717107859607) (lf 1035913683047907356) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510223393) (lf 1117021358502264890) (lf 6510223393) (lf 6510223393)) (node (lf 3375405) (lf 6272640667264605274138) (lf 3375405) (lf 3375405))) (node (node (lf 123708011454621) (lf 1026943869403299936) (lf 123708011454621) (lf 123708011454621)) (node (lf 105565935485086) (lf 7896107278036934131756) (lf 105565935485086) (lf 105565935485086)) (node (lf 2040039) (lf 1008923970718318668) (lf 2040039) (lf 2040039)) (node (lf 3277151) (lf 8781505954281794551846) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1663115) (lf 1116976279532273688) (lf 1663115) (lf 1663115)) (node (lf 129204227498147) (lf 1026904284635545624) (lf 129204227498147) (lf 129204227498147)) (node (lf 5436448843) (lf 9150548929844295155764) (lf 5436448843) (lf 5436448843)) (node (lf 141303419117745) (lf 747672310840082440) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1286291) (lf 1035926877187244043) (lf 1286291) (lf 1286291)) (node (lf 132503030849709) (lf 7379508363183486566428) (lf 132503030849709) (lf 132503030849709)) (node (lf 135254830145734) (lf 9150611981338590085174) (lf 135254830145734) (lf 135254830145734)) (node (lf 3178761) (lf 8191246158425383026700) (lf 3178761) (lf 3178761))) (node (node (lf 12684861595) (lf 1053947873035026443) (lf 12684861595) (lf 12684861595)) (node (lf 136901614297269) (lf 8634103132980131954716) (lf 136901614297269) (lf 136901614297269)) (node (lf 6778806307) (lf 1116998268757835840) (lf 6778806307) (lf 6778806307)) (node (lf 3359031) (lf 828753601639006240) (lf 3359031) (lf 3359031))) (node (node (lf 11476967587) (lf 1117018059967332363) (lf 11476967587) (lf 11476967587)) (node (lf 106115557105825) (lf 9150548925446248644652) (lf 106115557105825) (lf 106115557105825)) (node (lf 1630363545428901930) (lf 1080992560946430028) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3441003) (lf 999900284157935664) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 286739) (lf 3473785) (lf 1071965575314260038) (lf 286739)) (node (lf 125906229436579) (lf 8412417942723020161048) (lf 125906229436579) (lf 125906229436579)) (node (lf 1630279) (lf 8264961099116549947444) (lf 1630279) (lf 1630279)) (node (lf 15906676909) (lf 8634112177562782056544) (lf 15906676909) (lf 15906676909))) (node (node (lf 1695889) (lf 1026906486007955484) (lf 1695889) (lf 1695889)) (node (lf 95119232770189) (lf 8855337958876459368472) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972619) (lf 1008906378532044854) (lf 14966972619) (lf 14966972619)) (node (lf 7986798679) (lf 891787498916200456) (lf 7986798679) (lf 7986798679))) (node (node (lf 118209782161559) (lf 1008906378532012043) (lf 118209782161559) (lf 118209782161559)) (node (lf 3959840803) (lf 864776894657544220) (lf 3959840803) (lf 3959840803)) (node (lf 1654938) (lf 1053952271081603130) (lf 1654938) (lf 1654938)) (node (lf 3293463) (lf 8781388851895389683734) (lf 3293463) (lf 3293463))) (node (node (lf 14966595743) (lf 1117002668079775816) (lf 14966595743) (lf 14966595743)) (node (lf 1414162721943142426) (lf 7084369473998944649260) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15369789605) (lf 9150666030031676768320) (lf 15369789605) (lf 15369789605)) (node (lf 3260743) (lf 828755800930730020) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1105927) (lf 136348502523915) (lf 999903577189843006) (lf 1105927)) (node (lf 12282355879) (lf 9150359763266782461976) (lf 12282355879) (lf 12282355879)) (node (lf 8486430125394151096454) (lf 864790089602433076) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132507192090855) (lf 8781280757807751200776) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 2214731785) (lf 1080958476085461003) (lf 2214731785) (lf 2214731785)) (node (lf 3154468903) (lf 8634085116382599184408) (lf 3154468903) (lf 3154468903)) (node (lf 123709085573321) (lf 7896107283534492270646) (lf 123709085573321) (lf 123709085573321)) (node (lf 17249018041) (lf 8781370831999322030092) (lf 17249018041) (lf 17249018041))) (node (node (lf 1261056276323049480) (lf 117656804573242) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 12416622757) (lf 8855301932278463594524) (lf 12416622757) (lf 12416622757)) (node (lf 123710025162911) (lf 1035951066443415610) (lf 123710025162911) (lf 123710025162911)) (node (lf 3309861) (lf 7305766419586253045782) (lf 3309861) (lf 3309861))) (node (node (lf 87046200935750735069642768) (lf 1008923973335646294) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 34638576148527) (lf 1035922479140782124) (lf 34638576148527) (lf 34638576148527)) (node (lf 16040911015) (lf 8634085142770878251080) (lf 16040911015) (lf 16040911015)) (node (lf 3342673) (lf 828759099599880230) (lf 3342673) (lf 3342673)))) (node (node (node (lf 110511187435657) (lf 900803493189845003) (lf 110511187435657) (lf 110511187435657)) (node (lf 12416589961) (lf 819738700165857304) (lf 12416589961) (lf 12416589961)) (node (lf 1712329) (lf 963869282075770932) (lf 1712329) (lf 1712329)) (node (lf 16175194349) (lf 7305631303900850290696) (lf 16175194349) (lf 16175194349))) (node (node (lf 7674638256168252833928) (lf 98965106819124) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 35737416622125) (lf 7379472334386467536924) (lf 35737416622125) (lf 35737416622125)) (node (lf 52232775720983) (lf 8486466144289054965814) (lf 52232775720983) (lf 52232775720983)) (node (lf 17248821441) (lf 792710506137124876) (lf 17248821441) (lf 17248821441))) (node (node (lf 10671579283) (lf 900825487650652224) (lf 10671579283) (lf 10671579283)) (node (lf 100617327796375) (lf 8265105201110486532124) (lf 100617327796375) (lf 100617327796375)) (node (lf 123710025113761) (lf 8265042170506912530496) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522861) (lf 7453250302382673575962) (lf 3522861) (lf 3522861))) (node (node (lf 123708011454609) (lf 1053965465221333003) (lf 123708011454609) (lf 123708011454609)) (node (lf 35738356162593) (lf 8633977040986658373676) (lf 35738356162593) (lf 35738356162593)) (node (lf 16711983305) (lf 1080981565829988428) (lf 16711983305) (lf 16711983305)) (node (lf 3514795) (lf 936839987864404006) (lf 3514795) (lf 3514795)))) (node (node (node (lf 81000833945388945089052676) (lf 810733698323546119) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1053937981860438154) (lf 1116976278525132824) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1695823) (lf 8855446060660679245876) (lf 1695823) (lf 1695823)) (node (lf 811091) (lf 7305703361494888349704) (lf 811091) (lf 811091))) (node (node (lf 1482909) (lf 1080962874132037639) (lf 1482909) (lf 1482909)) (node (lf 12953460909) (lf 8412526031313100505116) (lf 12953460909) (lf 12953460909)) (node (lf 1108007568553853078) (lf 8855491097756464660534) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3293449) (lf 8781587004781436207116) (lf 3293449) (lf 3293449))) (node (node (lf 12684861581) (lf 1116998268757737483) (lf 12684861581) (lf 12684861581)) (node (lf 12416639129) (lf 8855473069064303984668) (lf 12416639129) (lf 12416639129)) (node (lf 15772459235) (lf 8634040102376557953088) (lf 15772459235) (lf 15772459235)) (node (lf 3359035) (lf 855785095008075808) (lf 3359035) (lf 3359035))) (node (node (lf 12013854883) (lf 1117019160485757030) (lf 12013854883) (lf 12013854883)) (node (lf 9445602264933595545776) (lf 9150593961442522431532) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 130307900334283) (lf 8486511197877514797142) (lf 130307900334283) (lf 130307900334283)) (node (lf 3309935) (lf 7674737344151785357360) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 999913478834339920) (lf 1204359)) (node (lf 125906229502117) (lf 9150287705672744402968) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630687883331) (lf 9150404814656219037748) (lf 56630687883331) (lf 56630687883331)) (node (lf 7584211051) (lf 9150666047623862812768) (lf 7584211051) (lf 7584211051))) (node (node (lf 1302663) (lf 1080949679992307723) (lf 1302663) (lf 1302663)) (node (lf 130303739076749) (lf 1026904284635693080) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040845519) (lf 1080963973643714614) (lf 16040845519) (lf 16040845519)) (node (lf 16712130775) (lf 936823495189987336) (lf 16712130775) (lf 16712130775))) (node (node (lf 7895918115861830975622) (lf 1035927978913873974) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12282388643) (lf 1008892084880883740) (lf 12282388643) (lf 12282388643)) (node (lf 191321466306588) (lf 123151745384506) (lf 191321466306588) (lf 191321466306588)) (node (lf 3195163) (lf 8191102048734865047574) (lf 3195163) (lf 3195163))) (node (node (lf 12819095703) (lf 123151745384459) (lf 12819095703) (lf 12819095703)) (node (lf 12685058221) (lf 8264961094718503436332) (lf 12685058221) (lf 12685058221)) (node (lf 1892455) (lf 1035937872303718472) (lf 1892455) (lf 1892455)) (node (lf 3408201) (lf 891813892295540772) (lf 3408201) (lf 3408201)))) (node (node (node (lf 581639) (lf 810731504870522904) (lf 999907975236354118) (lf 581639)) (node (lf 11208532105) (lf 7379508360984463310872) (lf 11208532105) (lf 11208532105)) (node (lf 1646665) (lf 8486367063997741006900) (lf 1646665) (lf 1646665)) (node (lf 131407411994799) (lf 828744803935240200) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 5436088337) (lf 1116987274916986924) (lf 5436088337) (lf 5436088337)) (node (lf 7449468967) (lf 8634103130781108699160) (lf 7449468967) (lf 7449468967)) (node (lf 123709085524113) (lf 8633977046484216512566) (lf 123709085524113) (lf 123709085524113)) (node (lf 1941693) (lf 7010510422517748121612) (lf 1941693) (lf 1941693))) (node (node (lf 88520954929289) (lf 123154631229498) (lf 88520954929289) (lf 88520954929289)) (node (lf 30239992635415) (lf 8265042150715703230492) (lf 30239992635415) (lf 30239992635415)) (node (lf 1843297) (lf 1035953265466703930) (lf 1843297) (lf 1843297)) (node (lf 3260711) (lf 891795195497594902) (lf 3260711) (lf 3260711))) (node (node (lf 123705863954589) (lf 1035945571099918422) (lf 123705863954589) (lf 123705863954589)) (node (lf 4228309039) (lf 864785691555921964) (lf 4228309039) (lf 4228309039)) (node (lf 135805726941383) (lf 8634103157169387765832) (lf 135805726941383) (lf 135805726941383)) (node (lf 3178841) (lf 909828290939273254) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1138699) (lf 1008889888475185176) (lf 1138699) (lf 1138699)) (node (lf 828759099600830600) (lf 8633895965198249279512) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 12175202411205714526218) (lf 1053941275965358132) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16175194321) (lf 8781370829800298774536) (lf 16175194321) (lf 16175194321))) (node (node (lf 5570224147) (lf 1008905279020367879) (lf 5570224147) (lf 5570224147)) (node (lf 62126769446957) (lf 8412490002516081475612) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232641372183) (lf 8412724203990356328502) (lf 52232641372183) (lf 52232641372183)) (node (lf 3219847) (lf 101164465717260) (lf 3219847) (lf 3219847))) (node (node (lf 2214830107) (lf 963875879145439243) (lf 2214830107) (lf 2214830107)) (node (lf 135801968320663) (lf 8855401011470265925660) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709957996704) (lf 8855337980866691924032) (lf 123709957996704) (lf 123709957996704)) (node (lf 3260721) (lf 909828290133966874) (lf 3260721) (lf 3260721))) (node (node (lf 8265006124671624773776) (lf 1117015861950873696) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 175926222913568) (lf 1008900880974053420) (lf 175926222913568) (lf 175926222913568)) (node (lf 2040049) (lf 1053965465221333068) (lf 2040049) (lf 2040049)) (node (lf 3457381) (lf 7305703380186586021930) (lf 3457381) (lf 3457381)))) (node (node (node (lf 85771571798154) (lf 85765799510027) (lf 85771571798154) (lf 85771571798154)) (node (lf 26941055131685) (lf 8265006119719660945432) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449747535) (lf 8855464075059188760628) (lf 7449747535) (lf 7449747535)) (node (lf 2023651) (lf 855785093397463048) (lf 2023651) (lf 2023651))) (node (node (lf 47830433718291) (lf 1116991671687872523) (lf 47830433718291) (lf 47830433718291)) (node (lf 132504104607917) (lf 9150395794262824747036) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526426882121) (lf 105558217064506) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244301) (lf 6272586621870053474326) (lf 3244301) (lf 3244301))) (node (node (lf 2214846487) (lf 963880277192015879) (lf 2214846487) (lf 2214846487)) (node (lf 136902151184565) (lf 9150666010240467468316) (lf 136902151184565) (lf 136902151184565)) (node (lf 15504007363) (lf 8486511185782886891584) (lf 15504007363) (lf 15504007363)) (node (lf 3522875) (lf 999900283084193824) (lf 3522875) (lf 3522875))) (node (node (lf 8338730055520019054755) (lf 1117021359777448042) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 9445602263833815416992) (lf 9150611975841031946284) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 131407411765419) (lf 8486529212276024311894) (lf 131407411765419) (lf 131407411765419)) (node (lf 3441009) (lf 936845485422542896) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 155653) (lf 3359091) (lf 104465953390654) (lf 155653)) (node (lf 10773348927599370608674) (lf 6641530511643681980440) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1859779) (lf 9150638997438796218412) (lf 1859779) (lf 1859779)) (node (lf 1062978719843958954) (lf 9150621006130030886998) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 385055) (lf 900805696441352220) (lf 385055) (lf 385055)) (node (lf 1351106279510458380) (lf 9150449835259330035736) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7449731143) (lf 8855491096656953032756) (lf 7449731143) (lf 7449731143)) (node (lf 991351) (lf 1071957875511640072) (lf 991351) (lf 991351))) (node (node (lf 84022336846697872777953286) (lf 864791188308672523) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8855301943827497320592) (lf 7896026204447548293148) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 66526963769369) (lf 1080969471201902650) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260687) (lf 828750302432985110) (lf 3260687) (lf 3260687))) (node (node (lf 6375596059) (lf 1008916274136809483) (lf 6375596059) (lf 6375596059)) (node (lf 136902151184537) (lf 7896017206044386557996) (lf 136902151184537) (lf 136902151184537)) (node (lf 1876069) (lf 8634103152771341254720) (lf 1876069) (lf 1876069)) (node (lf 3440961) (lf 891800693055733792) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335443) (lf 3441023) (lf 7674737351848366751806) (lf 1335443)) (node (lf 10847144907794593103878) (lf 774702703892070424) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217821735768159698950) (lf 1008905279020417076) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449960551) (lf 9150639028225121796196) (lf 7449960551) (lf 7449960551))) (node (node (lf 1695919) (lf 810742494416699403) (lf 1695919) (lf 1695919)) (node (lf 8707709974640019669132) (lf 8265105198911463276568) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62127843418185) (lf 8265006136212335362102) (lf 62127843418185) (lf 62127843418185)) (node (lf 1117028512710705334) (lf 828744804203675660) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 18143619768329) (lf 1116992771199516683) (lf 18143619768329) (lf 18143619768329)) (node (lf 20669964338) (lf 7379562406379015110684) (lf 20669964338) (lf 20669964338)) (node (lf 6376054863) (lf 136347495530554) (lf 6376054863) (lf 6376054863)) (node (lf 3211553) (lf 8781442895090918227990) (lf 3211553) (lf 3211553))) (node (node (lf 35736342749209) (lf 128649974611975) (lf 35736342749209) (lf 35736342749209)) (node (lf 35738356244535) (lf 9150404810258172526636) (lf 35738356244535) (lf 35738356244535)) (node (lf 13208400242012121219110) (lf 8412679177889687191624) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3162443) (lf 7674737337554715590692) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1122313) (lf 83566776221707) (lf 1122313) (lf 1122313)) (node (lf 1368201) (lf 8486313005409049673752) (lf 1368201) (lf 1368201)) (node (lf 1477229061658452038) (lf 7896107282434980642868) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 1080995317645164718) (lf 8191029983444245594120) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 14026940557) (lf 864790093561856052) (lf 14026940557) (lf 14026940557)) (node (lf 11745452199) (lf 9150620972045170425880) (lf 11745452199) (lf 11745452199)) (node (lf 1080978823360086160) (lf 1026920777310109750) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 210014640521278) (lf 7305676342096147333132) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 101715631349897) (lf 128649974464523) (lf 101715631349897) (lf 101715631349897)) (node (lf 101717107957911) (lf 9150485866255372320796) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332690018337) (lf 1080990361923141690) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244331) (lf 999881586957287446) (lf 3244331) (lf 3244331))) (node (node (lf 123705863938201) (lf 1117010363385823239) (lf 123705863938201) (lf 123705863938201)) (node (lf 864796144030826654) (lf 8855301941074556616748) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16712081639) (lf 8855491107652069310536) (lf 16712081639) (lf 16712081639)) (node (lf 3162463) (lf 7674701309857208188966) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1155211) (lf 1080947482513244184) (lf 1155211) (lf 1155211)) (node (lf 90068884478223274941366282) (lf 83567984459800) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15772278987) (lf 8486466143189543338036) (lf 15772278987) (lf 15772278987)) (node (lf 132507057660081) (lf 828753600028393480) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12013723795) (lf 1026919680415924276) (lf 12013723795) (lf 12013723795)) (node (lf 11216124835161333678096) (lf 6715425576528734748700) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 135804653068487) (lf 8486529194683838267446) (lf 135804653068487) (lf 135804653068487)) (node (lf 3514795) (lf 8191210129628363997196) (lf 3514795) (lf 3514795))) (node (node (lf 88521223397517) (lf 1035933476472012864) (lf 88521223397517) (lf 88521223397517)) (node (lf 9076653869361651826838) (lf 8855446047466539712540) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6913040483) (lf 1035933474257207360) (lf 6913040483) (lf 6913040483)) (node (lf 3473717) (lf 855768597501820954) (lf 3473717) (lf 3473717))) (node (node (lf 2885984291) (lf 1080989263955099748) (lf 2885984291) (lf 2885984291)) (node (lf 141300197744817) (lf 8265105209906579554348) (lf 141300197744817) (lf 141300197744817)) (node (lf 61030076604459) (lf 1117018059967332428) (lf 61030076604459) (lf 61030076604459)) (node (lf 3457383) (lf 891813893100847152) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 155659) (lf 3408249) (lf 936857586492899398) (lf 155659)) (node (lf 12148056227) (lf 7379400274593406222360) (lf 12148056227) (lf 12148056227)) (node (lf 1876163) (lf 7379517383576880857140) (lf 1876163) (lf 1876163)) (node (lf 15906726061) (lf 8634103170363527299168) (lf 15906726061) (lf 15906726061))) (node (node (lf 1187975) (lf 1008892084880637959) (lf 1187975) (lf 1187975)) (node (lf 103915728511147) (lf 8412616101106624823320) (lf 103915728511147) (lf 103915728511147)) (node (lf 14966989007) (lf 900819985864540214) (lf 14966989007) (lf 14966989007)) (node (lf 974951) (lf 8191210127429340741640) (lf 974951) (lf 974951))) (node (node (lf 100615582834835) (lf 100064618446902) (lf 100615582834835) (lf 100615582834835)) (node (lf 3557187619) (lf 8633895967397272535068) (lf 3557187619) (lf 3557187619)) (node (lf 1818826) (lf 1008916274136809530) (lf 1818826) (lf 1818826)) (node (lf 3211543) (lf 8191075027137100775446) (lf 3211543) (lf 3211543))) (node (node (lf 10805829787) (lf 1053952273028038728) (lf 10805829787) (lf 10805829787)) (node (lf 1414164371814629418) (lf 8855247897879028072492) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 195719848542244) (lf 8855473088855513284672) (lf 195719848542244) (lf 195719848542244)) (node (lf 3162439) (lf 999887084515426336) (lf 3162439) (lf 3162439)))) (node (node (node (lf 872488965) (lf 117656804573195) (lf 936853182003937342) (lf 872488965)) (node (lf 11745419427) (lf 8486276976612030644248) (lf 11745419427) (lf 11745419427)) (node (lf 118211393151171) (lf 1080962874132086836) (lf 118211393151171) (lf 118211393151171)) (node (lf 7449927759) (lf 9150666053121420951658) (lf 7449927759) (lf 7449927759))) (node (node (lf 2214731789) (lf 1008900880973791243) (lf 2214731789) (lf 2214731789)) (node (lf 3288719399) (lf 9150548914451132366872) (lf 3288719399) (lf 3288719399)) (node (lf 101553310987325458780586000) (lf 8855301946572114755638) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 206716307161176) (lf 7453178237092054122508) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1261056276323049494) (lf 109955995090955) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 12685058227) (lf 8412580074508629049372) (lf 12685058227) (lf 12685058227)) (node (lf 15101321423) (lf 1080981565829988410) (lf 15101321423) (lf 15101321423)) (node (lf 3178789) (lf 101165136805910) (lf 3178789) (lf 3178789))) (node (node (lf 35736342700049) (lf 131950724382796) (lf 35736342700049) (lf 35736342700049)) (node (lf 4362592311) (lf 963864884029112364) (lf 4362592311) (lf 4362592311)) (node (lf 15504007367) (lf 9150548940839411433544) (lf 15504007367) (lf 15504007367)) (node (lf 3178833) (lf 1071946878650351652) (lf 3178833) (lf 3178833)))) (node (node (node (lf 9740205138888510980100) (lf 864774695634010123) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416491657) (lf 819738698957897752) (lf 12416491657) (lf 12416491657)) (node (lf 1646791) (lf 8633977045384704884788) (lf 1646791) (lf 1646791)) (node (lf 202317723713616) (lf 6493974564656153624584) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 11879587985) (lf 900818890580885556) (lf 11879587985) (lf 11879587985)) (node (lf 16040452263) (lf 6641602571436743295004) (lf 16040452263) (lf 16040452263)) (node (lf 1761367) (lf 1116992771199696950) (lf 1761367) (lf 1761367)) (node (lf 17249018049) (lf 7305703363693911605260) (lf 17249018049) (lf 17249018049))) (node (node (lf 10404098780955983101962) (lf 136347495383051) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 135802102669479) (lf 1053928081825824796) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287299617) (lf 1117024657037197370) (lf 53332287299617) (lf 53332287299617)) (node (lf 3391789) (lf 828753601236353050) (lf 3391789) (lf 3391789))) (node (node (lf 106113677861009) (lf 1026943867054456843) (lf 106113677861009) (lf 106113677861009)) (node (lf 864796144030826654) (lf 8265042159511796252716) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1892553) (lf 1026938369496236108) (lf 1892553) (lf 1892553)) (node (lf 3318163) (lf 7674737338654227218470) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1155085) (lf 1116976278524854283) (lf 1155085) (lf 1155085)) (node (lf 129204361715875) (lf 1035911484024504344) (lf 129204361715875) (lf 129204361715875)) (node (lf 44535388921869) (lf 8412724202890844700724) (lf 44535388921869) (lf 44535388921869)) (node (lf 9445818464107209818288) (lf 8191102041038283653128) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1482899) (lf 1035926879670681652) (lf 1482899) (lf 1482899)) (node (lf 12953460911) (lf 810733699934355484) (lf 12953460911) (lf 12953460911)) (node (lf 122060220711062) (lf 8634112154473037873206) (lf 122060220711062) (lf 122060220711062)) (node (lf 3211529) (lf 8781541968785162420236) (lf 3211529) (lf 3211529))) (node (node (lf 103914386186381) (lf 1080969472745799744) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953526455) (lf 8855464061865049227292) (lf 12953526455) (lf 12953526455)) (node (lf 7181492323) (lf 8265105220901695832128) (lf 7181492323) (lf 7181492323)) (node (lf 3408183) (lf 747685504979615776) (lf 3408183) (lf 3408183))) (node (node (lf 12013838499) (lf 1117018061242564708) (lf 12013838499) (lf 12013838499)) (node (lf 141300197695649) (lf 8486511174787770613804) (lf 141300197695649) (lf 141300197695649)) (node (lf 1630361895557480490) (lf 1117021358502264908) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3457387) (lf 1071957878195994672) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 548883) (lf 3506553) (lf 936859785516154954) (lf 548883)) (node (lf 12148121765) (lf 8486204919017992585240) (lf 12148121765) (lf 12148121765)) (node (lf 56629748359235) (lf 8412535051706494795828) (lf 56629748359235) (lf 56629748359235)) (node (lf 1080994218402152620) (lf 8855473106447699329120) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1302667) (lf 1026906483658555403) (lf 1302667) (lf 1302667)) (node (lf 130303739125925) (lf 9150485864056349065240) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040714443) (lf 1026920777309962294) (lf 16040714443) (lf 16040714443)) (node (lf 7986798647) (lf 8191246156226359771144) (lf 7986798647) (lf 7986798647))) (node (node (lf 118209782145171) (lf 1008906381418037302) (lf 118209782145171) (lf 118209782145171)) (node (lf 12282405043) (lf 900805692213379100) (lf 12282405043) (lf 12282405043)) (node (lf 794701) (lf 1080973869248479290) (lf 794701) (lf 794701)) (node (lf 3408153) (lf 828753600967917590) (lf 3408153) (lf 3408153))) (node (node (lf 10671579287) (lf 117656804573260) (lf 10671579287) (lf 10671579287)) (node (lf 12953559221) (lf 7379517379178834346028) (lf 12953559221) (lf 12953559221)) (node (lf 1941733) (lf 963880277192048712) (lf 1941733) (lf 1941733)) (node (lf 3293511) (lf 7305676355290286866468) (lf 3293511) (lf 3293511)))) (node (node (node (lf 73735) (lf 702645113813434392) (lf 1071961172301512766) (lf 73735)) (node (lf 15503646887) (lf 6715425574329711493144) (lf 15503646887) (lf 15503646887)) (node (lf 8486466154191170060422) (lf 7896071253637961613364) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132507192090831) (lf 5903633718300100444168) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 3288473609) (lf 1116987273641295879) (lf 3288473609) (lf 3288473609)) (node (lf 4228243499) (lf 8855446045267516456984) (lf 4228243499) (lf 4228243499)) (node (lf 132505178595529) (lf 8265042165009354391606) (lf 132505178595529) (lf 132505178595529)) (node (lf 140754200477880) (lf 7305649320498383061004) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10805780631) (lf 117653516009483) (lf 10805780631) (lf 10805780631)) (node (lf 12685058213) (lf 9150449837458353291292) (lf 12685058213) (lf 12685058213)) (node (lf 14967038159) (lf 1053965465221333050) (lf 14967038159) (lf 14967038159)) (node (lf 3162407) (lf 855766398478565398) (lf 3162407) (lf 3162407))) (node (node (lf 87046201075363972919820304) (lf 1008923973604081750) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 4228341815) (lf 1053936877918699564) (lf 4228341815) (lf 4228341815)) (node (lf 16577781959) (lf 8855446071655795523656) (lf 16577781959) (lf 16577781959)) (node (lf 3359063) (lf 792724799788285990) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13490069641) (lf 900803497686532120) (lf 13490069641) (lf 13490069641)) (node (lf 1515697) (lf 7896026202248525037592) (lf 1515697) (lf 1515697)) (node (lf 14027399305) (lf 1008905279020564532) (lf 14027399305) (lf 14027399305)) (node (lf 132507192107217) (lf 7674566185375712411656) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1204243) (lf 98961147199499) (lf 1204243) (lf 1204243)) (node (lf 62125695688749) (lf 774704902915325980) (lf 62125695688749) (lf 62125695688749)) (node (lf 48934106488855) (lf 8634040096878999814198) (lf 48934106488855) (lf 48934106488855)) (node (lf 1157561459784024256) (lf 855785093665898508) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 711654513434574986) (lf 105562176585792) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 105015642742935) (lf 8412679153700431380508) (lf 105015642742935) (lf 105015642742935)) (node (lf 141302345490593) (lf 8412616123096857378880) (lf 141302345490593) (lf 141302345490593)) (node (lf 3178801) (lf 7674611231267590848538) (lf 3178801) (lf 3178801))) (node (node (lf 7084274890716363292816) (lf 1080987064931844192) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 175926223028272) (lf 8855337969871575646252) (lf 175926223028272) (lf 175926223028272)) (node (lf 2040037) (lf 1117010363385823308) (lf 2040037) (lf 2040037)) (node (lf 3375461) (lf 999890383050309670) (lf 3375461) (lf 3375461)))) (node (node (node (lf 81000834017446539126980612) (lf 810733703893778460) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1053936882281627786) (lf 7379562404179991855128) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5436465227) (lf 9150593965840568942644) (lf 5436465227) (lf 5436465227)) (node (lf 811059) (lf 7674638242969750470664) (lf 811059) (lf 811059))) (node (node (lf 98966516727954) (lf 1080962874132037643) (lf 98966516727954) (lf 98966516727954)) (node (lf 11879686289) (lf 8486313007608072929308) (lf 11879686289) (lf 11879686289)) (node (lf 53332287348809) (lf 9150639002936354357302) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326217) (lf 1071933684510818316) (lf 3326217) (lf 3326217))) (node (node (lf 846764701413228684) (lf 1116998270033264704) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 16711622839) (lf 9150620974244193681436) (lf 16711622839) (lf 16711622839)) (node (lf 15369789635) (lf 8855401031261475225664) (lf 15369789635) (lf 15369789635)) (node (lf 3391803) (lf 891813892027105312) (lf 3391803) (lf 3391803))) (node (node (lf 15235080355) (lf 1080992560946429963) (lf 15235080355) (lf 15235080355)) (node (lf 9445602264933595545760) (lf 8486529189186280128556) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 130307900137643) (lf 8634085150467459645526) (lf 130307900137643) (lf 130307900137643)) (node (lf 3342703) (lf 891809489148756016) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1597575) (lf 3416479) (lf 1071971072872398928) (lf 1597575)) (node (lf 1026919682631049378) (lf 6641602569237720039448) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 56630687948871) (lf 864790088797077556) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129856929871) (lf 8634112179761805312100) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1433735) (lf 1116978477548142599) (lf 1433735) (lf 1433735)) (node (lf 6936768500368374268044) (lf 1035911484024651800) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1712209) (lf 1116992771199549494) (lf 1712209) (lf 1712209)) (node (lf 16712130743) (lf 8191291192222633558024) (lf 16712130743) (lf 16712130743))) (node (node (lf 7896026202252887867526) (lf 1035927976698888203) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12282388627) (lf 1026906483658801180) (lf 12282388627) (lf 12282388627)) (node (lf 1826911) (lf 125351037075514) (lf 1826911) (lf 1826911)) (node (lf 3277083) (lf 8781397859094644441110) (lf 3277083) (lf 3277083))) (node (node (lf 14966579351) (lf 125353386082380) (lf 14966579351) (lf 14966579351)) (node (lf 12685058205) (lf 8412535047308448284716) (lf 12685058205) (lf 12685058205)) (node (lf 56631493189671) (lf 1053952271081635912) (lf 56631493189671) (lf 56631493189671)) (node (lf 3424585) (lf 936849888569327652) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1122439) (lf 810731499300257803) (lf 1071965570348023878) (lf 1122439)) (node (lf 1368229) (lf 810731500911099928) (lf 1368229) (lf 1368229)) (node (lf 48933703852103) (lf 8633941016587685855284) (lf 48933703852103) (lf 48933703852103)) (node (lf 1080995317913796814) (lf 7010438362724686807048) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 5436219409) (lf 819754097288069172) (lf 5436219409) (lf 5436219409)) (node (lf 7449600047) (lf 8855464059666025971736) (lf 7449600047) (lf 7449600047)) (node (lf 132505178546321) (lf 8855337975369133785142) (lf 132505178546321) (lf 132505178546321)) (node (lf 17181802684) (lf 747674509863337996) (lf 17181802684) (lf 17181802684))) (node (node (lf 101715631349911) (lf 125351036928011) (lf 101715631349911) (lf 101715631349911)) (node (lf 34638307581975) (lf 8412616103305648078876) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510338137) (lf 1053967664244621370) (lf 6510338137) (lf 6510338137)) (node (lf 3309863) (lf 8191246163922941165590) (lf 3309863) (lf 3309863))) (node (node (lf 106113677910169) (lf 1035945571368353878) (lf 106113677910169) (lf 106113677910169)) (node (lf 4228309023) (lf 7896071249239915102252) (lf 4228309023) (lf 4228309023)) (node (lf 9076870067985174806694) (lf 8855464086054305038408) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3227993) (lf 936849888703545382) (lf 3227993) (lf 3227993)))) (node (node (node (lf 106507) (lf 1008889888743620632) (lf 106507) (lf 106507)) (node (lf 1400875) (lf 8855256894083166552088) (lf 1400875) (lf 1400875)) (node (lf 99740291179273090748661770) (lf 1080962874132234292) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194289) (lf 7305649318299359805448) (lf 16175194289) (lf 16175194289))) (node (node (lf 1237139) (lf 1008905279020367883) (lf 1237139) (lf 1237139)) (node (lf 62125695672337) (lf 8486276978811053899804) (lf 62125695672337) (lf 62125695672337)) (node (lf 103367511432038939215151174) (lf 8486511180285328752694) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3318163) (lf 7305766414088694906892) (lf 3318163) (lf 3318163))) (node (node (lf 1946378253) (lf 1008911876090232839) (lf 1946378253) (lf 1946378253)) (node (lf 7010591510958326464662) (lf 9150548916650155622428) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 140752589668512) (lf 9150485886046581620800) (lf 140752589668512) (lf 140752589668512)) (node (lf 3309873) (lf 936849887898239002) (lf 3309873) (lf 3309873))) (node (node (lf 8265006124671624741008) (lf 1117015860944044043) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 106115691421873) (lf 1026915279751970860) (lf 106115691421873) (lf 106115691421873)) (node (lf 1974473) (lf 1080987063388209228) (lf 1974473) (lf 1974473)) (node (lf 3539301) (lf 936849888971980842) (lf 3539301) (lf 3539301)))) (node (node (node (lf 94567664820362) (lf 85771235573788) (lf 94567664820362) (lf 94567664820362)) (node (lf 26941055131661) (lf 8412580072309605793816) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302214727) (lf 9150611980239078457396) (lf 5302214727) (lf 5302214727)) (node (lf 2023603) (lf 891813890416492552) (lf 2023603) (lf 2023603))) (node (node (lf 30238650343447) (lf 1116991672963498036) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953460881) (lf 819740897981153308) (lf 12953460881) (lf 12953460881)) (node (lf 48934106505241) (lf 963875879145439290) (lf 48934106505241) (lf 48934106505241)) (node (lf 3326221) (lf 7010456384819777716246) (lf 3326221) (lf 3326221))) (node (node (lf 4228128799) (lf 963880280480464968) (lf 4228128799) (lf 4228128799)) (node (lf 12416622745) (lf 6715425585324827770924) (lf 12416622745) (lf 12416622745)) (node (lf 15504007331) (lf 8634085138372831739968) (lf 15504007331) (lf 15504007331)) (node (lf 3277119) (lf 7674701306558673305632) (lf 3277119) (lf 3277119))) (node (node (lf 1351717) (lf 1117024657037197319) (lf 1351717) (lf 1351717)) (node (lf 1597507) (lf 8634112148975479734316) (lf 1597507) (lf 1597507)) (node (lf 129207851638955) (lf 8855464093750886432854) (lf 129207851638955) (lf 129207851638955)) (node (lf 3457393) (lf 999895880608448560) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 286725) (lf 3391859) (lf 999903583229689918) (lf 286725)) (node (lf 10773348923200854310916) (lf 6715317487938654404632) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13624729795) (lf 9150666019036560490540) (lf 13624729795) (lf 13624729795)) (node (lf 1071985919098699946) (lf 9150639020528540401750) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 647199) (lf 85770967285788) (lf 647199) (lf 647199)) (node (lf 1351104630041640972) (lf 900803493458673688) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7449862223) (lf 9150639001836842729524) (lf 7449862223) (lf 7449862223)) (node (lf 8121147495) (lf 7305766411889671651336) (lf 8121147495) (lf 8121147495))) (node (node (lf 84023517438318590189256710) (lf 900819985864507399) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1466419) (lf 8264961085922410414108) (lf 1466419) (lf 1466419)) (node (lf 66526426767385) (lf 1116998268757737530) (lf 66526426767385) (lf 66526426767385)) (node (lf 3293455) (lf 7010483406417541988374) (lf 3293455) (lf 3293455))) (node (node (lf 4228112407) (lf 1008916277022687304) (lf 4228112407) (lf 4228112407)) (node (lf 16711622809) (lf 8264952087519248678956) (lf 16711622809) (lf 16711622809)) (node (lf 23891583074) (lf 8855464081656258527296) (lf 23891583074) (lf 23891583074)) (node (lf 3473729) (lf 8191246169420499304480) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1597587) (lf 3473791) (lf 891817185730150462) (lf 1597587)) (node (lf 10847144912192639614982) (lf 7895981166252251250712) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 118210990497987) (lf 1026919677798334516) (lf 118210990497987) (lf 118210990497987)) (node (lf 61030076833871) (lf 9150666049822886068324) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 7600842271574581133446) (lf 819749693805658123) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8707709976289488437388) (lf 8412679151501408124952) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62128917192781) (lf 8412580088802280210486) (lf 62128917192781) (lf 62128917192781)) (node (lf 2039929) (lf 675616915825278988) (lf 2039929) (lf 2039929))) (node (node (lf 48930482233367) (lf 105562176487482) (lf 48930482233367) (lf 48930482233367)) (node (lf 169328347856932) (lf 864776895462899740) (lf 169328347856932) (lf 169328347856932)) (node (lf 6376054815) (lf 1008923970718318650) (lf 6376054815) (lf 6376054815)) (node (lf 3244321) (lf 855785094336987158) (lf 3244321) (lf 3244321))) (node (node (lf 35736342732825) (lf 128649974611979) (lf 35736342732825) (lf 35736342732825)) (node (lf 4362592315) (lf 864785690750566444) (lf 4362592315) (lf 4362592315)) (node (lf 13208400238163494748198) (lf 8486466154184659615816) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3195211) (lf 891802892078989348) (lf 3195211) (lf 3195211)))) (node (node (node (lf 40133852209157) (lf 83572212318232) (lf 40133852209157) (lf 40133852209157)) (node (lf 12416589989) (lf 8633886957998994522136) (lf 12416589989) (lf 12416589989)) (node (lf 1477224663142154248) (lf 8265042163909842763828) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 1076488969238724782) (lf 8781325793804024987656) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10805715081) (lf 864790088797028363) (lf 10805715081) (lf 10805715081)) (node (lf 12819226795) (lf 8855491081263790243864) (lf 12819226795) (lf 12819226795)) (node (lf 1080987069898670224) (lf 1035927976699068470) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 210014103650366) (lf 7453250294686092181516) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 828750302635278472) (lf 131948912001035) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 105015777091735) (lf 1008892084881031196) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332689952801) (lf 1117019159478976570) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260715) (lf 1071939182068957206) (lf 3260715) (lf 3260715))) (node (node (lf 106113677893777) (lf 1117010364392734806) (lf 106113677893777) (lf 106113677893777)) (node (lf 105565935550638) (lf 9150449846254446313516) (lf 105565935550638) (lf 105565935550638)) (node (lf 1974503) (lf 9150639012831959007304) (lf 1974503) (lf 1974503)) (node (lf 3211615) (lf 855775194571587622) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1269899) (lf 1080947480969019403) (lf 1269899) (lf 1269899)) (node (lf 96218878664867) (lf 963853888912834584) (lf 96218878664867) (lf 96218878664867)) (node (lf 15772246211) (lf 8634040095779488186420) (lf 15772246211) (lf 15772246211)) (node (lf 17248952529) (lf 7305658325498614562824) (lf 17248952529) (lf 17248952529))) (node (node (lf 12013756563) (lf 1035926877187244039) (lf 12013756563) (lf 12013756563)) (node (lf 11879702701) (lf 810733698726395932) (lf 11879702701) (lf 11879702701)) (node (lf 122609976533143) (lf 8634103147273783115830) (lf 122609976533143) (lf 122609976533143)) (node (lf 3547567) (lf 8781505939988143390732) (lf 3547567) (lf 3547567))) (node (node (lf 103914654638235) (lf 1035933474257109003) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115288719541) (lf 9150593952646429409308) (lf 106115288719541) (lf 106115288719541)) (node (lf 7181475939) (lf 1053947873035124800) (lf 7181475939) (lf 7181475939)) (node (lf 3506485) (lf 891797394520850458) (lf 3506485) (lf 3506485))) (node (node (lf 2886000675) (lf 1080989262411497483) (lf 2886000675) (lf 2886000675)) (node (lf 141300197744801) (lf 8412679162496524402732) (lf 141300197744801) (lf 141300197744801)) (node (lf 1630363545429098570) (lf 1080990361923141708) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3359083) (lf 936849889374634032) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 286731) (lf 3424633) (lf 108863999901766) (lf 286731)) (node (lf 15369281699) (lf 7895909108658213191704) (lf 15369281699) (lf 15369281699)) (node (lf 1876169) (lf 819754093328646196) (lf 1876169) (lf 1876169)) (node (lf 16175177957) (lf 8855464099248444571744) (lf 16175177957) (lf 16175177957))) (node (node (lf 1302673) (lf 1008892084880637963) (lf 1302673) (lf 1302673)) (node (lf 130304007577771) (lf 8486403077401597247512) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040730831) (lf 100060658876470) (lf 16040730831) (lf 16040730831)) (node (lf 974935) (lf 8781505937789120135176) (lf 974935) (lf 974935))) (node (node (lf 100615985504407) (lf 963870384875814966) (lf 100615985504407) (lf 100615985504407)) (node (lf 3557187603) (lf 8855256896282189807644) (lf 3557187603) (lf 3557187603)) (node (lf 1818778) (lf 1026930672914726970) (lf 1818778) (lf 1818778)) (node (lf 3227927) (lf 8781370837496880168982) (lf 3227927) (lf 3227927))) (node (node (lf 10805829783) (lf 1080973870792310856) (lf 10805829783) (lf 10805829783)) (node (lf 1414164371814629402) (lf 9150395803058917769260) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 23891583012) (lf 9150620994035402981440) (lf 23891583012) (lf 23891583012)) (node (lf 3211591) (lf 1071944679627096096) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2483101701) (lf 123154362793995) (lf 8191291221909447508030) (lf 2483101701)) (node (lf 12282290339) (lf 8633850929201975492632) (lf 12282290339) (lf 12282290339)) (node (lf 127008023044291) (lf 1116991671687921716) (lf 127008023044291) (lf 127008023044291)) (node (lf 7449927727) (lf 7305541231908302716936) (lf 7449927727) (lf 7449927727))) (node (node (lf 3288473613) (lf 1026915279751708683) (lf 3288473613) (lf 3288473613)) (node (lf 4228259887) (lf 8412724187497681911832) (lf 4228259887) (lf 4228259887)) (node (lf 101553901350691461298487312) (lf 9150449851752004452406) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 25233924184) (lf 7453205258689818394636) (lf 25233924184) (lf 25233924184))) (node (node (lf 1261056275853262856) (lf 5100748811) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 12148170917) (lf 8486367050803601473564) (lf 12148170917) (lf 12148170917)) (node (lf 15101321375) (lf 1117010363385823290) (lf 15101321375) (lf 15101321375)) (node (lf 3195173) (lf 999900282413105174) (lf 3195173) (lf 3195173))) (node (node (lf 53330676293657) (lf 136348502523980) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362592303) (lf 1008900880973905964) (lf 4362592303) (lf 4362592303)) (node (lf 16577847527) (lf 8412724213885960978504) (lf 16577847527) (lf 16577847527)) (node (lf 3211601) (lf 828755801064947750) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9740205143287027277830) (lf 900803493189844999) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1515685) (lf 7084369463003828371480) (lf 1515685) (lf 1515685)) (node (lf 13490512009) (lf 8855337974269622157364) (lf 13490512009) (lf 13490512009)) (node (lf 202317723713584) (lf 828750301493461000) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 14027071633) (lf 900818886352863243) (lf 14027071633) (lf 14027071633)) (node (lf 16040583343) (lf 6715389547731715719196) (lf 16040583343) (lf 16040583343)) (node (lf 52232775721043) (lf 8265105215404137693238) (lf 52232775721043) (lf 52232775721043)) (node (lf 17248952545) (lf 7453277316283856453644) (lf 17248952545) (lf 17248952545))) (node (node (lf 10671595675) (lf 136348770959418) (lf 10671595675) (lf 10671595675)) (node (lf 105015642841255) (lf 1080949679992700956) (lf 105015642841255) (lf 105015642841255)) (node (lf 12986944728738332016672) (lf 900825483691229248) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3440941) (lf 828755800259641370) (lf 3440941) (lf 3440941))) (node (node (lf 123705863905425) (lf 1035951068658057312) (lf 123705863905425) (lf 123705863905425)) (node (lf 105015575691422) (lf 8412616112101741101100) (lf 105015575691422) (lf 105015575691422)) (node (lf 16712081637) (lf 1035945568885194828) (lf 16712081637) (lf 16712081637)) (node (lf 3342687) (lf 891803991590617126) (lf 3342687) (lf 3342687)))) (node (node (node (lf 42334217805837) (lf 1116976279800709144) (lf 42334217805837) (lf 42334217805837)) (node (lf 783720904639398026) (lf 1053925882802421784) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436448781) (lf 8486511179185817124916) (lf 5436448781) (lf 5436448781)) (node (lf 974947) (lf 8781397851398063046664) (lf 974947) (lf 974947))) (node (node (lf 1286297) (lf 1053941275965161479) (lf 1286297) (lf 1286297)) (node (lf 16174686383) (lf 7896017197248293535772) (lf 16174686383) (lf 16174686383)) (node (lf 135254830145686) (lf 8855473083357955145782) (lf 135254830145686) (lf 135254830145686)) (node (lf 3227913) (lf 936825694213242892) (lf 3227913) (lf 3227913))) (node (node (lf 10805813389) (lf 1080969471201902603) (lf 10805813389) (lf 10805813389)) (node (lf 106115288719513) (lf 9150611967044938924060) (lf 106115288719513) (lf 106115288719513)) (node (lf 6913024035) (lf 8412679173491640680512) (lf 6913024035) (lf 6913024035)) (node (lf 3424567) (lf 8191102054232423186464) (lf 3424567) (lf 3424567))) (node (node (lf 15235063971) (lf 1053968765702455398) (lf 15235063971) (lf 15235063971)) (node (lf 141300197630113) (lf 8634085127377715462188) (lf 141300197630113) (lf 141300197630113)) (node (lf 13355938164155175485482) (lf 1117024657037197388) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3539307) (lf 855780692129726512) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 548899) (lf 3539321) (lf 111063023157322) (lf 548899)) (node (lf 15369347237) (lf 8633778871607937433624) (lf 15369347237) (lf 15369347237)) (node (lf 56630151028807) (lf 8633895980591412068404) (lf 56630151028807) (lf 56630151028807)) (node (lf 1957999) (lf 9150621011627589025888) (lf 1957999) (lf 1957999))) (node (node (lf 1433739) (lf 1035913683047514123) (lf 1433739) (lf 1433739)) (node (lf 130303739125901) (lf 963853888912982040) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966972615) (lf 1035927976698921014) (lf 14966972615) (lf 14966972615)) (node (lf 7986667575) (lf 8781541966586139164680) (lf 7986667575) (lf 7986667575))) (node (node (lf 118209782210711) (lf 1026920777309929479) (lf 118209782210711) (lf 118209782210711)) (node (lf 12148170915) (lf 85767007715356) (lf 12148170915) (lf 12148170915)) (node (lf 794653) (lf 1117002666804314170) (lf 794653) (lf 794653)) (node (lf 3490073) (lf 7674593214670058078230) (lf 3490073) (lf 3490073))) (node (node (lf 12819095707) (lf 123151745384455) (lf 12819095707) (lf 12819095707)) (node (lf 12953559213) (lf 819749695282135084) (lf 12953559213) (lf 12953559213)) (node (lf 15906676901) (lf 1008916274136842312) (lf 15906676901) (lf 15906676901)) (node (lf 3342663) (lf 7305703376888051138596) (lf 3342663) (lf 3342663)))) (node (node (node (lf 188423) (lf 774702701744422923) (lf 936857580050448454) (lf 188423)) (node (lf 8486322024707295297670) (lf 810731499703140376) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466157489772093574) (lf 8265006135112823734324) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 132507192090799) (lf 6051207670890045292552) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5435957257) (lf 1116987274648551468) (lf 5435957257) (lf 5435957257)) (node (lf 7449468971) (lf 9150593950447406153752) (lf 7449468971) (lf 7449468971)) (node (lf 132506252353743) (lf 8412616117599299239990) (lf 132506252353743) (lf 132506252353743)) (node (lf 2105581) (lf 6272640659568023879692) (lf 2105581) (lf 2105581))) (node (node (lf 10268893321) (lf 123151745236999) (lf 10268893321) (lf 10268893321)) (node (lf 846777897163571364) (lf 900805692481929244) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14967038111) (lf 1080987063388209210) (lf 14967038111) (lf 14967038111)) (node (lf 3211559) (lf 8191210135125922136086) (lf 3211559) (lf 3211559))) (node (node (lf 87046201075363972919787536) (lf 1026938371845161046) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 4228341807) (lf 1116987273641410604) (lf 4228341807) (lf 4228341807)) (node (lf 15503777959) (lf 9150593976835685220424) (lf 15503777959) (lf 15503777959)) (node (lf 3408215) (lf 855785095410728998) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13490135177) (lf 83571944030232) (lf 13490135177) (lf 13490135177)) (node (lf 1450121) (lf 8264961083723387158552) (lf 1450121) (lf 1450121)) (node (lf 1646729) (lf 1026919677798481972) (lf 1646729) (lf 1646729)) (node (lf 132507192107185) (lf 720650713075810312) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1812127763) (lf 98965375254580) (lf 1812127763) (lf 1812127763)) (node (lf 62126769446959) (lf 7895981168451274506268) (lf 62126769446959) (lf 62126769446959)) (node (lf 52232641470535) (lf 8855401025763917086774) (lf 52232641470535) (lf 52232641470535)) (node (lf 3187075) (lf 909828289194442764) (lf 3187075) (lf 3187075))) (node (node (lf 1286173) (lf 105558217064459) (lf 1286173) (lf 1286173)) (node (lf 135802505322663) (lf 8486466129995403804700) (lf 135802505322663) (lf 135802505322663)) (node (lf 141302345375905) (lf 8486403099391829803072) (lf 141302345375905) (lf 141302345375905)) (node (lf 3211569) (lf 828759098794573850) (lf 3211569) (lf 3211569))) (node (node (lf 8264866511433774596240) (lf 1080987063388209163) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 175926223028256) (lf 9150485875051465343020) (lf 175926223028256) (lf 175926223028256)) (node (lf 1876169) (lf 1026943867054456908) (lf 1876169) (lf 1876169)) (node (lf 3391845) (lf 1071947978161979430) (lf 3391845) (lf 3391845)))) (node (node (node (lf 95118293082253) (lf 810733698323546123) (lf 95118293082253) (lf 95118293082253)) (node (lf 1053937981793255562) (lf 864774696439644184) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5436465223) (lf 8486529193584326639668) (lf 5436465223) (lf 5436465223)) (node (lf 679987) (lf 792708307113869320) (lf 679987) (lf 679987))) (node (node (lf 1237015) (lf 1080962875944468532) (lf 1237015) (lf 1237015)) (node (lf 16174686381) (lf 8633886960198017777692) (lf 16174686381) (lf 16174686381)) (node (lf 66526963769431) (lf 9150666024534118629430) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178765) (lf 8781650055176219508748) (lf 3178765) (lf 3178765))) (node (node (lf 1302559) (lf 109960223096904) (lf 1302559) (lf 1302559)) (node (lf 136901614297241) (lf 8855491083462813499420) (lf 136901614297241) (lf 136901614297241)) (node (lf 15369789603) (lf 9150548936441364922432) (lf 15369789603) (lf 15369789603)) (node (lf 3440955) (lf 936849888300892192) (lf 3440955) (lf 3440955))) (node (node (lf 12013887651) (lf 1117021359509012586) (lf 12013887651) (lf 12013887651)) (node (lf 9445602264933595480224) (lf 8634103141776224976940) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 131407411962059) (lf 8855446079352376918102) (lf 131407411962059) (lf 131407411962059)) (node (lf 3375473) (lf 8191246178216592326704) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1204363) (lf 3359103) (lf 122058139484248) (lf 1204363)) (node (lf 1368103) (lf 6715389545532692463640) (lf 1368103) (lf 1368103)) (node (lf 98530627489893313900199942) (lf 900818886352912436) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584211047) (lf 8855473108646722584676) (lf 7584211047) (lf 7584211047))) (node (node (lf 1695879) (lf 1116978478555529244) (lf 1695879) (lf 1695879)) (node (lf 8707709976289488486564) (lf 1053925882802569240) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62127843434573) (lf 7379562420672666271798) (lf 62127843434573) (lf 62127843434573)) (node (lf 16577781975) (lf 999873890375893000) (lf 16577781975) (lf 16577781975))) (node (node (lf 7896026205551489900678) (lf 1080963973643681803) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 819754100241744018) (lf 1035913683047759900) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 6510338135) (lf 126450682921018) (lf 6510338135) (lf 6510338135)) (node (lf 3326235) (lf 828759098526138390) (lf 3326235) (lf 3326235))) (node (node (lf 14966841503) (lf 125351037075467) (lf 14966841503) (lf 14966841503)) (node (lf 12684992669) (lf 8486322023603420708908) (lf 12684992669) (lf 12684992669)) (node (lf 61029808136231) (lf 1080973869248512072) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457353) (lf 101166076330020) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1237127) (lf 810731505138958360) (lf 999913472794493008) (lf 1237127)) (node (lf 11879637129) (lf 7896017195049270280216) (lf 11879637129) (lf 11879637129)) (node (lf 44535120453641) (lf 8855301945472603127860) (lf 44535120453641) (lf 44535120453641)) (node (lf 1080995317913796782) (lf 7305586267904576503816) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 9731940489) (lf 819754091852234763) (lf 9731940489) (lf 9731940489)) (node (lf 11879702699) (lf 9150611964845915668504) (lf 11879702699) (lf 11879702699)) (node (lf 132506252353681) (lf 9150485880549023481910) (lf 132506252353681) (lf 132506252353681)) (node (lf 7449862207) (lf 8191102043237306908684) (lf 7449862207) (lf 7449862207))) (node (node (lf 10805780617) (lf 125353654517818) (lf 10805780617) (lf 10805780617)) (node (lf 11437512784544503578662) (lf 8486403079600620503068) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510338129) (lf 1080989262411497530) (lf 6510338129) (lf 6510338129)) (node (lf 3326247) (lf 8781541974282720559126) (lf 3326247) (lf 3326247))) (node (node (lf 123705863954585) (lf 1053959967663112203) (lf 123705863954585) (lf 123705863954585)) (node (lf 96111964126363120197550110) (lf 8265006130714777223212) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 16175128805) (lf 9150611991234194735176) (lf 16175128805) (lf 16175128805)) (node (lf 3277145) (lf 101166210547750) (lf 3277145) (lf 3277145)))) (node (node (node (lf 221195) (lf 1026904286984699928) (lf 221195) (lf 221195)) (node (lf 58827831877675) (lf 9150404799263056248856) (lf 58827831877675) (lf 58827831877675)) (node (lf 12175328513094859710474) (lf 1116991671688069172) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 141303419363537) (lf 7674584199774221926408) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1269907) (lf 1008905281906409524) (lf 1269907) (lf 1269907)) (node (lf 62126769446929) (lf 8633850931400998748188) (lf 62126769446929) (lf 62126769446929)) (node (lf 103367511405016791359471638) (lf 8634085132875273601078) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3350935) (lf 7453340366678639755276) (lf 3350935) (lf 3350935))) (node (node (lf 2214830093) (lf 1008911876090232843) (lf 2214830093) (lf 2214830093)) (node (lf 9076653869361651925158) (lf 8412724189696705167388) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1153045214564843680) (lf 963875879145537600) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3375413) (lf 101165405241370) (lf 3375413) (lf 3375413))) (node (node (lf 8265006124671490523280) (lf 1117015862219309152) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 106115691421857) (lf 1035922479140929580) (lf 106115691421857) (lf 106115691421857)) (node (lf 2040009) (lf 1117015860944044108) (lf 2040009) (lf 2040009)) (node (lf 3359079) (lf 101166478983210) (lf 3359079) (lf 3359079)))) (node (node (node (lf 94568470126730) (lf 864776899422322716) (lf 94568470126730) (lf 94568470126730)) (node (lf 24741897609229) (lf 8486367048604578218008) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989323) (lf 8634112153373526245428) (lf 6375989323) (lf 6375989323)) (node (lf 1859763) (lf 936849886690279432) (lf 1859763) (lf 1859763))) (node (node (lf 47830836387863) (lf 100064618299446) (lf 47830836387863) (lf 47830836387863)) (node (lf 16174817457) (lf 7084369465202851627036) (lf 16174817457) (lf 16174817457)) (node (lf 66526426882073) (lf 1008911876090232890) (lf 66526426882073) (lf 66526426882073)) (node (lf 3162383) (lf 6051252714582900473878) (lf 3162383) (lf 3162383))) (node (node (lf 6375612447) (lf 963880277192015883) (lf 6375612447) (lf 6375612447)) (node (lf 16711622837) (lf 810742494819418156) (lf 16711622837) (lf 16711622837)) (node (lf 15772442819) (lf 8855446067257749012544) (lf 15772442819) (lf 15772442819)) (node (lf 3350935) (lf 855771896036704288) (lf 3350935) (lf 3350935))) (node (node (lf 29140078338053) (lf 1117024658043895920) (lf 29140078338053) (lf 29140078338053)) (node (lf 5033746499) (lf 8855473077860397006892) (lf 5033746499) (lf 5033746499)) (node (lf 1071986469458690250) (lf 9150611998930776129622) (lf 1071986469458690250) (lf 1071986469458690250)) (node (lf 3482023) (lf 1071953475720118320) (lf 3482023) (lf 3482023)))))))
set_option maxRecDepth 524288 in
private def p38208 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfc61fc86b907e11c6640c8718a1eb43d412f911aa36301740578281006201c28d7c0df005546b60c780a6a1df10ac278506380d2418a044c0890c9643ba8d5c281015e43ca112c039044946a609d85cd00b11c163828088a34f02fc89251a581a22c4e24680a695fb2bf41d68b12a3470bb405351a185de029a8cfc78d0dd5464e01a9192a33b114c26248078b46201c3f0470181121e9c3805129a25202223d3c81b0f4d1c3e044870f020d466e1aa83cea33334843128d1e809f013c8cbd14f036d004e19e8012a32b00b403a519385ca425487a518f88ea00d41ff918ea32300d48c7c43f08412ffe5ff80708e131c2404446ff81121bfc40c86eb0099463601a8125020d41d62a39074a3171bbc3d851898dfe0222877d0ef05c9461e87c8224900f20744038678a26b00d489a51858166460e01a804ea26b00bc0245105824a02cc15680128e7b0f4c17247138a8e12c2009c0350e261f3439e82230026001c8824713806a1bcc3899134a25344a4114477d8fe21df2885c089221606da888c0190112444436c47498f9a1d228c0c1eb05451e5e3bf879697ff2ffc044517f8e02022283ac089096241d437f517da1820f6a0d8d14f036145ee37786faa2f30b041e5426380c2098a8bbc3a707a945d60c4818721ba0e3c8b9c8230eeb20743ba5171832e0b2c1e5516f8f661dfc37e407980ca030c14c8078a2db07442b050c1901e1e1236ec6dd0f651dce8608772901f204440747078e0e02228b5c30b0649431e8638772a2d308e41af5167a1aa0c8a8b2c68f0a3e1b128b1c30b064545860cb83cea2bf1a14355515da2420fea8adc311076a0e3a890c0c12241207e410881f21b94566185838f0ee6208440586aaa2af123c0535155811e025403c5153807e066c1a38118a2970c2c8a5515184ca022488887428e8320643a0473990121ce28a7c7270ddf2024377514d806e0224387810aa2970c8c85c838ea29320843b9514781460f3a8a2d0d50d55450e3a1913105c54506185913fa1ae1aaa37cc81b0df143c687882e28dd31ba440f86c4a27b415c3ea513780c200e40f3913704ca1cdc89dc81b0e8544a68948738a24f072c1fd407d80ca031403e4bff8dfe206437b473580ca01e236fc61b17fd1b7604486df0e111b5e39a873d0dae1b743758795224d1c0e3818088a24f449c026479190121e4289cc73d0f9a1e5289bc1e7044944d60248005020944ce03882e10df244c640d8756a25f01ac896c489014d44ae044870f8e1e44a640487028ebb1b743ae512780121082892c06500f9448e3128b8aa24301940b780788e17206438546db806e1b6a88fc037005e02cc09290ed8092022487686ea8e3b1fc438e511d8896104288dd09505c14466032807aa203440439a51178302041288ac2cb06c5444e40c87348e37206c38d478d90321e32888c81b0e01443e16083e30795443639181b2a21743b43915109879e0b041fd46db81ae022438086db0e360532883c0dd02311c4638887f10e754416082804922071c2c880c8190dd543de03490f6a1ff1b7439e50fd8396157a87dc8230fd320743f450f98e7a022436e8706a1ef0b1c13950f583ce088a879c2e121e30224877c75521db206437f50eb811e43a604883ce8ffb209c32786e38dc61ff2873c68521a61b0a82dc21921391dc6342905a8793125c2ac43c7879202841e346e78dce1dc285cd0b90ee507ce0f981f50d01439620985630b79438e86290d3a1a6207a870c051028d437e0898362a1bb1a1436250b3a1661dca86dc30b21b31ab486bc32521ab20343b0c81d0ec11b8640786e10f0a0f52869c6e910161ab2868c2d107a9433e0cf83cb014a14e2866c69d0d9a0dc435a50cb8d0a1ab2864d0850055431e3748780a18b1a4436250c3835e0f5a860c6e90f020f5a85fc3d7068242f63c0876b90421daa3b1c76307ae1b843c250bb903e42e6410875ea16f0c2419250398c3e106481c50b582020d0238bc6cd07061ad2372c6e50e2d42ce410880aa16312fc2b050af83961582856c6e10ede0d023dac8210f6942ae390830390221d8a178c30305e2029a854c6530d79429e01280270b054296163826ea1471b0432684cb903e20843fb44c18982024c26550a18d220eb419f429183d60a44137509f865e038407a509d86f2426e1ca8336a13304d484bc0dd01e9425639a88190ea9424e1cb86bca123024c05181d6a11f00f4063813f00b142360048005000211dc21e84d5083e041c3c9908b8fe21c42844c043092216d621985ad0b6a1a02843c099013e00aa842c1ed03de1a02841c69f09da010c2488432a103010c2488430a0ff126c053507d818e063c09d81d68f8b20643e241df811a026c0ed41d983be023c0ec507b891a132283cc0a103b541de1f580cd060941d640c87aca0e70b0c32250718aae1af2837c5510d7941b627784ed0d3e41ae2458043089610042195069807a032c22a8058a0cf0e7c35e506587321af2831c2c904e541860f8826ea0bf1aac2c4905d901a1f5e40e87d6896712cc25d80a6a0b71aac36190599016415e410881ea0ab1a2427f86aca0a71b2c1bb86b4a0a31a2c356504f85b61942826c311074a0e32825c1f1058a08da824c4f50946410a823d04719661404667504789ee13ec65a428385b60a0a822c4a50956377a821c4190889) (ReplayFast.packedGroup 6 0x48c42f4529b8c9e4a663718812a52f48fc8285221a442107a94ac04309d94a4e2f29142a52300b423680729f630ac47d8414b8302035c0a5445f89021794058846d00e61bdc3c5845ea51f01a416380a6a51b0064376470f806e1c3a945c57b25131a84340528781260244321474385560b843a18262a50b0aac0f2827b04c94a0e0ca80e302414a0624b8436a4cf1244933512b82f644ac084527f832e0b1c1e2436b8d3a0dac35a527d86061e12871c3b521c549ee93d83faa4cb0744932527b8582158293cc5a524ef1dfc3ea527585e60fea939c215066d49c636686bca4df037c0aa526d8c361b0a148c2c9052149ae30486bca4d303142635267880e10ca932c5610aba0fec16083f4a4c7161c3e987eaa4c31b2435e525f8e9a1fe292ec7690645496e0d0855ca4b319d42c35257874e0e4292ac6a306c1494e369855893a31b3c35e49a38d9e12e42b049438a3a1b0248ec309075a0d02475c3950d79225e44b80f311d6268c28a89d112862474928c777060645aa927c51d0a1d17ae30d85ea92cf15cc2ff491d80be01841c9915b07220c2c48e83a3074e23ac4b38367073a1b4c926c1cb07e9492e351811309dd492636882ff07f5491e16383caa48b1b4435e5243a4860c922bac5770aea00aa921c6710d59490691e855ea47f43041eb523d839206ec0534897912e14644d1523b85b60a1291cc7510ef148de3a98286a46b0c2c1c9427183d609c2919c06300c248aa918c80f0fd548be17983f2a45b203c356522b8ace17b28b0c2c722c11e5601c87950f2243fc381800f044948a603280c1014d489e06291188f1f1be43c74ed1816e02ac05a8ed0884310848cf804ca44b064c0678b12a44715e42ff5221a33e012a90fc5350a1948760ca80e302a91c9603887250365486e0738154a43304e408c52178a56143290ac0df031a058c0aa51e38802139c8ef51b98c16478a8a1c27b03ca450a2ddc581237116e62dc85bb0d01484e2c18680a4230e7419b520f86e60f128fdc3ef07d61af28e0c16f23f51df63be91c0a41b078c89a91010445482e18a8336a4131134219520788f21e92902c03f0336029a901c55303b9480609c80f4a3ff067408c51fd83220f128fdc13503a946b601f91aca3f319ac33286bca3ef15942c651f5815600b402451f3814a130a160c2c1033e469283fc19f20fd47c6322864323df15e430251ed8a9a12b28f5c635014d47a606e81208e4b1be439251e78936470a8f2c35906a21a0283fc2cf20fd478e2b98604a3c31824302514f888615348c1914f0365477e24b8430a3bb0c2c1c651db891610c28ecc3230ec21e0c1ea51d78a9a06ca8eac48b0985199e33386630d79474e048808f079547460148410a21b1e9488651cf804a08728e6c3390789472e842821ca3931bbc02651c7893247162008432a3870b3c32251ab8c1a0a7a150c0dd02310a7615086bb0539450e155914304c946a616783caa32b1eb42565193880210428c8c60d0545463606781d6a3131e241eb5187880a1a028bac1850f49456616783cca2731dac3af5137855a4226057803105024222899c0cf098544a608d83658d460d7a1aec35d0cfa0d9288fc229220b44e421043bf8efa0efa87ac03921e91b6e0c286da809f00d4027508980ba44ca841c05d2355208601c9186903b00e4894481b8d1645622dac0430b6920661569192902306048ba46d780761b5a404c17b223d201684184ee8fff101c84447f5807e46a2389c4790e251cf6157873c8fe705ec8c647f182f644123f6c47723211f9e02e91948fc70acc89b404d806a0132024c0350091012e01a804a8297017c0a542238072088a03ac05d00e909960308264829b017c0a6442180761082038c05d00e11176031845c883f00ec20f442580761092211c03b0845089e01c8226845700e41154229807208a2085c0370215041e01b8106821300dc0844105806e041222dc06308b5117e031845e80e70174039446180c611823ecc8110fc51ee640887b88f3b20443ce476f90221dba3e9c8110fb11ea640e87a88e9b20743a647bd90121ef2398c8090e611e9640c91888f1720643d247898f161e223bdc78b0ef51da63c587688ea71e2c3a947d18fa61f423d0c7d30f411f963ff87ec8fbf1ffc3f2479f8ffe1e7a3edc7ff0fb519e641086788f9f20843f3477f90421f7a36cc77f0db11f363bf87f48f971dfc3e747b38efe1eca3e1c7cd0fe51cce3e687328f831fc43e547bf8fe21efa394c7f10e51006640d80188e5f206c3974679900a19e228dc7c10a351b663e1851a80331b6400c41b1816600d40d851c18716060c15a83bea22f035c01b9116a37f1a6c35a50a580d24292148c069052101fe032807e88d301ac2344237808208da13bc06904ed09be034826e84e301a4138427380d209ca830c06920c109d603482748867010c2194119807e046208fc03f023d048601f812080b300f402c411d807e047208dc03f023505560338154886b010c21a4437808610da218c043086142062039080a097010482551bd82de01ea8ddc12b036506c60d88048a20f063c01f8135220d013e2a68443009d46e62bf802aa36f1b5435e51b5850e1d943a8c7ff0ea146ce1cb829ea2630abc05c83d305c11d0e8988742a23702fc88c407b80ca030403d4439808610e21fcc0cf0989)) (q (ReplayFast.packedGroup 6 0x8960208fd3007e3d0415687f1044a0ce48ac53b3a5f611049d389a908763c3404f808d00824ecc2648fd3049e3eac01781e304aa3fec05a82ad276a21ac024920d07020dcc3759159222608929dac0411fa60ab401f8f410136023409181251f12075c0ee815702de0f448448eeea7674bec4d48f0d0b8e27cc20c93b3138e17444f4856526ce1a0c360933510454ece220843b013e0234020859f09863f4a97dcf0d25f64ec6280850310d603bc9b9c517113d4bee9d389a908763c3404f808d008640dc26492fb0cd240f47fa93b127663e140a093730ccd4ece02180411f9e02d415d803f1e76027404d812502f61fc4435801306720e041e29026a7631abc9d7c8130f3e11129d6c69f26cd4ea63b08328a1db00b487653a7935210ec04f808d2752010c4d4843b013e023422093a6a7573cb40928f78a753130c80c53a7898640324d4c4a3095610ec00e89a9274b174420853a38cee19c426e53a18d0a1b02895c33d057244aa9cfc3e103b94e760f1935ca737007430784108e031c0422d5399874e43729cbc09f003a4e329cac3ff08b54ace0c092b2a72715942c352eba5d61aba9c8c2010b1d4e3e2ca8410a71b1824234538b8ec645aa210c017000e1082888c39705f60fea07cc0fd01f244423c7c78f00e54e2630986bca70f010c01e8e9f087e40ea42dc85b095621928ecc30923b14e160218041007a10f42218e66a7074b942c35381a4ba47da9bbc043007a3a842cf8e92a2b3026c021803f1e8240dc19e859f205a45648204f0da6ee3c329bfc09f0136010c01f84f10a714de6020803f007a39ac78c81251ed94db69b693791366140c4be537989f213f44c1536d90b6214427a8858a6cf010c01f84f09e1b4de41c180411e1a3f5401f8f4526da39149bc809d013602349bf81dd1f1a04941ba8841067a0f348194f0da6da4de49c09383070e391401f80431e7a110404d808d03ba3c342ef9366a7070e0c9bc5381a6f20e0c9b684d51c8a04a49bc937f06ea010c04d80411fa20274420833d079a40a29bfc38726f13916021803f007a3a7c72284d51d294db601f804309da4de404e809b007a26cc9bf93811d3e0dc44ac938310b20ddc1e6936d121d4e0e04d808d007a048c0d781dd1cb10dc601f803d1c8a0e141b88859121e049c9b683e11cb14e069bc8383007e010c27689b326f2027404d895927024e0c42c8377079a243c1d68f36a707026c046803f024606bc0ee8f0ca70300fc02184ed12b24de44d9809b011a0e1c0ee8859035e04a47c6537f807e010c276809d0136010401e8fd51cda3c6c0948859070a0ddc4ac83cd121e0eb47e45379807a4ddc741937726f14df6346937b8c3e428a9bcc03f008613b480f90111e5e110426a85df12f94dde04f809b008600fc29c869b09e108ae74081271c75042e115871102154dd60928f7aa6e7026c046937183ba0e640eb536f813e0234261536d807e00f4722833d1d19408e808859f20454dae1ea93698f1220a29b3c98310a206bc4a95365808600fc01e8f291cfa04947ba5363808200fc18a8362a6c300fc01e8f2b1cfe04947bb52fb813e023497d535f8de21e4c21f841f0012012a9aec2ad10411b5e36b8224a17f06040c190bea6b742f41eb535983c64d5e15d8224a39312b48e487b0a6ab02fc02c5353a10e10ca24cc4990865466e165919aa6a300dc0c48706a69f1024340534d811a022c9a5c40300554d2609a811aa68f0acc115534582d249ba3e1c7c30c614d0e0d79341a47e1aba99fc16b24dd4cf634085f7892a17dc2048468a6771f3c3af533982920e3a99bc80d266b1f5c2c353338d0e1aa2998c6a30d01424e3699092a65f1a74996c3750d694cae33a8326a653159c2c353278d4613ba992d3250fb61624337867522ce1aaa992c76510260c9c33886aaa647154c90a850ea64344940ba42918ae646e414885fea63f1a8c275531d86061f4c98dd25906494c6630d92638ace498c2f353178c3215b42f35315875a0f5a8f7c06b00d247ba989c3f326230b44327530f8fa61fea986c5672617162492ed25d0fb94c263b08326a60f0194034861304360a92982c21505394c0e1408ec0a603129432652ff8a3a4bf603580670a214bee32d84c8a5f307441fd52f780ae051a97ad0570d854bce30786bca5e3185c30352ef8c0a181c3048644a5db185c36152eb901a4ba63b0916aa5cf458c2c492e58fb61d92968c39700ca01a417d92d0a5b30e64032806725b143be34f90eea5c71d8419247c38f861c1a970c01f01e94b7e1819162a5bb0ed43b852db901a1d848b152d9839605d296bc69721694b561c0837901e916ae2d58680a5970e6c96552d38dc61932968c61105454b3e12f83930bd24b363f28778a597085415252c98d164b22856d0ad10494b261a086ad0dce205a7b2cf651efe056477147e7805a012c8bd87e6a58f1a2c1888325258b44e41a052c380ca019c0ba5275872e49d2960c06b00ce144a95fc69b0d9a1ad295ec11309de13c495dc49724114ae60fb81f90d014ade03082ab0e0d4ad603e839f223148262009208a567035c387447f80c611fc3d252b18572062c38152af83c6080a956c12902114aae34686c2a553064405352a7819a064c05352a583d609ba951c81f10154a862c7929fa0ba1aaa94ac03f252916362b3858ca53b) (q (ReplayFast.packedGroup 6 0x1b3c9db435b80d600fc1ad835303e61a04204802a8c7f03741a292188c7b18f4052863ea1a715948fb861f24f140fe39787369fef115c02c4ff38d0e3a462b28bffa66e1aaa418c09b011a05040b181d6905f167c9ab47318df61cc4103482da1a61b02131c2630e924ada404c28103c60ab4844880907a21bec3988739255e088c19083390711202614080708b3b0b6c1ed41a383460b822a8c33d0fe112be1408074882b1b74257437183c6088a024c25f2099011e30f85a28033187c1d692aa8027004c28e9295008200fc01e8551274a20c400c80490906011c73b8e9b1c8639ac05e82ad09b620b412793511cc243fc0f1822306720cf474583710b3a15621b8c09b011a0dc40a0939e808f012428e9295087600f421e84d1008e4db44d981411fe5011e94a80468093010c01e851d252a00fc7488e931c7e150c26989b3008f15642ad86b30282271c2838858803320c428e9295008600fc00c804708863ce409484d310b20e1c0a089c70ab614044d9404780864e1428e803f206e3fd479d80b708f20ab40c4824f274e00bc02393b31f0a151c4178808808f026c0468043006615642ad86d3028207540ab816f1dd201741408bfe803320c428e9295008200fc2418441087e3f4c7a08ffb049e062426d80b500923eac4168123008e078c9da935d0ab2105435980188b3b027404d86d30799012624180330312136c41680b5055a1e9438786eb000a01222a8c0130aa2167412a88309fe7151472a459d8d72147421d809f011a19a426493230ab91546009851d252a10ec04f808d008600fc01e825510623fcc73e8e3b1d0247e4264855120e2051c2ce8e4e9fe720c428e92950876027c0468043007e00f433484c91fe6403c79484d3025221642a89071028d3fce418851d252a10ec01f803d08823cb426d855120e2051c9d588589063010c9df883108823f4621f90189063403c415c44320190dc628e9295007e00f472b8e9b1c86151c26d89b28363006c1cd839f01e9004e1b8882b088210fc0d8801310624e9480c93c10ac13cf60f388209c8308041948833a5ca163a418c01310611e4e04f808d0f2520c621d801d271d20ae0d88371002610ec021801d274a20ac22193c3201920ae021843b003a4f0c8074551813e02349cd84c4810f1a8c95e40138086004c41580871062154412a8ff69063010c12a8ff308863fd2415c43f088220ac2a89159203120ae80f82551ff9004e367843b013e02340208013087e11044158831098a40fa418c6d3013a026c01f85550aa23e247a087f106720cf41e6902c90573f542a88fd28027010c020808700263f442a89384810f403c80884430aa24032009c087055a20c405a80430026093c7d340138252110c4158187002520ae36586d3013a026c02190f9079a4f1c1b9886a810f0ab441880b50d961b4c04e809b0086021c41593870252110c9068339067a0f3487c482b83c60ab405a87f110562024419915f20b24312418c043007e3cec79e84430aa23ce2043c2ad016a1b2c36786d3010e20c48e6912b1c814736369809d0136010c90793870252004c90691cd21f14e1e81d85551f09483e021803f1e12155479e512b855a02d4369809d0136010c01f83d321f20f3419c87f1241a04ac79d50f9a04a15448144e4192da25c48af86850c42416436048318d961b3c369804308864e1c23d84a10aaa25b44ff8f8507a61dc21b8c1b10876010c01f803d06e24e949df88311d264e147488e3f049e39740f193c50da61b3c365855504aa394c739812701764f2472083d3105612844b64e41807a010c04e809b241e3a1a418d3bf007a0dc421d801d1c823a6c23b824f1cc24f0c020803d1cd6078c01f8e43013a026c01986d30d9e1b2c2aa82551cae39dc0bd80bb055a20ac74583cd0672088c39c8703106620c432590e690570ab40bd8033067a0f4c111882b21f139069df803d06e210ec04e809b008200fc21e8e691c8213549e286d30d96155412a8e551cea049c9e4912b12e20f4c1b983cd1d1144ae05c80330d0a457c40590570d821b1424283d3105644aa9e4c84b10d60f4c9e3d2a322bd4f1600e93c38ac24f049c7d38f0d794f060a0801b066205c407a53bf808600f473e8e81087a39fa9dec2e327771cbc3ab53b9850243c29d2c08d0876027c262801d27494ede30886bc9d3b1a2c74ad145216d0dc621d809f011a010c01e8e9f1d063a5421e8e9d06e21b3c2624371807a010c74a8e9f087a3a747229295008239b421d809f013602342ae814110b2141c4e3837103aa05c43c94999a1b6210a0d8c1b11e1a26644ed53b381360234021814103ae07740ab816f07a244dc77453b1901a4bee3b090b6933310ec00e841125f626629c2c04300823f3c9c28fcca74f3e9c2218fa4a5f717442e189d5139e129434386ab10261b8c4d4c61f0c991e4e33384c48b3b049c26a8858844b1e4c3c8908b0e06003408341b18a7606c478689a9276210ec01e936f1d3503e633d84f081b71e8440a40d9913e06ac4b84019855a00cc8bf870726ba006487f85a10b3a036406d82230cf203e440586a910d506c69d389a908764bec22093b30d5e205440b87d10f12153c28b824f013e023426180b3008200fc7a08fd31f5604940bd802f03c601240d886eb07a2444c11283d50572004a8acc2551ff5) (ReplayFast.packedGroup 6 0x106479d551584025452a96d13d0b1954ae16d94fcaa534ed485d8326a36b08048da53dba7b6549e2b385e8aa4b0c2486146df8c4a1b7aa5ac201296a0a1a986c2012619548e16d904f2a4354441ea50c3a186547e93e83248e2b1d8438a551d8a2a3662a8dc20123ed5466a4b8512aa2f461c208551586124e02a89c0930a7154463718786aa1f028c261550d8c3652e2a85c61b282154263468da6aa0f0b6c32755058efe1fdaa81c6b707f5540641186c6a9ff124c234533393524a6499954fd835e0f6aa7dc61b0c9953e62b89288a9ef1474a3e54f585b61b8294ed29d0d5546d68da8322a9e71a4436154f18ada18942f454ef86121a2c19f506da20e41b2a76c4930a7153ae0098850a9d3004ca73c9770a2a260aa72c5011475538e25384ab188553862838c46a9bf15b430c85e8a9bb145462d54dba9b6290427f8c60a9b7141427b8a3ea9b3141427b8501151140be045809503ba4b0a7c0cf8109fe141c6d14f81951613ec5524f7d9efa40bc2a68f809efb15142a18f7ca9af3dfc8168547206553562bb81faa9a71ab4345868919455346255904ea99f0b6c1ea54cd8d121a2c66754cb89265312a64c5151bdd531e28a8deca98b100c23454c38c364e82a60c5050a0203bc54854bf83420fc2a5ec60f24c152ee9b586c2a5a7204c25292d2a9734a6c8af54b784f6193a81cc4a5207152d69fd874ea9674e44987904ea9633fcc5fe54af8832011aa56c4ab0d1a52ae30f851f2145476616d820123b14c268af905f101a19d498454a984024a849c8867124b9529e10582a4a9472bdc28c8c5a9bb7528c6ed54a58a2a3672a51c5170a2a2d326edcddb0a322d8aa50c3ad22c9527e350857d0d01527618490d8a9371f642d15499a0ba1aa2a4bc4030821525628b8b3496df2dbc28c8de4861f0c3c19254938d3e1a02a48c51715f5523ea478b510a2a2d9aa47c5190a2e377aa46c3ad291a152429e83d726d24312a46c3ad20a250744058541290b415c8624b49a90a145428b8b48a917521ca44cd610a322caaa43c5150a2e2c9aa42cdd70a322d7a907c6a1241d520ea418c550a322bc2a41c5150a2e2bb2a40cc570a322bca87dc62528b643ec95546e18dc21aaaa3fc3ad23b14a7e94f9328a8fb189434686c0a8f7147c3605477883213eca3b86aca8f31dfc405547790261f7c2d154758aca1a1c82f547386121a5433c54718ada18949f5546f85fe0fcaa36d2e5065151ae9b59410a8d31a841b1546781420752a32c20122cf459c82851a185fe4732180c3012341518e34f842b09d5518634386aaa8bf07442ae545d84020c9aa2dc56d0c4a179aa2cc0131211515e24390f0a8ab0b4414f545389121562a28c6251875500e1d69402a89f161c82e90caa89b122424a866ca897122423454498972504aa23c407092211a28c4d1891051511610b829ea8871a143468e20a883004c4c151678612459aa1fc20b053d4db69b684eca87b1a642de543ba2d60c941848c94a87306ac0d38aaea86f1a7c2de53e7872e4f9a9d4d3a90d5950d60358403286703ac01553cfa79e2cb2a18d4311b5e141c55754318a021414546542f81460f32a16c1ab142d46be0358403235d50ae0d3941ca45b1a14916542986da0d72938c39724e1509e3f587d32651509690a855ca8470e9494b5421802626424a9c01312a5507e0d5941d875a4a5aa0dc013131950661639417832e0f2a193c309064d505636586bca2fb45f435654138d9e1562a08c691075a1b0aa07c68b0d55503685c91dca8170e9c8af90b323b943568b590d522bd4d5e3439357262d50269ff9407a7b22092a02c61f21cd500e3b190b6a8031fe432653d185e64f429ffc68d0c3e1b029fec69b09d54fee18183289b87186c3128dc2a7f3186c9e153a9a75220329fbd0c10d554fd6367855ea7e747a40a353f185f20a9a9f7c0a103b94fb691a90b922c54a8e95186aca7d710642d145ef8ada18942f753e9874e35029f3c2f3054d1c463888dc4a7cb186c87353e38ed20c929f0d3b120a14f7e3b490b6a7bb1a143478c6aa7b71f9441386c2a7b3203c8af53d78c3e4aaa9eac3a72295233600988cca7a71a1482f53d1842e0a9a9e7c1a914f942ae8558328910b004c4425231a46217aa162c4ab0ca107c60f882c504ed4f3617a82a6a797186c96e53c9876a456c9e2d1730d854f0e3128c80a7830b2432151c9816e47229a1c5052685438e34890e28e4b02b4392514f816e453a027c0b7009d011e3468046a6bf02dc9af52b180724ac28ddc0b32375206605a8818895f00c425742918d760a429dfc1c50ab94abe01792ae8feb031c3fa471381761c4a39ec0b90e7944463689110a693063c9a4519b8336466a9dac3ad21894ad606292b492cf182c4b3530787364c1a9d9c6cb237d0e161c292bea0c30b1483053aba74a24f29d3c59f08414e9602f806124694e7e24d82c9014d4e3e1008286a46f48cc10092370fdd4e1e46e851511a94e163e98588a6db4c7c8835357a4621ab29a3c65125321aba99bc0b508411b5e06287348c83125416485fb0c81108621086d6a57b079c9a347118c3e186c6e041098e22042293cc1e30572088a90cc19924dd483e3409187241b15f4015482d8d0a20b28edc40123b54736368866ca38316c424c5159831e03048e0515381c6454a895c39f21f3)))) (q (q (ReplayFast.packedGroup 6 0x597e28a89949e37147c4c14e6d8a7e1932418c98311b2147c020803f013e026c29c8f1b007a39b441d81252cbe3dbc418850eacd3599c47485cd1199599e2cf882caccb05248ad56618a3e2162a20c9a11306004ca208f0d29cf177c28f897ca8832684a20836d002626442e686a4a88326844e38983013e026c021803f0a72435c8088f2f09aa407a86bc51f138d276e28f890e9343268434d89cf930614544d749a18d3e260c4e785151341273e4e7801329ce1a8c20789d50612435ca3049d59fe624624e7c9830a2a234a4e5c381028d26ce8ad892a930751044ed89cb136659844e7898313aa187ca03851d2529598e28e92a29307004c2ee8982a5334a6435549cb9396273cb30c0130b9a260ab2fc04300823ee426d8fc09d2319fc33d8362939751044ed86890026260c2eb8e91139519e618586789d23510474889daacbb1f5c9c9528da51a0132a20c5df2881596e18883a5067d586ea9381fd04ba0a7aab4c2d107e54f4695c8276a77f0e5c9e850d38d1a434a9afc47726bd4d26304961aa5670e54ab450fd8da643f2257c0af095d499636593bea44303749a450538d3a414a404c0ab101142fe0bc90bea1eb1b4c932426184c243d236dc05f0db5089601b8224a20b167c882882e8fe704949af843f21161fcc00a800524410be602f92b285d30be417480a6a4e70e6c939565984ba0a72b2bc0cb00ae1312b2ac39b0d79550e17895430d7619b291fd23f0d55594e58696518a323322b27c2c3254d547ea8f95f2a7e301dc9f8564d8142028c321564b9fd23e7c76d91371f7d59261d394baac8f0454b22c4f12bea13bab21c11506c559061a48680821b04341b1563f8732072c924563da696144ab1dc10f028d58e61d38c1e90bb2174280850510a9217642e8507130d0d8633f867b06c158de2bb820f2c6b08bc0fd55758d0a55d2b19c51d0ab958c61d38a4cac5f1a8c08984f0ac5b067c1e5562b8a1a144c90f8199014d58a6077902ea7df02449f75627a58257a401542eb854a0a9c1758276ac4b097c92b562382d6144ab10c52b2c3e059c2ae561f8a56143a99dd33b0bd158765d58515175d586e3198600ac3309ec8ee53038a2a34927eccbbb0a2a2efa7c9cfd926063e4ab0bcfdf1fd209f476d534b80d64d2ab0ac3ad074e2e42b09c3a7071d5846aeb9330ac1f123429c560d82a2143a15fc2bf04e5582e15f82c30c01582615f826eac0f097c1c65605835e3e32a87c08f2a1d580e1d18770832b065408d56019fc63b541408f98abff06540718118abfb0b1c13b55fbabbe2e3aafcc36306be066c08d465d8ae619723b1c763064555d63479574a9db53b428955f7859e191aafac49708652476348891cabe70e9c1eb55f1862a4cc2af7cfc71fde3a2c7bf87f11e6944a6894835c9ffb3e3481983d31ff957b6802901f0d7e4082af4c1512bd257aea7f8512abd31434287846902a2421a89cc32722722472af3c14f0a1d57967968e811fd23efc3f88f78abc7097cacf55cf8d42575c34055b3ab66573aaf0c3a71919536669c851f1a5d3e06a6c8f80abbf30bc12f8c86abbb181431b826eabb70c5c18c802aabaf0c6caeb559980820274acc55d9833a051aad7c30b2b5d197632e8600abaf0c7401555d5891a130aae9c6c10d8e1a346a383a71b1d57460b485129fd73f047418feb1e5e1fc47bd514f8256453aae7cd07076a32baae6d0030a9a3dcaae5c3a70d8a45cc1c85451a8a230f2ae4cd4b0c4a351aae3c6a32b8b0c7434055c38d46437aae0c11306b956fe1d393c5072156f61d383ad192156ee2529042ab7340147f483d31ef156de1d3838cab6b1a9434055b3875a0e9c64e55b1829e144aad7c3a7071a45cc36355ad8ede2092ad5c3a7125556a60708680aaa31a14aa855a78126028c0ee55a5863a0d7aad1c1930a7156861bb835eab3f458c1d3940cab3b0c2c1848c92ab2f4b6c8af465d8ae618343028495073e085c14f865d2b2d566e1d393d6ab3300fc04d83cb06b9565e1cf829f0b8641caacacc0b076a3072a03d4072741564e03b82a2ab231834849558f8c36428aac6c4fd1591562e63484fb189d4bde089837325ed56261d1926cab0f12740d08560ab0b0eb43b85583904656063eb9328aaff55fc5e58507144d55fe27d84ff144520ce4198322aafb13c48ff84eaaaf7354464f810114e955e66558a81020235ca984c201261155de365932eaaeb1a3470245ed88b217b2ab9c091011e0f32ab8cc010402320aab7c05904b555b62008434aad7159c2f3556986f24922ab3c6d30c2a23aaab2c1011e59558e28e93b4aac354f419b555f875a0f52aaec61b2536432a9f5c61927d5556e6038201191150063eb9400aab30dd49d9555780fa1582aaac8250d89554e16d94baaaa31a3c3488cd8aa9f4da4361554d8a3a1ba2aa5caaf09fe37c2aa4c4f70a0a2a9aaa3c51518ad551628a8de4aa871b4417883faa41b15ec90655419fe631ba951c685254554fe15780bd21e551be368946ea45b45949168824a6170804184930a8a970b6c827854b07b546d618491b4aa7b0834015553ba0be07f484e553987024922a9bc74d0f0554d62bd9492a0bb417435742638556098aa99c0bd0c960ac487855318d52417682e858ca5eb4bd43fb546b875a186ca3547c18e0a1f04294536b85b64daaa97c10109fa) (q (ReplayFast.packedGroup 6 0x22441bc8385101a1dd430b861b0c3e2d8c5b085790c022c6c12e9061071a0e8c1da8b07062a1a841af48918cea0c1ca9d47f5965642b45b28b670d0a0e14405876b20ae204c40687750ec222444c18279072e0bcc89c829f04ba4cdc5b1826b16361fd43b893d723ba185c5b08af10af2488c1bc927324160c1c33e8319160e0cfc015821f080e16f23facb2b111e22341d183b5076e0ee4583836d07e24ce430f8b61046a096c3fa835ca673202c82b88130dc619349d08f8d0c9d4cde30d8f86a27307f410a9138a27b062c1dd8f8ca15b0e1440687d70b8e4e4c5b04385a15a2d948af8b670b9617545b08b5f0aca187c1c282d1225b193c882d3350ff10e168568b6522be2d9c2e58b610c3e17545af85650d9a0e0c1c28ad9225a44f4327909d220a16241ca87dd16362bc4912c76922c5427656c8201050209ec5788395213a0fcc1fd831722424294760513d8ff21fdc3eb905723ee4f5c10083a315e20e541f9512da25a2d94856c5db215944b68968b6103fa187c8af8b6707061b342ea8b5f23ee2d4c3ee87d707461da43fc864f05a20fcc1ca91399636458c578512d8b9642b286bc25f16350e161cb82f321ae2d7c1c281fd215a44162e583830d9a2d841f983a316a6176c5b24b53a7ae44f48fb4385a1ae2d7c1798397054e457c5b385cb07061b345b083f307f61a342b283a3018206440eb838516a6176c2ef8b6516764f5c30f84192936209286bc5d5215b457c5b34feb86de070c1f84fc986ce482a7c6c0bd08f243ca7c3c5670fb61f94b0d85889edf186cb0183f705a252e27a2d149071d3c6e0fe82a69d1b1a4489c4e838d2242b48624e59a44a122c2754e45831a019c067912c962747ec0ea49db831a055237fc0350dfd2756065803d033e2c4a4d9c47d07fe107a0fcc27304de07e42ff43e78a8a05fc8dd43df87ce0f7c35e49998bf64f02499c5730c012316b3d8782910f0494788483b9f7e0cf4802483184f201c21a4d251071d0af634790ad22c9077e4c1809f013614e400d850f03be3c3415e8e45069223e427b88312cf203d2418c03f1e8a03bc0b188c510750d267228f0d0a1e260c01f8349110e227c41880ef02c63d1443588c5824a3e32443c51713050d26722868f09ee143c04d801b2cee00fc7a2801b01ea058c7c6812513310af6786898311b2271c28b888b1266396497541df9306147cb2f40d99306221c15e80d90d4e3c3434e869b0692276c0ef80ef2cc213e446c88c52a49077e44381df01b200fc01e801b01ea0e1c0a340d9910e260c4d980d90a2e21fa06cc9b313060af406c84f713aa236444581ab2cde500c4dd86a1121d27564c182bd01b21404351869f252a1474481891b1212103c4ea49b393060af406c8505110e39644d9884b81de212a72cc9830a0a13dc07788589367260c15e80d90a0a1a8c94a851d120603bc4204903875a4f1a06cc2bd110e260c1a488f91206151406c8831138e1a8c491894b12d34ed4493d0bb22d5240e4c19373110e0d2415e88311206271c28e86a31246252c9da93692be520c64c184f901de21aa15ec887057a20c4493809f099a026c29c8f0d13060d240468517113e03bc43581dd2c09249e44382bd069220c4786809f013a026c0218041138e1a8c34f9421124627cc1e683ad204e3f1c2cf90350bba1912418c887057a0d244c1809d0136147441889030d3a1a6c1e689db075a1ac48024903a52a271a418c2bd1306133486b8983099a004ca734349930625c4786869b10610af64438349057a14744c192951063147c4ac434993060af42a089830d061ab440b878907ae14541a48903121a1a8c41849039306147c15e434986921a0ca4e434986920af2421c31126710d2628e8983008600fc28f84ed11b10af615e8983110e027c04d8843099a240c29c83490fe314544aa434986721a0c35688170f12010401f803d124e0f5c1ea81a105a23fac1a48fc91d1a1fc479b4927808200fc1d1837306b9240e4c18517057a240c0778874844308842d2490393061a0c28b82bd01de527443c4843910e210c4b4890325460ed4493496990861a0c356880b20ae4a8c9da83a711fd210e44386a312b24a8c418c3a712650af64c188870d06027c04d808d0086010401e81dd1086004c41889690d46256429c82bc92d320c44c1888710864a8c046809b03ba1a9c020838926ca231434f8f79035e2594b338fbe918b25641d6890e9063221c421808d01360774353809f007e00f4266853910620e2479793751d0520c6266809f013614e43508843110e02340ee89830d0619ec0218969118a20c40d796691f0d25a64c186ad101a1dd441686170026027c04d84cd0a72010c020803d057a259430f86250a1a143c4b68969272e0524493860104ba48d215ed2a3105a0af40d78f6f1f0e39648be84852cce4cda421c88710964a8c1d38842934312140f19104910f260ca2089a1136613dc282885901de221a4d9d4411e361a0c356880d0eea510435389a10d4a004cb3a81492cfe17344d9567fa8821a9c4d086a500261734484567d8bf611a278dcf1b2882010401f942907464a8ab3dc7752cd559e604d801b2cef03bc0aa5675813e268404d96738a72143a443c5170a2a221ab38c5dd098d59be009897d081e3fcc4db566d9fe6217ab35c30b071d3c6e4c189a11e36) (ReplayFast.packedGroup 6 0x5c5608b9326a28702e48a15713831e046ab7dc4770a9a10f425847e781561f9ab18d6fb0549462e05b84430962462c025470f8e1e089400a841e837f06fc2ae4a4fac62293ab88cc131736080466d543d8af250f2b87c3a7075a324ab86c0cb00b157861d695e0ae171234a878538ae13311cb83d16b1a1954263479508ae0b2a1c28a8a8aae0732c428c8b00ae03521c6a956ff8f1245da8f0c06b00d24782859d05121664132965c06500d24b2a9dfc613277d5bee01096fa8e8702f43a15697ad2e4ed2b7ec06500d24642b7dc2f704395be635c902eadef019403486b70d720a928f7c60d23dd47c68f88602aa3f0c2ca8f52ef8132025c035806925dd5bd60ac81b2ade7008c208569f8f2e5a7a917c397245d5bc60148027063d5bbe3089260a7c74ca494f87dd0ce24f8ab76c6892dcd5bae28996e9ac061432b73d49926515b9628a851916355b8e034806b23715b8615280c322315b7e1cd8215053d553e1d3954f2be523161d388c52be55b760638058adb747dc2d281fd043e096ab6cc5bd0bc11e3e0ab878eadaf078c11351458d164514193519fa33e26cab6ac48909895b4e0e5855c8f1f02c44d9846d0f1d472623691c8ada31a2c91f56cf86da0d7ab66ca4b04022afa044c0bd01115b2e18596c984be0e4aa96d52d24d95b1e30685790c014a762b6861925395b161bc946ead870e0c9175455874a41341ea825d28a95b06ad4802aad7f144c90c850c9f4b146454c4e5f9cbe11047d256bd818e075ab5dc4a50ca1593e24d964ead73126c24992229c7f00d471f430d861a0c92b5bcb8b1852097c63f4bc597864f5c5e24e3f806e00ec71f4203816a0aac0f2802f04f60b849dd8202ad6b151c0da56b3806a02d41558704ad631a1494f56af876a0c441c656ad8c3617a29a4c57926915aae28c84aead53037c287520b86d2482ab53c63324455a9615c8228ad47340c1da8ca8a74f12149d356a181560132b4fc17d01761c22b4ec2c904ed5a6e2458436ad3319dc26f5697a6d24c52b4ac559019e157294cd2990ca122ee4f688bb040223f2398c03105021cc42574333872a0ccc1fd4f23805e012a71cc1b50eb71ca43ad422b845604ac0928f2c9c6f38dc09581251e4538deb4a8e38910f38dc0958886ad2b049c73b4e379cc2049c71b5693804a03d2790cf231c7211047904071805a01c2b48c0d7020d5a3e2ca86bcad1b1b4cb45c4530ac15a262298410ad0715cc3059682ad0f56a407a568581ae0532b41d60b23495a061cc8174acff4ae4137567b84fa0aac1705679880a104277ec17d1df959de39481b6aceb47e406884c4acdf135428451db8896476ab34c3c125824812900c0dd2401599e016804aacc3023c05184c4acbf1224a62561b88b21432b02c311071d580e0cc8154ab13067408f55698056103410e434b86aa0d2c1f84eab80c2017c7554089856202223a1c1e504f61d0aa9dc027082154e620894d78052009c18f9186a1e70184155827b21e5497692e9390a9370aac17254619f720cf48005453a0d2158299cc39f0c1a505250acb61142a06bc59753178d9615828ebc0bb23ad3df67be94d6832b038c0ca44398922101c21c40178022005c41051ed887a47b2499c60b12654c4e9aa825aa36718448d945218c421484360530982724a5e06e811ca45b14b4a29850ca25b070c1cc9538a20b13dc91650d78a0a4a5a82fc6870c4a1b02204c50f0a261024a7f4b478cfa13ba3e3c529029a1c6c3e34ad98c3e4b72447c61f23ee2d4c3eb83a30ff24c4a446c4a50fb7441432643bb9a620ed466d438596560e1498483bb16ce176c5b286b70d762d843ed82d10c3e22345b1860b16be1594896488d8d6e1aec5b087db05e619242f185d50c291f6e1c183f307464f5c41387db0baa2d7a1ddd30916c20e1456c8b650776182c5b18b4722be203440987e90dc60ef698b846b13510eee9848b6116560e1482f8ad916ca187c447888d16be435c1b687712936518458383bd07764ce286bcb5f15b22d94353953a95b31844307860915b22d7c5b1862521ae54fe406915ea613171c595838520be4c22a20d44124d9435e3f490d72a4d4c262e58b670d0a54fc1bc8af10b862d7c9848ad90c1a4a7c5b1553f96ca172ca9d85c316bd54ee5b386850d761adc8af880b20ae54ec56c82f30c1a0fccac48b62aa772d9c8af880d0eea1a149848af10fea2c6c58383b522b654969e394e78292493a82fcb2b03fa165c5af905f16c2172c5b3949d8d0a4a8282fc6bb0d6e417c5b294750bb62d9aa4dc68d06f20e0c578930916cd417e2b2868d0c3e47dc5a987d70746417c3fc8b670c9e0e0cab45441874655a29e0c25d23b94ebe30b90e6a72f11e40c5953ea6eb06f49b9c3c307e14d961d1821f06bd42763ef88269f9312944d44891a75e1aa23fac3951f911f6e2b287db0b0d0e165958385101a204c40587d70dc6415c3fa85cb07061b345b085d516be22442ed8b650c3e4f5c8fb864f07460b441f98397213922461c2880d0baa2d7c2e58b610fae07f48fb47f596361fd45af8b6711221dc42e88b650c3e170c5b0489196561fd45af83b5160e224457890d516cd22461ca82191f911fd65958b670d0a1fd456c930915e20e544488b1b25ba2c1c7e4913983fa4a82856c4670a1922465b38685215a2d9456c930915e2))) (q (ReplayFast.packedGroup 6 0x5aae39b86f92d5646c2bdac69f09e15ece8948118a23f12142cf911eaf6315b431285a4af5f05fc0be92a2af5b58ac23280a72f5714dcaf357a98aca4ffc84e8046a803186ca009328af4f18142ff97a585921912bd1c6d311d54bd697a864c8fb7187c3ed515180c24542bd0c52b2c3e485c201979fa43a2012ae6d5cd200941b62ac906d0ab95e762b89492af3703340ee579989e20374abe471582021c52bcbd0cd17715e56a3691f6af273dac78a81251cc95e4612d978f859608dabc6c3c72f151b1e366839506f61b1abc5c1011e4d1b1e19b867d0d6918fe30f86c6827310440138405080213ac278819d0272046431f9330af130ed45db576387465d8ab6dc565104620943eb87d92db55e1e3ec8046a657080499552ed8ac619bc9768600af0b00dc01a8130aefb0e9c86592a3102e1504bbe57818a0a432a2a4c3a70d0a4b7c36292a310521524bbec7892be54b7e28e85410a1e052446250a9a5b6432a786d2df0fd517b633a85ec9c730e9c8b2473d85e21b4490346619c721cf21a1c2cf033e0f3c786977d059e067c33097850732037c033849b21525d2c36997810d42483434083430ffb0bf41fd46c78ffa1b1a854d78507325e1c36890a8af0f1a8c8f385b10b560d442784f0d859e067c24d8f0d0a720f3c351937e9e1b5e143698f0d23ce196c2b04f0daf0a3c341d186170b9a5e0a786c3990a3a3c342e59780af0b0b3cb1657838ee25082bc0c49b23ce5dbcafb47f388ee1fcabbfc17b03655df60cf82cf20fe019c330d6810795195e33086570d79429e85380f490670c2c4194b13819a2c4a7c9c06d04fa3e4aa33c09128cd5dee0608734aef3186ca9357779a1a06bc67c5775811602540ed55c3845e570a870c25f29bd003e0079428839b073487055c186e608cc1e095c0aee717a4966838caee3183493853b7872e4eda38ac12d0e2a42dabb7c6cf24d55db6aed8680a1bf1a7c11a90df022619fc278842f2b9d5daeade8ca2aed3329428a8ca0aecf14bcaf35499a932163a995c7d70ec24cac2c45765874a069cb6850bb864e42eca0851eb8c6e47aabb1c25d07195d860d39340aebf1abc09686e510295486a90864ea2d30e5418a87f506ce45a41f9575d804e03d2badcc0717e6129c5f157598d6e1aec1f95757956e14545515755a12214e2ba9c4190b5149363698399249959e62bc85730bc14f0602e82ab04fa43c23edc5650fb53cf630489672cf217fa727c2b31e7908ae1158e4e871705241c5851308b243ea4dac6190c99245630b8932902324540ab89830d3e1a0c33d867d2ea626d46938311076a5d540798c61258e204420594332eae45ac11881fd0ebe07ec8a493c0aeaf458c8a5875f01ae415c86e86c3090e1f1abaac0f318c203bc7c090daaea7245434f86a10cf619f4ba980ef14d2040427f97572eb234d42e680f3184a16acbaa5759aea603bc53484ff122a1a0c080869f0d425d5c94f8d30aeaf103c68d8d0d0ba234dc2609297094a3d02baacd31082251942338baf0c1a17faba9c915076a1a7cba990c52546208c3b080ef01e645aca6d5753922a0ed434f975309a603bc07992c729b55d4e48a9751a19620343ba9336ae9f02e4878574d876a0c4408084ff25914cde8ad83b50292493c951504784be5aba48ac6a12e9a336c48a8b9b295203cc60949158d42411cba68cdb22be204c371880d0eea1f5c341929f19be1834833839f0d42102c2c386750b1e07f499b86d119c22454988c60d2d8e0a7c30b9310922b24544c1826b28654cde3508699194a1b549a4825d19265c3c1c650478d425d3466d915f101a1dd4341933720ce411c3688ca5253e337c9a4825d19265c3ca929256a08f1a0c350974d19b64cdc8238ce0a66f183494f8cdea08f1a7c3509047073e5d3466d915f10264cdcba78cdea66f55741689336ae9f1a8465a915f10261b8cba786170c9a1294661574f93065b1c911826b28695d36350840f0d3e1a0c82380f31826567486c574b833e14e2ba4c67f0cf60d7aba3c47903161e92954c2cf255149161cc9244949f293c1d683b514c1481e1cc83f6a26b02ec90351038c7a191424a8604820b04148819134ae8b1004218574388a2499a171c27905c55b5e21f972ea203078c017972f040e1cce39986f28e1f5b5c0179100844b11dc0bd8127087a135411280110e1d0896093843d02f6135411255438da2550aba0c37307e15ce60be9738ae471004b91573f8c1a0a9ab9cc3d3036d455e06891568f2b0b24b9c40178f2a005c2125183a306041a111c33d044541d60bf9074a2af0b0c8ab573d81665cee095804a844b089420f5183a206460ab9cc5fb04ed46b626d8422847f066c090410b819a46b2007c23f07e10036006800f02155cde0728680a2034404026507588f241d2b9ac17d055e1e92b99d18700555cc60ce811aae5f02dc02646478bf6191a79ec0611e79425684a8228ae5b02f415d843f274d5cae13d87e2ae5315e42045727a4a259aab92d1311c730f4c0be8e3885330a6403e45ab8b5e16aab91c44d23815c86077926eae3f184417b96dea7d34fa46c4571dab662e9cb51cff31e0b3c1465383b51a013c161d683a719292e9eb5183ad074e325a5c9d61517260ed45d34e4f9ef2393c0948f04ae3708ac7b957199fe62ac2b8bcca5076a33fa92ad5d724a9) (q (ReplayFast.packedGroup 6 0x25caeb8f4495fb2c6c57e475b841600aa0dbc0b905c21d6c0db4b1b874e2c6a7a2c6a3222a495258dc3b515fd25a6b4a81d50ab9207e0d096328a930f5c3c187850ec2203c921434987465c9a07bc6b92fa20e5c1cf92010736207c34f86a3069203dc4b48b1b0a2e1524b728b1696375f6c280851715ea2bac7f9840f15e525a684b80f7872e0e6c1cf9201103e1a8c1a4869f12d203dca444969872e0e6c1cf9201103e1a8c1a4869f18de30946098ad918e617447f98c6c81ef56744b48b1b16c22c1c56c8b6501ee0c924b4d59d2e1e5fcc8b5951f0ebe056c7a24349ab664b7c63a8d391b02338cace89690a3a143c0a48348a5bf5244a4a8517290e4b7c591481f903e5faaa43cb2315f625a4588481f903e5fc484bc397073e521a40fd7f10d0a0e5c1cd8cff186e436c1cb839b2fe20e7cbf786b919fe143c28e85130806207c84b844d1aa65f7c2838a7a903f30dc1858ca5064a0ed440f875eafe35fc41cf839b29055fc61cf97f50a2e5fc2bfad7ef0a1e1474bec839f2fe75b9468d57f18a2a152458b57ef873e48641cf921d09dd5fb6b728d1b0a2e2c5abf5d201073e523abf4c51716395f9e28a851916c95f961d29604afb7145c573977d15d148061cd839f0d721a6c8df97db24025afc09c8491085648227f1d0031fc6192c804579f834e547ab11c375237d2d1eb1190ca8fff5e7c28640f7875a1a4435c86bb0ebe1d8482b876b0f064ed4361891d07aa147430b80f705a214343368b4709da11443ff57e3a2b645cc86257dfafbe58bcb5f949f24cd5f8612081f10539480634d91bf240213c284bc6a32c5e425c27842b585720ad47d757dfa5825f44be097dd81b24d9a93dd119053935f693d8d7d16c6069c559579faf3e143a166d04b046e0b3449957db881e1a6c8df840d2d7e48042e088052bea13c2becc92727315f5e29597d5a45a5eeabe9c3a725455f46b0f852b28495f3e1d3966aaf9b19f49e8423f81ca08fa4edd21913b6156abe5c3b522c95f261da90c4af8303a401556f582f25bd2bd8c68d2f61321e0d78c86839b0e040e642238572088a8d6c4832359089605d8224a33b12248ce56fb81765beaa3dc68f28f559ee057967aad870e5cb6156b380c25aca901c193240557a601295e8a7e30e649f8539588fa4e52a2fc6d328bd5b4e36996d2a76f1b449db5667826e425a8d9c0ab2ccd0bee17d91b2ad4300b4b505269891249a24ccc49513314dd61b79374ad4f1824b534eab80ba3aaabafc03d2191574e9d095d2abbb1824aee42eb8c220baaa99c47b2a655d563449476ac431ae4b10404f8256013aa4fc31b293d475622591d4adeb02b4b7a569183025a420dec1bd07e1050e0a1970c80e309f40384707806e061c38342e3aeaa0b8c76d575583c620bc88986eb00625b5c74096ab26b3095c7f442e383c620bc39c8759057607f410f93591fd2096c05e864b05c6469a9acc59f26b2444c375975f00125b5cbaa575f8b3e4d6439f87970fda5d5612b8e80a77302bc9dc552f832e4a3aa6ec3dd07ca1af2a51c2c90bf609c288fc2bb223d50b63658558a50303ac906511d8802447293dd27b035206bc598527ba85a2a02643d5f321825e02642c139237d31fe308906698f30e949fb4c7182025d7a626c39905fa071c1fd4c17876a5012523c1932ea90af61da8311057923be1cf96ee8f87185ca03431386265374638431391de321c18985df18990c4e4778c870f860c4c1c38c17148d0c4e2958312982f23bc64387c306ea305c21d85cb24f51f0e3e188ef190e319e36586b48f8723bc643869b18ce4a0462688ef190e0c4c28e87c3190a1a6463f84192f52175463c528191de177c643527b989a31fc1898c6724f64a04a9753f786224b5a94dc68f074e45dc9b486c4a4f723bc6438313033a45468f4905318b7037408d4c3d8da60e6493d924c98574a6c3554af78936190a477d4a3062614749e38c2b07460e9c1da8c3d182e0f661b6924c86271f0c64288ef2f821b2c3698c87187a0f6416d82d705be143c8af81491856203440b83a70eea1e243b893c7071e0e441eb8621062605fc8a848f18c3e1dc21ecd7c92f821b2c64386850da630f447893f707b123c6be48c5b2f821b2c64386850da630f43e18c850a7623bc4788af707aa291c3c28781035a0694407905720aa1b0c36286210c461f02be4d7c10da630f41d38c2aaf8f116423857c3846a50a2be0d4130ab1559630f868d25e9504eb2f850ca71b13fcab247c38f86291c57b8c5a8f8730ac3e197c118791f0e3e18c7f2f86321c2e79413271a5f16a4b850caf87504c6268507219620342e887d7272631e23e1c59b28261f0c2e28c868f870e9c626864911de23c434285072546439c3568487102e1e249a09177035a069415887c2af83528c9c686cf2da5504e25c938d28255efeb2d87e320992bde28c80ef15ed5ef60d390552c474304af9538d98b64e3428c8af6a71b4e34bde84b90d9e174435e94972c455ef6367938d0ac2176c643915f190e068428e880b102e415c3c493a10c2e19b416891fb07b630f29c6c6cf271a198c2b04661817219829c6c52d18b6146457b81630a26100c9c654458c260e5c1799444af775a542628558ac7b0c6c0aa963caf7308049c057b7af6e38ac3128e2caf6f186c30f8e28a1db017401a80ab21d9) (ReplayFast.packedGroup 6 0x19147874e4b8b36027c04e8043008200f40948e531c96167c3228e5a836326bc43a808d22323cfc4fb860d03620a9a8bec5df1e6d40a678593350f053cfe30c95810ff2193423592629e6f265400ec01d082126564b285d70baa50824b2cff3132a259479b80130d0e1fc4355880b20ae566c4954f378bae3fcc4ca884b12c93c2e3f8803f007a0b6c71b859c9097166c04f809d0c8a502430f884b0a3a4a544db49959fe6004c2ee85d113112596009898f0bae279248cc041007a4ddc73548758a920dcc43a484b808600fca03884b09a2134c79f490f873e0a7a486c6870c3230aa469d0291e6d222e95089e090eb03bc445854906fa0e1c43a889f0a3226ba43ac68b0d5620343b090b710ea146446948ff8c26515246cc39f0c26505206cc0d9008600fc0ef937f09d922f67b6833d1e15222e0778878910b03c4bee4841842a096a2a4c885111615244b2886b117a216447f9599108122f69d6840f2cda218a445c88b0136023401f803d028e03bc0ed488b808600fc01e8147038a22f446c962f111614644ca48d9a2fa22f446c803d007e15240a381a10fe22434a01890e921b010c01f840f09e24eb4341913f061223a648c8ff3123523662a480f111b2103c9d688e191c23fcc47448bd921a03c447f9599117924368be8689007a00fc2a4814703420104486835d0d12103c89f86ab0cea0c244069335123124363f883a3247d21e643c8519121945f601e803f028e259407888f903421fc4acc940312453cce05980b522f925c60bf81b292a70e8c1ae48ff8fe2027404d8339075a0f344a94885807e00f4115809d0136010401f888506720f3447f883b1e5923fe04e809b110a0ce41e6803d0fe201044b881291cf60cf4732488583421fc44429599117a547c47f487f8d9e21fa4b8c03f075a3c9a442c1230136023444280f303a9221601f803d045515263f8896512e23ccc0d0803f00820d741d194210026026c0468043110a53ac0ea80f3119a152427f916f12f9221600980ef110a14644bb4f33807e00f40a3822b29d525c600989711212027404d83c5002625f43f883ad12a526364a980430082518419e84d51f7d254e01f89531e4e13548024971802624244b294210fe20eb494a896d8a3a4f1a4b2d5990bb617544b285df0fe200f43488013131e26244b69411104e1b8c32782d10b965b6c4c5496d8086010430b861f0c36262ca1e898c92a7010c020803f12a525962ef945892c3159420c89598b0e49dc0234953a8c23cca43fc6112ca9212e021803f12c91fc63f8896d109625844ac484b909625b4324809f013a010c01f887f12a6166c30f864512cb40f426d8f4692a725942e6895292ab40a479a487f909625b44aa89710d0a1ab4405905712a64ffc43f49558bbe254a43fc5cd12c9212e4b6896112b2212c43f851912a925864a98043007e4a5407c851d12c2177c4b849618f8650244b247c3808601043e19436909725b44a9982312c2212c4b849618d9617242ac8965093a174c3ed8960b04725b44a9851d109625c42e4896527fe208c3eb85d327262582425c4ff109525b6c11896c8fe31fc44c158238bba254ac10c6890d16243ac0fd0730c015b6611e96d8859317fc30282c92cfd607628c8b1cb03714546845819835a45f405a81328c3b0c441858c1289431874250864cb02f56a4864408988f60222765d8171db202f47655817815e02c47f358158da61572756c05d00c63ab2c08c5ff3021108e2428422a2df1a8c2785033a06e192c7fa407588ea11b4256916f00e93b1e030805d00c63b1a814d02909b6134c8135029a05213548194f1f9e4e0f4c78f581389a23ca2c08c1f10545603e23d864b096104f636593b30d3614ac09e84eeb01b15840c98558b0171aac40687e9185609ec2f4529d8d0e4a721c2c5190709073e0e780d2afcf5f9c6ad58098a0e13ec5555807af7a2922bcfcacb1a9a364cbcf8c88afcf3724627940b1a290ace707851f1bf9079e0f382b304c9460e306858104d618027a4c12923053bf60948f8e9df33be40c0817b030e3d2277ccef902f2060c7834ef99dfa3be25a7d7e7169e145c6ee567d892a59f2084c187067a0424111539f80d24e7a8bac05f22e960162699690b00702ac9d3578f996a337420c8ccead83023c05184c8a0b315fc2c097c0a0734b6c3544d99a0a24164a084b3d807a5b020a9c1530a6e143a518cd990a322cf21aac3552f1d28965188a2d144e40e451247159796288c5ca8715170160062bf84670c0d17ce2f98512ac83575cb2057ff80c20aac38157fd81a21322bfdc4cd1f0236dc27c8a9485c740847cf9019201e0b8c7df57f980c2017476257f786f258fa8c4d18927ad5fd67c08aad1b5a140c6fc57f389a2134c79957f183fa458abf7c39f16460e5c59a839b15f603dc5ae97eb874e5f7ebef875f22d558d613585812c695f7e8a490572cd60524bedc50f0a3a5c5634786c4adcb014412d569584d607eab19c61728f556762c081fa990b1a6c6425495a16e42e4bf24773874a1dccbf25491ac5e492c20095f4a91358bc20097c0a90f575c015858126614b7e1d390c0a4ab14545a55243a80642dc0d0875f0aba415cab152018a665c5288ac06505390f2635c848b079143061eb90c122bd425e12e96c6827b157409e818f12d13d1631d92229637))))) (q (q (q (ReplayFast.packedGroup 6 0x10422980d900871b4c857404181e601ba009c03300de004c0e586d307320ccc04f96750ac1004ea10803303be260c020837906da004ca7588cd121214149f0404193065084199803305fe077c168804110ca214442d8501268d01060098333013e00cc17f97fd1306263c02083e30a924d82020c983284214140378041007e0d74484868b00863c9c7db833b01e643644664043a84200fc020835d12121a2c199803305fe263c04f97fd05a2010c01e870f1e523c5471d8f2b057202dc9d38c2a8e1f260c01f804106ba2424199803305fe263c04f97fd067a3ef42a4c4a712ed01be019854906f20e54037833326ce19f412583368a93006c0ef80f480df006c0ef80f500660ccc037824b0fe9023615d980280df077c0198379011a0ccc1798735007e152443588b7113e271c49181011d4a01bc4d7454983be1c3c2a48793081e217c7f985cd10c51e4e0ef854909fe103c4db8ff30b9a26ea387d8210d5a2054372887903be00cc1bc808d06660bcc39a870f106a2164019803f1e5a3b6c4c683e302be3de2387c03306f20ccc01f803d045600cc02081a107c620ec09645a189fe31c20efc70f0b4203c40ef45a1806600fc01e85a11109108636981d107e90cce1998453006610841cc879306651086210801b01ea0ccc04f808d1116088cb38936e88430ccc2108033072a0de436983fb0aa6199c04f97bb08a60cca210c33308a64dba199c857108210844258332911f086c153484b8066010401e83790bae096c42581fd00662074950899d0a32224a42bc84108420ccc0198041007a260c1bc85d70bba173412d81fd109603c4447850510ca217c4318857094e1f6a447c6a9101a1f5c2c785151339212e3419363109521d690a83f090971a2c34385cd1235210621083331082175c2e688e09083108419988410066010401f803d10960db4a14825b0bba0e8c2eb85cd03fa4c944f288f113c1212e2eb85cd11d1210621083330bae17342ee868b0d5620343b087d710ea2104425487590964ca443a860d272627ba43ac03321260362425c9e510962782420d45d1fe622c22cbd00f1f7e167c81044218666165c4f485cd13e6108447c93930fba1da48b5894a8b2f175c19944218bba175c2e689e913e627fc019839506f2273c020803d04b607f401986d3111d0ccea1094e900661b4c020803d00360ccc2b081d1039603d444588eb04b6165c21085498a92141c27d88588a93214427f897c88434eb49cd85e0866753a442081fd00661b4c0218041007a006c00988751116088c07a83330a92086489089891fd2403c74090191f7e3b2ca3a82ad08ee1082445c03300364b5243ac013006603cc40e88cd06da459c484484180661b4c020803d0036096c1c0837901ea072c2af92070746598a40ec6d30732449a3f8c51d2da503f607e818b25911f0e28f901e8e1f00cc01f803d0b4307444e545498066010401e82f31081088e019803f007a07440a341b1839603d207fc5d9273503ee7268f0302523dc207cc6cf25e5027630c95068137184c83340338026027c046809b013a03ec07f898b01f2131401940ff8fe21524009809b013a03ec43a808d0bbe093c2e68863112e27cc019849d01fe26ec344905509fe4a64409880b05ae0b7c37190570c9a088c0d8920326f24f1c31093b507622072111c043007e00f41118e9309b6390a111c043008200fc1118fcf1e763e9c080870e8447010401f93a709b63c620d8c043008200f474f8fd5274e40ea07fd2950a3a03fc3f840fb931e17344f840f98b9617344c840338026026c07d8033036203e42e6897c81f3010c01f929501f214743e141b18fe226ec94a851d01ff4f1c1d3894081f7170c2eb898a80671fc43538013036200ccad59782806706c42e686890d56204c371880d0fae026c43a80130086010401f803d10c6225c4f0888b09fe161c327864d0ad615a405e80331d2639ac721847701fe4e72019c043007e00cc017972f251a1bac07d878d0fda3cea0d8c1b10a921a2435588170f12095404d88750086185c11185cd10c613fc78590330c2e1fc4355880d0eea1f5c04d8013008200fc01e80330b9a225c4f088b1111627bc2c3860d0ac619d42b585690c0225044d0825d072639ac78c8f3301ae00bc94642238d4e027443a801300860104a7585e1283615e42de86a112565d3448441b18d12026c00981b1253e26220d8d29f0b9a278204ec09b0026171c2ee898a813726544b288750a923cdc8be886b13d2177412a856513fe026c81488b681371fc44b2917d1e6e17744ff8549049e09544ca89e910ea21ac2cd809f013a026c01f803d0362069c71b97ef07a626bc79f89f70c1a0a7c11186450796187c81a4223813600fc01e812b024e491c71e41b192ca45f479b85dd13fe15241278255132a27a42cd809f013a06c472589190c8a21d40ab8549008200fc11185a10c3e3c4c78e8f2502de00bc4048ea88b4300fc01e861f1c8d088e43a839f10d6010c020803d0252187c74b8e631cde39e40b785a103c60a741538e3304ba1834b5589f704464f6a48cc9ff0b363c0448c861f02ae21d42a480411f5a3ffc7eb802f101205bc77a4f01813e02743224e4b90ea21ac2cd809f013a010c72593791f0a167c3228f8e9c9721d4435859b013e02740218041007e392c7808f090b3e) (ReplayFast.packedGroup 6 0x3c4cb80868b1b5e43040d381ab1516392c28e86c510461d8407897089c97459c8ad87752a7d36be59d90c10a8a4f1a544d0cb24c62a224b6d7030d163dfc3678f0b062225b46d7851d0d8a3a0c41197d10ec255ec07890b7186136be367855d264615624b6c6cf218206844b6855c98e31b3c2ae4a8999f22c54a0f8d0c8db71b6c08f8f0318e2392c6d78505151203bc368839924d653042b3850501e628ec98593b7144536be6d78ff30b8e36c2725ccb50a0a4a02638ce4b2ea2343c07993b718e13c0e36d811f1aa741e41d182ff224d207e23385fe8db73dfc78190d7103e1b6c6a980ef14ea5e04931d17d10151b6e36d80ef01e6498c5458a3b2fb21514a8f5263990e311c96381272a3d1b6e0ab86da951303bc546481f9e06435c188811f1efe1a2c36780ef103e29d4ba68d5101e630c494a906c903f1b3c1889263103e03cc63f8a8920da147474196972fb2049c51d4a899cc64a3c5118a8904023a342699528a51f0c44ba68bcb04022d1a931ca8d2e9a369407992631891435e08f8f7f1e0633e49478d0d01de298cbbb90d6a51f33e434586cf01de298c94784ff1a1603cc60f906d06124a56192851d0dd21d7a947c6cf2546147492d941c968f3a3409387628db70c4482890e31b322d1c964880d102e121c3ba87892d5e584c8bb82ab0db5207e36790e3103e2d1a781c11f196e323464f8f03196a321c940c0ef14a13c0e6468c9f0d9e03bc0798c0d22563c0c931d06d0a3a5f6208fd23d197e345c08f8b450a2e36dc92086d3247e5f4454a8dad2347040418883b523464b5a920ccbf1aba45f43af83110ee6069c54a832501e2314208fd23d1b7e32fc079811f18a2345c9208b1aa2fb0ed482b914922fa4312920c3b50d2249028d1c76d23463a0a8bec51d22f94906b69931d0a3a555208fc0ef247a32fc68b8d5d01e61dcc1e383b507122a540d785e11b6e5d9c920811f2f1636b2920c69f01e654e23b9d69729ce1dca91fd45f2432546291ed20d247a4694907d20f2479206e1da9525103548f66468e9d183d46961da91a522bd48a686a8c488db702e436d520fa1aa3032906c0f323d5480e91580ed08b25baa8f5c0ed235f525cb7551a5a78e20348d1c51d0eea45f6b0291678292143a8abc25f2ef144be179931327cd449e36981cb240d4486b06831ea1eb097497650df8da64be2864c7e329dd42fe1da83110d0a36648289423101a202c40b90e302fe1dd43b58789090e5abc19f91770172393a857d0972d5d41fe16d96fe9317072c96c898b2da541e63f893c6a0bb0974303463b8c7218ec0534f7fabc2327caf083b519f13cd679a8e8b024a3dfa3c9c79324454166bae94fea0674ae413a50298ace4e143bb4fd58a3236826cac5191b293eb65068519150d3cce27f8d0a9e0730345ca8c8d1e66080496d4b439e062d0a79bc91907e13cce65f8a5120aa32ca792d53b01e93c76b5480f49e33145c6db4f13962a145c6864b37966e146428b8d96966f2cec28a8b369e172c54784c5191a110bd617382f5014d3c0e28c8d9e9e03024483c4ecb9b4214645a24e9f964a3a5e28c8d4e9cf3024c05181d49cdf345c4f4914a9cc7314451d84ff188939666df8a8d09fe3692726c4ff1b29392e65a851519613916c0d8d0c9c77353c28a8d529c670e940d7935b27ed31c66468ba928ca307a61ecd9f0a2a36d2111c2231b612c6e6d085151b6d27fe62389f78a2a310a4f9d51d1b5d27c682e831293d327a462849efa8ea312a4f4c20117ad1c56050871492330bf448c49e583a61582009c013302d2786009939e939f004c82c49c7802652224ddc013290d26de00990c88eb7004c3ad49af80265f024d0c0132c8126760098b1a932b004c9404991802658f24c7c0132f592636009952e9317004c61e430180260c024c4c0132481260e009920c92fb004c86f497780265db239ec0130e79259600991ea9297004c897494180265cca495c01322ad248e00992a89237004cae74575802615d248cc0132345245600996829213004cab442e980260ba247cc0131c8923c60098e5891d3004caa148e18026593a466c0132c4d22de009962a9163004c9a5489f80265842449c0132865222e00995da910b004caeb4879802654f2435c013241d219600991ae90c7004ca1a485f80264a9a42dc013251d216600990f490af004c9144851802648f2425c01320fd0b0600982c09083004c8d242f180260bc2053c013014d12ce00984b28057004c015483b8fd21f8241ac5cb151d1e4e84085bc8e6b069c9c547158026028cb3092408a370c44bf283a5259242fc1eb80d702b6053438c851a8e1f07f49f345bbac16030c18245498ff2541a204c013215a00aa19dcbb914461c540d38ad2866706c434042238a2a366a0efd2c1081206c600985ba831b004cab041058b3a5444a8340ffaff65fd206cc25d1229027e1c083f080df183435e403f873e2ea201ec18d02c60752019c0b50209007696986a880375cdc08d4013803a00cc00986c7002600cc1c1809f0a3a01bc009822300661b3435a8699007a218c0378013044600cc00d80f50732505440e924d01fe0b441d1863f10c900f60378223006600fc01e801b036208aa04fc06f0036088c01996d301e901be00985df29d1007600985df0b320072020c56d27d5004e009806f0066)) (q (ReplayFast.packedGroup 6 0x146450b527385e60de410a839b01e649ccbf081f122320304a8196dea60b1a7c33f983311150b9e15382a505ce09da939d273042a096c9aa8059260a0244be651af81da170c2e680f3235d60deb5f846901464de69379378b06b359c28c8b3094f313ec53c57bdab325bb428c97bd19415bb658296ed16195ef628c8a5319825ef4647570997262bf428c9708a77301749dc5833885e16f2c13c3150d420da411a8363022a4a2c43c4adf875a609c8278adf2ec228bac18c39506f25f7696080f301da5afc20197dcb05f145c56f582d85b645dac15c3a727c960a61da93f6a883186c3fc88232882193ac13d55f0c963662b4cc1012d324b5a91fcf05247d552e5818b490d164a7c6ed541d88164b1a501d41d2fca0e94a11815b15ae4fdc501538da52e4e32947d28f155d5526aa4954aa8f7186ca3d5825955e145c509582382c6156abe0d7c116a95fde36997f6b043186c6cc5367811e4d9ac0dc1492d930c44b6458178626542c61d58038d6e1ae414f57fd99e62e8c12f8c9aaff74f0c189552f8a56485ca09952f08d15fde91696bf081611a2bfacb0f16ee2b84599804916415f76445818ca2db1b4c8b657d98a56518abe0c5191b995eb66f1851916d95e0e63484ff14915e061cb82f3168d5dde06e8146aedb3c9c0948e7aaea314645904c9199221da440b86ad2e9f1a2c3438ce49923458c1938c94975b34a45d6945d19214b3e2b692ceadff1a1cb7f57378a1e143490e944709d95cce0cb926eae5303bc215557d99261454647442b8d3e10acbcc49898a3a262218cc3192af9066e0cf819b09d9586e048808f0126071c1e7873c9607586c581543d838250f2b84ccfb208e359a583cd2709fe29a2581cb030a2a2c1ab80cd630a322cb2b7fc6890d16334ab6dc52b20d95b165858519198d5aa628b8cdc8db7174436d568381820a8ab3ac51d2f8959c6206802aacdb35a428c8b32acc7388c6748bf91a7e50746c3564f99961464587564798ba590628c8af8ac7b1034445562b86262e348238c2c8a6714cc836561b8a2e586a1c2c5070a020e1454c56278a1a144c34085372435586e28c8cc2ac331a7c2089611885e5e625e0cbc11b0a411c6804c87994e336c52c8c871929581628c8d62abc3145c6bc50598a1e416428955abab56284aaedd047184d575e9f58d30ab9f336cae3c515198956ae28c8a9a9c1b383428b8b6aab332c2428c8cc4ab1359341e7557b875a49b2ab4c14900da5a02315c3ad1b3218ac9515561878e3c14802541d84be42ca315c62b20a2205c3c48d99090e5074aaf955782fe5d3aaaacc370a2a30caaa1c0dd2e6154f62068892aa5f39e42ad5529881a2214998937f0ae915c62068570aa4b145462c551d8a2a31ca873cc2d21ce30faa89c519167d54463699064a9df0e8c926520b8432482aa75c4a9221953a63099092a5a7485ca2392d2a983083c01554a5a5b6516aa44c3f50aba0b042b05487a42e48b4234546587820d72447c613111d516604880a5098d15c62b8891aa8970e744e8543d8a5e157aa1bc3a113a150d662194338a322baa902c4bf096e4812a10c5732b8d507e61283a7186d506e1b783c3021e0d729bfc6a32c8d285650a81a703562ac292ad25526fd500e28b8d7aa7534464151528d8aee26ba0edc0930146076a854caf50a3231626f0d0cb102e1e244068775074e42a4b0c91768cef2da428c8de089bb2cfc28c8d9a883714546f043af834e415440b878907ae0ec41d788150dca202c3da880d0ec213fc34390d9061e04ccc0c93a9061a19dc017928d0dfe106c29284dca7d7145468e53ad845e224a9cfc51715e54dfe9bf8b60a737102c449538b8a2a373a9bfc5191bb1495628b9254a6f3143c24996bea6ef48841ae536fa0d64db29b3c1b9029e4d8e8929680a6c306e41fa41f983f2180a9adcc5b06c54d2e0479512897b12d425e80a689e70d4c279530b81ee0a9297cc81721954bce29c81990a25496e92d83d6a5b71474b0d5241a48235e296ad54718d925f61b9897c93cb12cc4f280a6a5a714ac98f52c781da00aa962c1d306da0bf41f852a9881626ba953c0f501be5ca4ad4410d863a043293ed16324fa45da94ac52d0a1a43f4231846528954a3e28a8a9aa50314546e652418a2a358a873c3a721cd48fe9368d84a40703741b151eb8786029a8b3c51f09ee20b23fec1d30ff941e6a528db29e330e8c83c4f0985d2449a737c38113152d1e1c090de95132b4c28c8bc893d342dc189411f823e1b6c65f89e915122d1478c86d11a2e0c441da86911b7e48fc9db97d1152a2f5c6d68101168e3144962945c968f345c9db8bd7072a5dbc6e3825f2d5e1de43f2920295131b6c58d89e9023e1b6c6df8d172fee31440e586d1197e0ed48958e6f0292555cb4049e98db62c6c36d89e9168a490468b49e995121b6c628811f0d9e357468b8cbf062236fc1da8f0901de2a5463f89e9168d3c2636d8cbf1a2e0ed41e38a8901de0e248024a898db6345c0799241168925b60c890e903ad1b6e36d8b37023e1b6c4b68a891e121b448b3917d247e5f443af90b723d6398a8b3c6d1247e5f44799cf3314c5435ea2e8f13a2fa1d7a784d0cb101645f478490cb101645f458a4f03ab123cb2725c3952d89027e0e8809e9b5f14ac2774a898db65c0a4b6c6db023e3dfcb81896d1512) (q (ReplayFast.packedGroup 6 0xcec0ec8f790ba228540d581a7154a2a2c0208ab48677120413196ff0d5204c426f8a0314322a0419d8b2b0c1e50da595c8130dc62cac547809d15252cae40b8789101a1d8485b81a70b3a313a540c481140604c426f82632dfe28642e886a90a32204c3ef8a81169a4f845224a8195021aa2587cb8500822e32585d3e118652a0640b8789101a1d8485b81a7308128669f083129407137c50193e115d1280e13196ff0d52202c26f876b14062bac59c8a0d142f040448e4a03942e098cb7f86a910161a9c26f8389140604c440985d10dc62a046488a1916b6040420c9059250655b47944a8195022b7250bc2632dfe1aa44058a030ed62d92501ca171681137e1318b0f09be2a745014b058a32328254ed6ff0d52204c3ef96510a3232c46608cc700821744b274a0389be098c5828b0b161a2c04479c56d0a371894baa44df961e04c413196ff0d52137c28d8b3711e62a742e88a0291e7098cb7f851b166e1aa4409879f11e62cac5978b2920922c9a479c51b09be2c3c09882632dfe1aa44098b4b192217445a7451b89be2c3c09882632dfe1aa428d88f31d2e098cb7f8a9d8ba21aa440987df0a3259b46b280411abd23ce40986e30a3217444798a03179202746cf4a03901a1464405876b10261f7c3ba8a03153a23ca5a6ca9700822a8254ecd2300823462479ca9d034e2dca28dc4df0262098cb7f86a9101a1dd44798b2515a6012458a44df961e08642c282632dfe1aa440b878909be07646be85d109824404a45859d169d137e5a6853b09be146c6ac4b4d96822d3426f851516c52dce40b87891bce16745ef48f389be098cb7f88f3165e2ca42b68b6091e704c458784df04c65bfc3548b4b0ba21aa44798812969720343ba8add00922c7a540cb7330862d2a26fc2632dfe1aa440587b50ed62cc49008d73150255e420c969909c2137c33986bf28ed480613196ff0d52202c50b853b0a37098cb7f86a9102e1e2440687750a32146c6904b319c022b046c58c791a85285e3da876b1662285c5b88b5908320eb4b4c4b0f89025ef2380cb0f160a010458544818262098c45e84810e0258147b4d6ff2dcd12063808519090250ac54d4481adfe1aa4406880b0ed6205437288170f121c0428c87e90eea1f5c2c698471406299491981a72ec20f6cbc283ab075212045c94b618c4a51da380d6ff0d52203438086a910161dac40687d727262d82380c7d726522da2240c2d904f648aca9384810e0123ce4798c918dc61f7c30c80412a0e2b5a479c6a9101a1dd4bfa48bd84c65bfc354880d0fae22f46c593931b0922f6b7f86a9117a20343eb88f32eca350c7f98d3c91e72b049c98aba917b20343eb8b7127262daa098c8f30ba222f413196ff0d5220343eb813119223da4c1f85192dfe436c6474f6996163fcc5844c918626436c64c41318d4e23cc08f88bd0712098cb7f86a910161dac5998b65026207f4a988c91184e318c61c8c79148504c69f086a90a320bdc40a86e510261f7c7b4856d2402087c12d804526aa0a7412e8c33216628dc0d39761067a04c2900c5a70832314a7b4cc3b148a5d946144b65b07a2d865098b55165a31e458e4b338d5220343b089e8917b23cc17b82632dfe1aa440687e906420854b8f839b04ba412c599887f117a2d84a7896a896c35bb458448bd91e621fc10a839b01da047413196ff0d525c7c12e82f70642412c59988bd0d5220343f494f0917b202c82b8b6103b2500c50a88bd26812d865b08b5729422cba599c611054e4d54324827921f207646be8f691ee23db472b82ad255e02d49de4977966606bc5b248f38d4e25dc1c49201042e098cb7f86a910161ed440987df279e23ccb62856d287232f46568c19161e335c52e841928ee5d8486c93a38d7e4e8a479c6a9101a1d84af490b704f223d461f88f30c5557a610b86a91016415c40987df28724f84c0b54398ada4a7430c890d04ba1694168829d043e4c4a9e7d6ff0d52204c3ef831327c232ec6768cf319aa106486c8675008d25de90082630d4e25da880cf691f123de412182591eda395c880843f2ada3e124bbd3070d4a10342c88976a4031a9c13185e096bf2d7ca1c93cf1af123c605288f089e719f42794083817a603a038c0ab00e10036041800c922f02ec48b4915817624523f9c0b30fe514ce9008532a5534b0495453c18d9a5b0a9d3c0272bd13ab602f8eac847f0d4411f4809805a20224c8c31d13213e4e05793c091e3026447847c7830a1f1a040c2d11f25003e1b6800e801b020400651ed81725cd289ac17f226940fe05c972497430aec9d3491788ee47b248ac17f2d691976306865c8d275b8c48a40418d260102131c5cd0b8e098a250cce729522e82131c5c304c50c3681f820684c76124353811f308a1abc40a86e510261b8c406876127c24bac18683250cea19c4c1e8ce9194e2964250981904c62e7430d950684c7245c65386af101a1fa413c93e52aba5ab41d88262b0936114c2491af30656126357880d0fae4ca4c22c5c3235e6112c23c5690b0d611618986af101a1d843eb93e1064a49646734b5f965a284c0d78b5eb0871294827584198ba16745c1583fa6523052c1ec6af30775604406583995d2608457c5833982a31ecc108c38afc331746199821181d29e62838a78aa07141c27d8aa8a62b069c98a4a9f953e) (ReplayFast.packedGroup 6 0x11ac6ed44d9809260d4235c0f3013904be7f98d84813b1a2c59980498a361a2c26c86a910261b8c024812f235e137c09685a1081e5e845a78b3724aa4d5c04e89b508d612ac5ed45a189b2146c34586a9101a1dd426f966d2e124f9228dc0490c2604bc09684d909be1a9c20796552f421b52097c049025e13642e1868b0d52202c82b880d30421d8485b851a89bf03cc26f84d90092170c31e86a707121a2c354880b20ae20343b09021216e146c30c98168a375feca0844df81e604be26c80490d4e0e2434586a910261b8c3ef880d0ec2161434585990b8642dc7cf8c3f025e30ea26cc5d10091098e1c485dd04c50126024812d01e6136420b97a089b3012407984d91691105e205952e8093105c26f868b0d5220343ba876109b242dc5c48049184d137e34586a9101a1d8426c90b71871105e096841709b21a9c1c496190d4e137c2f044e18956375a26fc0f70c22098c0fe914518ae14544e88c6c89b31a2cb7344178bba1a2c354880d0ec21f5c85b93293065098e17b8611030d0886825825a83cb01dc053412f8ada088494e8619121a26d40f2980b017a0b849dd8204825b04b42eb812f082e339c13184819fe633b220eccdf0a2a332220bc12f025a098cb7f86a9101a1774ac086a910261b8c40687e919ca33141de8ce8825f04b42eb812e875f309428a8c2086772904187c515147904be097812d04c61a9c07983892dfe1aa4405880d0ec21f5c4f492971e5a0c3c9c6844d2652403c55c8a4309b215b4a39430fa6520eba097c12d0bae098cb7f88bd025e5b9cb804133965214646af412f825e098c0968133117a5bfc19d8f690d52204c371830f0a322a6c0d385a0861f2b6c04e85dd16d904be18786a704c604b409988bd025e0e24b7f86a9101a1d841d7938d27c2290a1d7d0b718c506b65028519147904beb7f86a9102a1b94076811d035a0ebc7b48b2d14fa0404af08215064221fc7888d87253a2434101812e875f5bfc354880d2b0235ba0d6c2152dfe1aa440987df04420ebc20b8f692b5603b408e86a9102a1b94080843b1e22168409781a7034a06b401788950dfd105e2b68627083a168a1d7d6ff06771aa419d880c844315b4314822086771f5c99497c0861f3fcc099c2632dfe1aa4405876b16625b9c33b412d825a098cb7f86a910261b8c3ef86a702660c3c64f8cb9197648f4079838906762e5404e85d119790cee10b85d1287232f2187c13304c65bfc35488130fbe137c19d830f075e105c65180410ba232b220bc13306760c3c13196ff0d52204c3ef86a70dc6137c1c483af0902105c5cc809d0ba2335a240d6ff042e1744a1c8cd7082f1064ab6900e875f1a9c1c496ff0d5220343eb956d26520ebc668430f867604cc13196ff0d52204c3cf8cd5061e174467995bb19910c3eb7f830f0d510cee09982632dfe1aa440687d7067633b4b7f86a910261b8c2e88cef198e0f6e30d9300867733b49948ce4861f20343eb939319cd04ce13196ff0d5220343f4830f02660cec6ac8bb91aae60f46aa85d11ab6438467c433b84c604b4187813301e65bfc3548417067648f42e888130dc620343b090b717020274627433badfe1aa4405876b1b522a4450b831282670c3c09682632dfe1aa4099833b01e60f6c240833b0ada5bfca3b93e128a1120640687e9177a60f46b78cfd0ba243846ba413389c2174426f8133090215b418782632dfe1aa440687610a365d5485b88130fbe0104bfd451badfe1aa4409880d0ec242dc37187df18d2027458744e189be04cc18782632dfe1aa4405876b101a1d8427096e7216e290c63c8c2689c320343ba8761307a2f9c63180491759137e079812c890304cc187812d04c65bfc07984810ba21aa49f088130dc632045c5904f094a3162240d83d27c231da1d7c419201d0c3e09686a7061e0ebc6a88a7501e60e249c643af861e04b413196ff0d52202c35383af0db6202c3b588130fbe5bfc353923d042e03cc1c4841728722a4c6d58a17189d105e9d88c4a875f1dac6d48a91020203cc48e8312861f04b413196ff0d5220343eb830f067603cc1d785d107b615b45b093291add0f6e9f08c3a875f098cb7f86a910261f7c096830f067603cc9f0848086775bfc354880b0f6a55e46b98d8b0832138428e850d2bce5834840811b1e750c3e09682632dfe1aa440687d7026603cc18785d1067615b49d8851b2652318a19dc2792dfe225c32486a92762239c315430f861e1a9c131812d026603cc1c496ff11e609e419d89c1138618aa19dc6a910261f7c30c9439003a07f410b92a11b990c3e13196ff0d5204b409980f3276260846404187853e0a9c8259312826704b413196ff0d5220343b0813181e627a2096c2632dfe1aa440987df0262137c19d860f0a32328413184df02620cecb7f86a910261f7c307812d181a32cc528890b1972241c1d7412d84c6137c098833b2dfe1aa440987df0c1e2a743538389025a296450f94a9146904b6b7f86a9101a146440b8789102a1b9440987df0ec2069cbb083db05a20abc607830f21b20ca4c0c8133025a19d40fe8045030e096c10f87010b4e106420b891122991c065cf94a919c9183e5678ae5161a2c0438094a90ba22c2219dc4df1406146419d8b0a890330d461d8041187d0cee24082632dfe1aa426f8a0314321a9c1c488130fbe)))) (q (q (ReplayFast.packedGroup 6 0x5ac4131804901de5662162c1fd2649098e13182c4882f0ed49eb42c58d161aac4068761058a27a21d5c06900ca0a92162c2c5075604bc20b44818c2201a403296310545105e29597368757012407883aa858b098c74e8417058a0124077840f0902146457784fb15d5120662984fb188510762298558882f012474e80ef082e60e428c97e0882f174416243ab9d3a01240779482866f3a74a40430d81de2d22081c3ab02060d02162c68b0d5620343b0812f0cee1202131c0f1009104c616882c4825f03bc024412dabd6143a024c049025a04bc52d84ff0a0e335465d842b081e33b47f98ce6825f04b40978263153d04be13181310092141c096868b025e1aac40b8789061a4c545a0430d8d161aac40b87890856103c2d38ff3262a2daa097c12d1ab210ac6c5840f025d098e096868b01e63a541894131809213fc096868b1ae61aac40688170ec21e24098931516b104b6096826300920cdc20b8a53061a1464503430d881e29442068501061a295a20bc12d00920cdc1318a5509f6103c5284337825a098cb588a5884c7098c0248507025a0cdc2079702866f098c0968685253e5662131c049025a141c0798263081e483a131c0f3025a5ac410dcc1521aa3252096c0490436098c0968337082e103cbd08629291a3e9220bc40f0c1d0cde096821b1416146453b412d84c6086c096868b01e60cdc355880d10261d84371840f0ba242dc5248a1d147a610c51d433781e61a2c74a8a3884c7086c131868b253e56aa131c21b01e61a2c355880d0ec219dc85b8a4284371a2c02485070a0a086c13184d90d5620343b08337082e103c85b97a1081e03cc60f4417809213fc283868b0d5620343b08417083a189e6ca8b38883b03cc85b8c44882f103c10d4337881e3432131c21b0092141c096868b081e2ee4355880d0eea411c67c421b8092141c10d80f304c60cdc20b923c866f012410d80f309fe19dcbe04263843603ccaa5421b8d16086c355880b20ae20343b087d70092141c1319329216e312421594110c4a31da131c04909fe107210dc12d0d161aac40687d70eea4ca45e0412d8c4e098c1cd812d0d1618ac36d821b260e58f419b82550d56223c405807b244e415c2ad8a4f0a3a1b1236dc6270db6146433b8a9a8db7189c096868b253e284a315c26307361a9c31586130ba246da315c627025a1a2c94f98248c5328442808a0c8c4f189c024850704c61a2c31484d90d56202c82b862b081e46bc43f8d1500323442315c0490a0e48f434586290d56205c3c493150c5519de345929e8c5718a402484d90c4e13fc0968417163118a60248507025a18a42078e9e8c531a2c09686290d5620343eb85192652358a314d29f1659189e02485050a0e04b4313840f1b2e146459d46278d164a7c5a44263825a098c74e81ac8c1f128428c851b952e13ec54344a1941e13ec506426384c60124283812d0d161a9c355880d0ec2128426f85d7216e398a250c68b0d5620343b087d72652120685b948084c7012434586ab101a1d842508262825b03cc09684810d161aac4059057101a1d8485b929f14861744abd8a4889b31a2c355880b0ed60c441d28341024e5b42240c0490a0e1a2c09686ab10161dac40687610902103c7bf96d1024e42dc1a08311183d12862828507081e42dc62344818092141c27f868b0d5620343b087d70d4e098c08f912b083a10ac85b932927f24b74613441d8d163a7494f8c6284c7141434586ab101a1d843eb90b7265231b2096c049025a2984345826322564f2c541426394f6140453a840f253e29f2096c0490a0e1a2c09685d10d561a2c40590570bae356c7bf926c825b1a2c096912b0d564a7c4059057247e361a096c0490a0a1a2c61b8cff0c3a44fa024c04904c632ac357880b20ae04b4679841d0b8633b4acd8c98830f170c10b86130bae061a20ec04904c61abc40687d719ce107418991af272633b220ec6af101a1d843eb931a825b1744024826319ce04b42508313235e1202096c04904c604b407b8611083a2c3428b89d119bd1076024826322561072131c51b09b2098c26f812c8b432c1457f451b8092098c357880d0fae4ca4acc44df881e5e8226cc0491606098e079826288d7097c312952684c7098c3538389025a11ac206840f061b5eac90b852b05422012131c30d04c6012426c9769081e1abc40b878910261b8c26f8c132efa302226fc4df0a362e6c6f08c928a37146c52894d1143d146e0d793430b3a585226fd7fd2816326a26cc6af102e1e2426c983d2cc6296466d952b17391366c1e8ca6861b04b418686cf2db50c362e88049307a321a131c12d0092098c357880d0fae03dc13c86a707124ca423582170c26170c2eb840d01363e7c0c3863d2dee095c120902111263a047df82bb03c200bc186837088d71abc40687d726525582131c0f70c2227442e386a70ba21abc40687d701ee098c0fe858d190d027630d955d27ca530c9cb864c8093012426f84d908d6027434586a9102e1e2440986e315be2b1ca158b76813b027410a91af025a03dc23584d90092137c34586a9102e1e244059057101a1dd42d0861328aa146a2d0c68b0d52205c3c485a71016415c7f985a08b4f2dc498a8ac08b43388c00c8e1c8a37352400c8d4289bf136434586a91016415c09684df0d9e558c83644df8092) (q (ReplayFast.packedGroup 6 0x2a66ad997b720112a368168e8b087e409a4b6d4972d7d1266024948e886710cc24c9267014a07e24a0c6092bba17fa182c0a1011e0c12491d06104b5243623396be916f09bc56f45ad94361464551454f85da2cc21cad37707e10de62bf8603210e19121b1d4ed0a1d0cbe232921e862f37a428c8b7484275eac10988b68493376c5a7955d291d01e61bc807883d30a74153860d27a101e60f4807904a21fd203cc0792566423c0f4407980f207a4960905b0cfa19fc18b840d167901e603c80f103d2092484783f121d6016203cc079257e4b0484d81e91116423c03c824504ae178498283f1085e0b3c0cd83ce83d303cc0f443198956153a0f4c3190fea01e43518379062a0cbc1b181e9046a0e52216c02726fd0e5607684f1230e4d4a197c0790fea1a8c18a8115266242144a085932de50c661ca8379063216b486f86d307f60704883842d00f2243410c832f15720e5418c83790da601e41f993b3136a047c90484628b5b0bfc216c3190b5a10b41ca83790da60fec8838079276608642f0832f8d3e0cba2d6c319258216b4176839506320de43fe86d300f20fd40e080a70a6241b2216c31906f201e4216890da13619f41ca86d307f62434883832f865e13c2216c37906324b0421683e3072a2c3a2d6c39507c61b4c491442d85da0de41ca909b062e0c643fe92c10cfa1b4c03c83f5220e070427880a7085a4b1a197c96d065e16b4a49496d8b6e096a486c395153d179616583ce86330de403c92bf06320e54905896d0bc21fd403c982700d65afa19ecf2b20060cf47de431986f20c6495f80788af757d421985e509dd0c6618c896d06f24b0448685e086334b0403c8319085e15ec445949286334b0403c857b29261a7c078831892db0bfc4b64a878d3e260c2de496d81e225b2507d6a10de61d74172967b1f6125b61ca86d106f20fec03c896d0fea0c543519215141e04540ef8680941f1a8c11e836292db0e54368837912d9248e2b0855d01a247e4479c48d098923ae42591cc8d8f499c24c89668ca715e4a4945e581460a8203cc0f300f116ce73b8ffb087e3fd21bdcdc91b42129c6db407986f201e2106ca93150e129c545418d9a7e2af4674974d1bf901e6078839500f2016404580ed041a00a418b818c841b03c403c8059011e0bf4063808b07e2024496383cf01e201e402c82fd018e0dec20692b3062a4a2c2f04079872a01e4585820d158d0d7e2d9825a841b085403c835f04324b0410692c7080617841259679065e16ac9118607214a5d621afc6c7072a175403c953b2de606c48e888b10d9a03c410a824b06be0dec1f985e50ffa26d449145e5948e5f12231c82b15fd0dae5508ab5094a2a621afc0f111e501e61ca8b3311d61b4c03c87f521364b0418b97a32c7a2b6c30a421388c6029a03cc21300f24b0410692c70bb6171c19786a5230d09d65778e6480f3084c32481fd11d61b4c59980f1072a0ce418a80ed00f20dac2cc91d108225bcc13a88b12566392c17f87fd06be0ff420284012dd2070491083c10d02029c4e8868306ae11cc25b85590ca614742f28a0f1cb2163c3ea9057151a371c54884ff1b512a365468b2d1cca39f488f8e84951b2a5482f8a8e941f38fc5828b2d151a2a54a988a908bcb179450795032b1a381a507ce3f141e2c167248e711c6239dc5828e428bcb20ac50785e4960b06047c94213a582084c599956711d50d7e11a835e80f301e48ae496d87f625b41f948eb91d62b1e84d831725824b1c20196be91d723ac10692b301e2392c0c881d701164b1c20180272dd22b1a507cb05203123ae8d788eb0432178207fca0f01fd084e109840d258d2cce0789272966328ac1f847119b861c42550c4a309562a82507cf81141d248e85286050c0e1adc49183fa965b2cac59681291e523a940468f30965b3b6c807808d20412cae7df81291e292c6630693e6961f1b4ca444b0d916246e2585c6d124d52c1621f900e95ff403c7e88e808e671ccc9574aef9f7210fc7de4adfa2061802301c6010c0601ac0d8437b872a0dec36683fa95b70bfc2e38a18959f39847d5843f1f4d2b1e84896729573198c838918c953f426c18b8a18953b02b48854a9b953639a421e8e66953711042218fcc950339ac7e7843f1fa5296e8038f2f067a3f0252ad0e9098928ae04880a103ad27564ea855c86bf0c54350835f07860c54350935a943f0b3cac445e59ce23a842f28e9894335e441f94a17891a1572509c4972e891ff636987fc9423186c97a4a0f941e140c27a8aac941f2adc27e8df8941b407480a85e51fb920ae4158e7f087a39f2415c4411055282e70d8503159523ae07888ea8afb147c808457b8af615f49634041808228ac55c8a6b10764382503caad1bf206a45ae4a05893614e2501c4a31bdd27062609018936b02948a34911833e5d2c05283ce898f033c263490d8b3258f484d48f38d3a0c543fa86cd06f645a41e1823d26b523ae36686c711d61664939861491cf1a8c0898dae917b15d444f488fa8f21aaa402c56d0c4a51f426885a28f6b141c27d8aa68e03485cb0f852b2f42597cc1146e59b9a13fc54d46dbb03a347233bc6850c36602a020cabd00822ae2315c12d0806144a131d45b25b651f2024c263009204bcb294629a4b244fa2d3c1fd050d01262d3804901de183e20698368b4f) (ReplayFast.packedGroup 6 0x57c23780730db21bf247fd2c10665222e24d97a68f8f4ffc5b447338c3e541a082c36902090df618883a52591041608285d106f91cb60d781a716cd1366b87971686fb03cc1be439d81ae1f1a1bfc5151abd0df6082832b8bba25b210acaff040606bc5b34203950a2bfc59a410580820df41bf9831040608641958049020a38b45658d9319ee1a446a685c32f6e5044aa788231052069c3ba878916f6411c1ce88ff180d041610185d701e60c84101858530620f1c10c804106fe0cac02495b3124618f4bdb8fa306fa041413c80070e5a444c309821509b24f5c41187750fd209541218ff12dbe3f2c16b825d29be0dc48268d4a842b01246578d5d0d220852082c0492b66222c39993d710521e241ea82db0209248e2e18202911701246c88caf1116186c34893c48e6701246788b3118020eb49b544d980922cc49b48ac519e24c545ba44cb8ae607ec586410598022b8c30f810486630b6ca8391772abe187c64b432bb06201041bf82030b86175c195833101e615cc305840d0d021af43528b3d0da9085697a84a51ad5080ec18804106fe248c26c80492f6e56cc1018e2d1c56389c6c98cf71a9a1a3495593db10461dd41c597e48407248cc1884d9009201041bf97b7078e56cc31e837d241a132c10a8fa304f210ec190820304aa090c12c8ff11f963a3c16f802f0e660132101c37f30620c846c88d8f1b121a349ed825504b23fc41018e8e8997012426547438e86193a082ca9f14be04145d24a9f875a00648c48827034e1b8ca838a32820b069c08244d992464834c18804106fe0df426c8a9f0997132c5658d9319ee353455a80f316f52ad60d38772899756cc55c8ab509962aec577d3d7158759744114abb99e2300416d917722fa1e02265cd47176e187c9eb84cb2a0d2ad65998d41156a2fea55ccd8f1b1232bc5e38d070c3e4f5c5a983111046209c3ba86e3296e0e3255ad07f10511366491920d0082136454fc2150c1a03b4965832b283a06c48c1826b16da181226cd8310082248c342837d09b22ad47f98a9e956b1aac405905730625a8c9eb4a9f81e65eb226cc685174e2a7c5618d4519de13646c64a9f953e1aac40b878907aa0b6c5168b9f1766136626c90be953f340c65492630d55248e2e6920c911701246c88caf178e411c68346e98dd204ac0938e3c8dd339440948f068c7f5d9c053457fa4ce471c2ff443396f214646f6437b8a322d920d5c1ab14350cb69338433046300a42bf404180821774bee80410ba218fa020c0f1046260c402085df078e2a7c02082312fba1ae41bd85df0d760cb4076833516250dee02085df30625f741ce82310082103cb8e81d901da2d8c1bd8aef291e522c581948d2e310dee0209831078e115cb8d4379b01a07542b043358b020de2118c5cd008360c4bee83c706f608c40208f7f11162ad419a892287930f2421b404195720dec44582310baa60c4bee892307364eccab683c70d7203c45af86b5252e1a0c5c28b0500822b0455d93230dd250b255dc55d0dd31474374404180822aea560d32927262b02491c5d507360e7435c86bb306203c45af86b50cf62e34a338adf20ee248a5c6c6b90d7615842ae848d292e5e9a5c2cba7169a293c5bbc41916e713f48074b71abb24fca445c23130620f1c4458a9e96db2664881822d03f5222e118837b2fba1ae4b3c85e125de10344458b138d025f44352423184622ae619a97dc84635f7435d8ab906f60e7435c823116252d7e35c80f1211e2d7a589c39d2d7d08c6035965f080608c48478560846303c4963980d0ac208c4589825a9573170c55c4b6b8af23d14952860495735f7435d839b065a0cd407891d115712d965b283b5075a33ea5b2cc8f074e328255cc5790b561804830826f2c120244ab74ab58c7a2ad21bdd7dd066a5f741ce837b0baa25b2505d21d23d225de0ce850e86f306c41bc80690c05126657e948b0a2e5c3a1bdd8312fba0e7424c97dd065a0dec4bb85c30ae656d24bbd7dd0c7f0e744b6437b96ca25dc26098312fba0f1c1cd839d01e203b40ec807f0bc210345b5863f00b2095c122808f24de2ae4801837b208a282a31fc3c70ffe14748ff8b05150a2b2c5198ac505b618fa5b5c5e10d8e01fc0ec84c1078e2db402c8257048a023c2f8926f15722dc45b5836b0a0240947e290310b3e2ac25b8c507166d2db60ec84c1078e1ffc28e91ff160a4a8c5b5836b204a11047444b6bab9a2a2a5b2d7dd065a194a4bbd7dd065a0e6c1ce98310ca62e9cad98f7f0bc201fc078840d01da293c36385072196202c5b1905709da147490c93ff12ed2d8eaff91ff0a1d2a661e38a9896c3187c5624b5fae1a15825acc0a5285d250670b85151bd117e68159031087e3a3a104c5650b4649dc2c44205a13a4f5a003c205000e08222f8c091012619121bcc63d036217e42f8809706f115fe2bf8940969b5dac1da95bd19f92d2eb70829e8443446c1104b3d8a561ffa599cd411c4e3624acd8e2096630124bdb8d8f282233c2596d04506f52c3e5658ac516a62afa582d76d20092bfe0d481a71b0125de0ec8f791db63d7c0ac897695df293c1e381d916be3dca56dd2c1283906ae55b81ab15092b1e8f089650c052ae6adc8fa11dc63f1c7f78f65226d2ad638890088dd31ba43ea4aa18a32286a020caa700822af254fc63d0092))) (q (ReplayFast.packedGroup 6 0x2ce458c911b00f6096c1ab83f096730db45ce825b15fe023c9ba8ff695ff0d8c90e815506ba00941e088b68a3747940a344a183724dca1bdc5730c160444369840f21261af42e885c306da48b45ce97bb06f614bc2b0869315fe1312198c4a10a0e13fc59c419b8a36141c7264187873e0bcc0778186825f03bca728a40822301040cd8cb303360cc408885d1008204bc0e586d30732339c6be90d5193133b6342913e99333dbc64c4ce79832435464d43318082066c1988cb399164354abe4c8b981e1454609433182221034b718331172332cc449433182221744305951103360104077840f19ce01042e186850d56203467692e9102e1e2440986e317220cc46454ced902e1e2440986e318160cc45be4ce798322e8c64d8cbd14ba32b42838de08cbb097494e419b8cba04440cd812f0c56184c0b493e6982f09aca9e465d83361974020862b02923a74189868b0d5620343ba8c170a2a2e0cb648c20982f2e1cb648c248c1f14545c1419b8d16066c35585d119d9066e34580410222305c32e86ab1016415c2b996e30c16175c2e1857f19ce54f4077802516c63e049d884ed0c1e066c28e93fe99cf1a2c35593b10d161aac40986e3101a1dd46738b030a2a2d3c4d48c6e8cbb044432e861319e6424c0974d8b996654f232ec65d022233cc09796d30a5639bc74e868b00820c4c35585d7101a18ac590957f0eea606a679c1110c1654442e8868b0d5633b64068761216e1a2c355880b20ae20343ba80410b86339c6798cec99cf33cc616465d99ce04442e8839f0c263254097865d04ba4f84309868b0d52205c3c4880b20ae20343ba80411b16170c676945515b230ea6c5cc3f1a0742cc6164ce799ce1a2c354880d0ec2340c85b8111025e1b4c0e58399008235f67b783129a071dd43b085d1008242dcb154ce78d161aa44068761216e339a67fccfb19f233f4add8d0299e74b7406c96ae99cf044430595110d161aa440687750ba2010467380410d161aa440590570b8645f4676cc2900323072673d33718593396bd593f1073e0cbc4c782e904d20a7a648d17d1849305e3059244978b03241534b4f894a538c6234b21983e13ec61143858c260a9a166d75d306d054e670917d1a6d04460a981110c264f9c88d82f30b86511482594e90bae096c1c083d1070a054c08894e905992c0e6078c21182e31624fbcb710ab9183e6398501189d0446088860e845b1b4c91694c52d7d066e625850118dd04464fb85c30ba2054c197822d1606182cb71819b05da0bf412b91fb014e04444e5419b8702182c2b985d70b8615fc2e88bc504b6066c8e1805110b624ca581c5d71642054c5a782cda196202c581917d2fd908b6305857320960b341168ade978b0e0412d813f07e12d3e1e88385870a2cda590c9f702a6282e36996da93ef17442e189f70d4e1a9430585730d02282c050967f15bd282e90d836293ef170c35386a50ba215cc0a980412d7e282cad480f522da07348ce454f891e126c9294499b01236ac27f8a9286f70fac847825a836f03d4012826f214a153a0adc2af07a606da0a9c15b093203dc35380410092182cb71840d16960cbc13589af00560e240a9837a8b432d347bf8419174d1266024857302b61a9c02085d10b861a9434095a9063e5bac135918308ca17c4839927a871f0e3c28089f6871f318427d8c4686f70bd40c3415b8b86174424c867d060e0104024860b0ae65b8c353840f081a0e8435e86d502b62cf4ad48c91005607dc49986170ee1056e357880b02b6593c8be8b210a32348a0adc6af102e1e24405905710261b8c406877500920dec5688b93178a0f5c1c6838f04ba056c4998ad50c2e33221bdc6af102e1e2440986e306f60cc42d0437b8d5e205c3c488130dc60cc4357880b06f645f4a028d0289330124207840d0ae6339459e8b4f0d0a1aac405905709324f5c92a4ce58d4e56d266ac59d2b0e413a417c1e32d5620ba664d3011512541c74f4cb384d61972655c0770c7718ec3014ca399f62eac8cc9506992f4ebc4994c958da61af257ec6d3290d2b465d5851915a10dee1bd8afc99232d3427d8f7e975b461c5d64c8788ae034a2c1c0210046160a5e0c8410ac11e4e2bc8792975b42149094b07975a2c1a259c4b30ac12eb628284f714cd2ace6fa84ff15652e8604884c89663106454a4adb859e207a43cc08b00b113866f285151c210106079804084771294270421996c22b2a082c23b06b9010610c8041306e00a456d4041820a010237ec67b0dfa207a020c041258203c448680ed10f22cc210cc96d020a010410c860e973b08bc11988b6973309ac5a5436ba37a489c2b0436980560374277420d86d6083210cc0f104320da4b718b30971b3ac47698e311d7a3a9c2a88ee2970b3ffc73b8ff50b663ed47688ba096cf3bd47698e311dde3ba4b968ebc96cb00bcb6b4b5f9f1e3f5c7508f471ffe154481a4b339f123e147b68f712e5a395a4b4d7bb014625a2598c0ed03620c549089831121a4b1c11781fb04da207c894835d033a48742874b13ae62143a586c233103f505cb16850e8c07180c03481b1103e00aa57fc0cb04b52aeeb7280a69573115c12d4ab5880660da54fcb5326ca434a491c3a729e91bf616782c70c011b6620285828a97205c3c488130dc620343a682db209e16742a582850176) (q (ReplayFast.packedGroup 6 0x5c40b9816b0a1e144c1b1934b2e622db40bb83051fee38fc1ae8b8d170a2d7c404805d08de2ccc10680890c9606bc6ee422d8bae06dc0888661033603bc15f8613073e15dc2068885274e5d9c315802b045e53541339247045a09540b482a68aef008403282e6857f19842e8819b01de2b7496081fb8d0a06dc35380410d56204c3ef86e31016415c402840d2ada20343f4863d0336055c0888893110a00942bb822f03f643dc13982bf01220284052912500b244a42628b67170a20242378a2714f120163428851093255fc40287112a0d2b76088866125a501d6058807494f3374c6f58d9f28e2379a513cca315c2098cacd8d668cc35b8c0cd8d8b02221a9c2e8840f036e20ac34286ab10261b8c55580410cc2214473190d51e6521462838a7909f6289a330c19b0ae61744088860b173a5b8c20688850cc22ad442880eb15af5b8c015826d09952ad629684650a1919860cd80eb033615cc2e881110c162e74b71840d110a20ac55581b7008200ac265825d04da103c2b9860b173a15fcb71840d110a198250bca170ac1198634286ab1016415c40986e30f3e20343a681570672207cbb38c5b2252095412c95ef0cc24bac1d38c3515ae30c2330c53b156a12742ad851d0a5a501c0538b3301a601b433093ff19fe48ec5d946619a2a19842d94ab5956a19449998cff05b62eca55acd2d1a8a410c68a48099f563a6c4048fd2955703bc0cd4805956a35446ac88051aad2176946868090575b8ca1088bc8337066c198454ba94a417a1c7caf52f9e2c7a0ffd4911965066e08880412dc615cc207840d110a4cc434286ab101a1d840cd885d192e0e3a0cdc85d081e04442b996e3081a221499881ff15ba26bc0cd41ff90ba04442b996e3081a2214998840f033606dc020885d022215ccb71840d110a4cc434285d10d56202c82b88130dc620343a6840f0c1615fc4d78373045e535412e83a1155620ac590940b15a20a0c0ff854a96433a7c55ac4fb193120ae9988b210d021bf41ae921d2cce143c28e906f273220ac6184aab8d4e562cbf384fb1a5a502c64c485d822215ccb71840d110a4cc434281b70ba21aac4059057101a1d84207804115562b744d7885d156a2d6c6648cf31a12566c6cd4cf38d56202c82b85192a26566c58a4cc9a2d634525adcc4f183e566c6254ab59862436c67c485d956a1aac405905710261f7c3cf880d0ec221745ad8bd91992347c8b58c5899931064acd8047184219d486c4bd99a4645ac62e4b5b99f6436c56b485d956a1aac409879f101a1dd45ad8bd90a322c7c42e8af497b356ec5ec975110bb0c2c42e4bd9985a601c57c4b5b95ae2d6c86d8cfe96b7436c6824ab58d56202c82b88130dc62d6c55a8e9f1a16566c6d34ab599322ad4252851926662d5a5adcd2d21b631a256ec22f2d292aae08885732dc6103444293310d0a06dc2e886ab1016415c40986e30f3e103c0208aab19922b745708b5b19e62f646f087331a452f665f0959b17552d6e35588130f3e20343b08cfb22d62b5a570cbdf1a3e31646f08d6495bb06dc0208b5b17b22b8456e8de10a322c7a570d5bb15c23784ba84cc98d56204c3718d951992367c5e487331b35332635588130dc62d0c664861f2a2536566ad8d4f1aae187c6644cf3970631743998c5895bb146456e4ae18a322b825ecc51915f256ec57a4b5bacda1464add8b2e95af30fc61995bb18752aae34286ab10261b8c5558bcb1b56369c3998d5095571a1435588130dc632645558dd317b21ccc6e74aab95ae1464c218b5a944f2aac5139843152d32666ba8d711f92357a64bcc9709ee13ecb834c97a2d6349c2808d0a95af2b5c28c8bd8956b373cacd8d1890bb56dc1d3825d192d0dbe1cc836f0493070c1fd41b78bae06da116c1f12f9a09dc0129128836f08b41798249045a2ad42e88b19036e044415f80ef10ba103444288930482535258cc0431b2a5b4a45ec40d11792ad60db8331956a5afa0cdc3310a32066a116c22d049204440778b1910ba3e0420680eb117908b61248111008232641168f810b8632ca64cc1b702224dd46798c9915fd2ce61b78b38993358bca2396be86971b4c1b681d10ac2157424684c5019607341a5825a849332641798249193206dc08882bf25821034a9e88851b5d37d60e593629bb7517c8b68d9581a223ca124c1b71b2a326416886a7045a09226ebc2412e91365617f8c989afb1b4c2b04c99836e04446be83991932184c14f82a703e20db412d80ef26a932660db8d7d0222326496080ef081a22146ca8059012209cc075802b1b5f08bca6a4d95881a4eb412d4d7d808208b4a4192eb2fd908b60db822c99e7517ca6596be99cf14e4b07849b0cd932cebae937f01e92ce659c825a99330db40884c1786da096a58cc36d10390dee0e89740836f0dec088860b0ae61034b718885036e103c9988f81182e095c1b78b1923f658ea60bc1110ae60dec20696e3110a06dc20793311f024dd458c4b3986de0fc409d942896334cc457fd72106c506de0888573081a5b8c442933106f6182c02094f90ba20db40db8b1926ce2e7457f836329ba0544077912896335b8c60b944495ff0104088860b2dc615cc1bd840d110a53e42e881b702ae0db41e88b9d04b6469cb2541b786da1a049988b192c160bcc1208adf15fe506c0db4b1986da) (ReplayFast.packedGroup 6 0xf442bb827922be204c3718153075e202c82b8515181e234446a809d0626308458192dd21c65f2c2bc86170a3a314ca49918322410ebe1d7857704f20f8462e8ccb1a4618fe8af880b0ed620343ba8685076a4a7c56643e18a2a054e8af880d0fae15dc1f08153265218fc34285710b0a1b5c07787e30cc25ca47f98e128daf48f428380ef21aa29a231fc57101de18fa0a9c3e1075e457c405876b20ae204c371880d0eea15dc13c83d10dae054c5558cc31336265c04e8ad11a352aae1d783e10aee1b5c0a996b122be202c3b5880d0eea09e45558cdf1a6a2b461da8acd9fe643248ee4aaba2be204c371880d0f521f5c34283d10ae2055c2c2860d0fc648f42c384a5260252642b192990c2e188c84497c70bfd1f8e89c85710c1a4b041798399053e09ac9cd4153a2be054c40546d787c20ebc8af880b20ae204c371857704f20f4463988db11ba02746398c1322be202c3b5880d0eea1a1461283b506221f8a2bbc3e10aed18fe2c294db1482141c91e842b2a8115de2bb86d72952457c40585150c7d1b5e8af880b1916145436b463f975645f45cb4577a2be202c2bb94a9175e45f45cd4577a2be202c6488c8a87c315c431f82f3224e20741f0863f05e60ebc2b89127136a15dc0cf83cf0122295626280428c7f0ebc2c2863f0c2a54442b8463f8ae2295417e82ed0c7d295652a857125b2072c3699127136a1574021819f0976216c6fa884b0e2929562b883af163215c496c83af224e15dc0cf83cf01220b1c1678df50e2b142cc0081510c0e16040154577936a4b6436990fd0e2a29521d7d3b70ae20e645858aab075e15dc2e392dd22be20343ba8685159a52a494f94b0959b0c4c82391228aef457c406876119162b348b143afa2be20343eb83af29524ca42bb4acd8b0a322cb88851529522e5a555cd530ae127de1938b80933b0e8ca5f47e3ad5e2b643f1833e8db70eb4a7a441da39e03d21c7d1d104390b1616281cf8082073c15f838f0db6315a1c7c041071e0afc0e7841d0a322d5434486ab1016415c406877515e62c74498d7cf29ce4e62441cc63220a31b220ec04108391f1e12e8882883b073c15f8b49083a1f1c473c8e711af14ac78e47c7839e0afc314ce9d2b31107615f81cf29010e3e02b82bf2e02073e02081cf22be2034a4192e92fd9073e1988571071e457c406876100ae0afc4ce81cf0c1a1074314916b12622434b5f896d135e273c2ee949f06362db48c1462991ae30841d3890d0ee226bc30b9182883b015c1c7841d133a457c40687d70d0a18a43e341cfa2be20343b083a12ede2f644fb81cf22d62b424fbd15f102e1e24a5482db22ee30824cecc3321aa33ea20ed15f1016415c40687d700ae2c9c576841d0c1a2c5c4398586883b107457647c7984228f40d392de871f010419887c7071d220e30b96c68f8f43543e3487d8af2246a439d40b074e43d23e3c5190ae221f48af890d101a1f5c7f98587163e158c48d438f933a1f1c13c88830a3221dc439915f074e4b7c4068813102e4f1c3b887750dc61e2428e848702fe185c8bb850f01720ac4a99814921e226a41c7909724ad26762f987c700ae0e8444186850a320e9ca4181cf29ea5dbc57c48838a322b9a3e3c0570ae21464441890d1fe62cbc350949f135e4a9a372c25d2b6d15c62f985710082303c34586ab10161b5e8be8c208ae3010434285190ae22b9434586ab101645f4573435b8082520a02bc057057e2d242f9835a883b52a456a435b8082015ca41434b8aca52ba0aec4a50b0e1a8411a861721ca111202bc15d083a07441b6834b00ae051cbbb810f22da517cb5f84bb091a252c1ad966905da2ce21a5c15d0dae10746ed834a883b0afc0ae87f5083a520436dd0d50db510760ae87f5083a17ce3428571a2be20343eb8628883b107435092a686d31b4c3518533081603d4012801f01ba0da44ce853113c910767f990a887d707441c086d300ae27da0aec6d70da605741c081d122da517c24696572db62dc20aec15d0b9a2b321f4c2fd05da029c2628aaa82bb0574bc08041031b5644166415d8da62b5c1f4815d0d0a1b5c15f80411e3a147450586ab101a202c3eb90570d4e1a9407a95a90ac6161c372818d0a321f1a0aec6d315ae05741f4c1d12d1505761f48ad71f3e1b5c15f86d3083a114c2b0980d03a615c476d80410da60f4435392c10a5a17cc07a80a707d6037c1548fe91ebe05748444ad78dae0afc35385e087d32b5c1c086d7057e01041f443e18da60f84b4543e98da61a9cb4683e90be71af430a96db0d4a03d406f85f32b512b5e1c08acd857e2ace0208f248427008c1094aab8da650f2554c041239529e605d9074944f518c9b74a1587a228524edc2012051214697e84089013037c4ed4805acea4f1a0dec38103791b5e15f832a8c7f4b6494a863e8cc32acc27b8505155116de3068ce48aef0e645858bb48ae31b5cbbd8d7c873b121c1ce44f385a2449a182d69f083d073e56685191705014e25d8053039d0afe2e1808884cf4b042b8422da582246a0fdc5b709e5066e243910c822322c428640898bae08b40cd81b70d4e174436a809b0112066c55585d102224b040fd93a702e74b0445e4089881a5b8c0888885036e1a9c116819b0ba21b5404d85730c162e744158aab1126009456b8f810d7a15fc2608157103e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcb43698af50bc242c447541d383820f0c1e0805703a643342f080a7096e14b492941c180ae1b4c866836d03820fc417f82ed0ac21574420819d2f8617820e0c05706da070417286a1046a5f0cad2811a85cb423c02b81c1219a0b94196c2ff0bc10b96369836d245e4b14bac82e506ba096c8e7811a85cb08cc053854f0bc212dc8d041a99f72120c7e04057a19a0db41e880ff00ae055c1cc81a907860b942f0859b0d4208d43f1832d07f64d5402c82fd04a2592a1fdc36d1ef210dc7df8e8107f602cc179960912323f7c2398e4e886f05ec0bc8f2d032a3d7a1fdc33918b65792196c36d1f7e0f4419c83e31fd20ab411487390eb25b747df8fe9055a3a0412d80b505c209e410e42e587860f041cc836d0da20bfc9248c4d014e0b94b6e8e8085cb11cc7f486d10c920f441728fdf18fe1b441fd90f685cb02d401a81570672018440c82ab29363efc3ab875523361be43d28f2d00e2060476d81651ebd06a61b6873b28de178202bd0cd01fe0db41e88339086e4d5476d82e507820f0cb5e8f79015a015c2cd86a1046a1f8c7df81a904f20bcc7f482ad132d06a61b683d1067209bc7ef92bd0e721d64b3d935880af03fcb5e8f7926aa3b6c1e885e10da20bfc8888af519ce407c0bf832d04e6585c0d4825100ad0cb67f4832d201e00ec241824504a23efc7cf82ad21050b961b680ff26aa3b6c39d85e10c920bfc7f483f1015e41f417280371e5910de86680ff06da3a0401a877d0bc2192436882ff1fd202d417283c3086e2bd46738f1c886f291c78e42e59fd20f4480283f1055e28ac8488a4705ca10dc80f87550eba403c0c5847f09061afc80b92b72042191c7ef477d86da21d239dc36d046a3efc35087e30b360f4419c90052f86266cb52819505e6582439d8f5f0efa3f7a607c313229634f46a18b531a912f669239179054508e611c82a2940b0444ad88a04971b5a0c9d4431992fa021a098c13106312c5e9549085162d2e162e185d72922184c10b912f046608bca22882b04ed109eb178427135d2de63ad829c96271a8c5894b679c4e2d9c7084b6d8926157a5b3d4431bca37fc71084a729552d8620689ae96b71474ac74b3983a21b4c1bd83c1096523ae05384b711d64fd2512ca25144520ee34e8c668a37262c2e181fe87d3170c2ea83e92f6e18ac0a4883b0a322de45ba8b2315f6146c571483b98be34946f48be31bda146e18592ce87d3146c2e185730c162ad41f48aab01ea316c012883a90bb182ca88451b83a245b4a2f852d10ba0fa4b2b867b0a36027a4cec9a90a7e4ffa41dcb9d28ca22da40ac83b0bd11f462cc82be8633140486588150fa24a8c4ce831884ff09fc7ed485d881a221442e4b0d92ee0d845868e90966711940fc4b2f8946378a596c60d08ce1b5c2bb49658a2e0532216c31b063a4e6c07a43fb885a0e641fd83f3038e0f044b24205840a5ec23b2c4a52ac90a263b2875f0ea2452414495692cd52c4e18e96429117102c3ad888b005506a65f98a3303522b8a4b2c609014e2594a2681f895eb1adc35d83fa95db55d43624add8dae14324a9c31b15e918e61e1836302a206c41e0895308ca119c053802b045e18e24a9c3c306c60e64585850d0dae1adc0b183fa8c730e645858041189a015435b863886d301041b4887595c203d238ac9771e3a4d2c523805904550ee61db83b91f1919e6a638e18885b0e641e19360865f0cbc2c2842d291e1a8c303939b07322c2c2f04607863608bc84292b92b3910b6a47832f085a16141cc8b0b008225dcaba85e127360c6c117858115ea0d749b383c106c6052490a860700aa08aa303c3a3014e1194286851d10961b1430388230eea254c9818aec8c732b7c38a825a89af532470d432f8b0a0cbc350804113164a9a197c6a10af21a0418d85cb09ae523cbd5832f10fa246421788752f69135e11a86a10af21a0418d95c50082173443e80f511621004be285bd2b6218e429c442d885a176c30486d120ca16b2216c04115ba135c1b497570bbe10b21b4c98b06d232ca26bc041219a2b2c5258ac5155a2d842b295752eae5644519820123ee08243ea8a7320ae19e426b93fe95bb1a842e585792b8a2c4c56e9756962708d402085cb14965d5cac885cd14661a842bc868106362b2c54a932b0ff22cb430b85bd2102181c8528b12965b4c045514977832a25dc1b1442da37e10b435b89bb0362100c20086d7263d2c4ead2835d032a2c4a590c11513752b8618e80dd15c12c7eac1926c963315949734a03965a386c5018dc8962f4ae45a54b0381d226bc3ad88852c692bd6105963495e7375420c8de895db34e4b358c7495cb493c362412f825e1414a704ae1846a51a24a9c25d20c2254c1c84adda5a6485c20189ba95b30c6cae14ad7af0e1fea56ad3f90625276e4ed96ca95a309ac2bb4acd80d201941514aab83824dca43ac8630a26479443a499b846a1a841f897c32b4a5c4a4cbd09505c123460349114911708bc55c47e3804a0c6c11795f88e2b07ac10e46d7911617fa31fc041013915deb06885084935b4c021848d097637d40cc89e50492216c167871487eb1b4463f43e18c1241921d7d10907e9092648c83f682a70e641c08248813b15dc13c857102a6027428280ef0a2a28f4529863f14c9027604e915f101a054c28a8761216e45ac647409d8ae2) (ReplayFast.packedGroup 6 0xf041bd81cd12950dee2af8493014e0d86028807f01a5043e007836d07ba2162007c6d306da4b14917800f06c210840e8837b0d760bfc17689971336043c48c892b03f2252c5b6492b9256126c2af499780d201ac6eb860486c30db4020818d003e025408d83612f864bba007c00f132d266e1b6942906c25f0c5ce400f86da044c0e8800f028d265e1b6924d06d125fe998818c8443071c05341878b8651149df82f3042e061c1104873833e216a3f1c8731b9225fc6ad80790fc625fc6ad8079189e21cc6e4915f101a1d844cb81fd22c634524cbc873057e37224bfc97f074e34524bfc97f07a221cc6e487710c2e265c6e2893300820974bf349978b86370a4bfc8731b9201043f1497ba81a45aa439cc3d10e62d0a4bbc10125ae3a0c3b7851d0f0a496a439c6cb0baa21cc642862690e755dc65e8d15234603bc549481986120eb4861457b8d3610342bd97988fc7313c3f18d9f1b7a52a45ea86850d56202c82b8bff1a2a183443985151ab656446da47e38d0a36f494f8dc48c4f189c3f146e190824512313c6e11b4a17443134633876a5dca313c6e11b4a17543138dab1b5a18cc6d3915f1016415c40986e30c3e1dc41d1950910323544615899d05a2449c6d148eb84be4cec8b548d3842e0afa40ccd0b0c6654241d38819124e1b0a40cc6e11b4a18cc6d386170c3e18946d58da9126609742e7940b1b591b863198da71a16206444586e11b55222e1d38aee8dc325ec4bf86331b4e54246858819056e176c6d642b7874e4b7ca0594a90ee24f1c37080b902fe0adc30f94569033342c18586330b0a54246d3897f12f6354440c8dad023e1aacacb94a9101a204c0fe8bcb06da1dd43718397077236aca37976305f50ee6a04861f0c9a1dc41dc94b89033342c18586331b4e234c2ed8dab270208041c18bcb11162062469cd0b0c66369c1cb8bcb113f080458c488b8c661b34a848883ab0251022a4d32b0a912066bb88da88c67172c31947e380823112319c6331b56220c13c87e30c2e25fc4bd8dad0d0a52e43b894070d560abc0c588130dc619344458f8c8c67220c2e18da50fc6185c3198da90b8a36b434288190ee21aac0fe880d0fd2549c12e82fb1aa2222e1d38d0a91072f2c0208c450b863694a5485cb1b5921d682383b527891f8e2e58dad008231143f18bcb0b8652a46d2484183fa0afa3f1c7e30c1a170c2e58dad0fc648f435082350f251f8e2e58dad0fc620642e18da4903336a42b393d28fc7172c6d68da903fa0afcb588da48efb2b3c72f8443087a39723abc76922d51d566ae83a71a2d1cee93e8d168e5b58e46184715842200aa374d78917491b9608d889f0231191e2cf848526b918e601d806308fa1c0a1b8c2ad06e1153e06e84b7a30e26da259d32513e111fe31f8048811b3edc73d90011daa0234804443783d6010410e43fb95864ffa1f4c6750dca4bb21f2d301261e163a197c38124e90bbe100804118350b969ef87dc853713948424241a56a01f414d906e815f02bcbff423d8dd23cd2106d7f311a5080e743843d1d11020604891f2806700cc0c680810d421f8c5708202810300cc0c6808101fe178419c897706ba207c8e980a105de01640ee95e4810300cc0c6869d0fc61a7404080eb040725dc08890cf06b90206bae80f5110a480a019c0810d4e3e041228e81006a09047f4823d046a17840c6820304f21844019839f054e05bc0b48f791ebe199c35e843700be406432c9533204100ce7c08f9f1fd23a0419c81d91ef25ebc019420381021a9c7c08245047a3e7c1208fe9046a17843248233045e080c74080b501d6218c80b8a0504de40849498fde840708f40e7403392ee03d438a8f2d01aa00ca040c081031a08342ed82f70c2208d4101822f073e03ac4318b0d140a5744c08420381fe080cbae8435201d083612280810bb603fc117821d1f3e0cb4a4b89770a264854115420381fe07647bc8203140e1cb45988a14810302040c68233046a1784120823d1e4a0e7c34e822f01d600ac58681e9165a05a431541d397e214545f04081846a08f41208245046608bc137896d03a655b44bb863d0c5648540b4822b0101074e11a85e10d3a03ac0d88b9d0d6e1ad2040c4c1041a28947f380811db1063602b840f00ae1f4402b836d03a6262c02b836d031a074e2ea836d01fe174450189c0831b53a42e883e880af0db40e086d300ae262c0e980f5004a03741ae83c1078612cc1f184571316096c0c6821c83a70db40e080570466262c36981d307864de44f241d384824b141b686d304662aac91680a68383015c22b80570b9a070402b82e507f60f942ef82f305fe0e8c1e181d320ca246430a84650a1a14749e3836d065e2d9a1fdc36d12ee0d72196d6cd14650b9612081c180ae177c1b682e50bba096c0fe81c10786316c0e980eb065a0fec44586850d5620343b087d707860d8c0a483a306da18e460783290b1a220a1fdc5dd04b607f41d1822b161d0cb690a836285cb08bc02b939b03820f0c0e9d26f06c507061b683f126ee015c117939b0bbe08f40e7948e80af074c0e080570da60b941e089d50ac1074e1b681d300ae1b4c17281c1065a0f74a44432d86da1b4c93a86a10fc608d410e825a85cb423c0e0805707c6072c1b681d3046a096c910909f28d1074e0e08057219a074c1e183c106da)) (q (ReplayFast.packedGroup 6 0x1e343d997ff0096020c7d783fd2cfa3f0a008c0c11ed605fc0618fb30076033c7de8479082a02a400884b1010619247e1810b1f5e5ffc03a87910095042eb3e86410b5e4d3a03ac0c11ed602fc732841500121172025c415019e3ef40618fb301063f0c23c80a90962192405f8e650fda166c2f8401181823dac05f8e650076033c7de8479082a02a43d887ad0f2201d489a804b22ea004409197931e9a107c266819480eb030c7d9809305620aac7e18faf0bf611a4014879480ab3f0408580551f76101c03a8eb90186068a03acfc1021601547dd840700ea399406481a39f660ac415581a31f8501d60678fbd08f201d47d980cd04e101d620a80750f6216c637796a084e301547dd8085019e3ef423c8415015209c437586f50f8a1ecc2588529099a188c21c85b91f8509c67b5802d082a117202ac0cf1f7a11e420a82710f621bbc02a8fb3018603340648eb91ed63994016845dae7a3efa138c415019e3ef405484ad08da3ae40618fb300ab0ac402a410b819e3ef47e0847900023ae405f80c301823ecc03a8e651ed6033c7de841501521214025c0350f621eb437791350006012a03ac415019e3ef405484b1010619242d88fc28003033c7de8fc108f202a402e80011e2a00dc0c487090f9614a4026c4d31f7d00060678fbd082a02a40498091011600047b580c7021639947d9802d009a1bd43d9808300ab5c8c7e1400b9cca00b40678fbd08f210548e4400180ba033c7de8fc108f2105404886f3099a26043c59135006a00040058e6501923ecc02a8fbb08da01d422e8279050209f42f18f9104e23eba02ac0351cca01548404981882a033c7de80a90dd61eb4256846d1f7642047df844f1cca00b4b9d46f39f8205fc02e80cf1f7a11e405487c10342105406780351cca01542ad8980882b033c7de809308763efc21e8fb90802105437985b4882b033c7de8fbf088639940648fb3087a3ee4b918fc3056211ec21d80c71ed6153405f8eb900ba192c05491e31e2a00dc093817b082a4434236865b8cb63eea379c0cf1f7a3efc2218e65087a3ee4200808b110a031c7b5854d0192156c37983f109b23eda379c08f0122022c44283ce8687100cb3e846908223ebc2f18599250a3e420d1d67d1f5d033e06280cb1d72399437980cf23e9057eb918fb8819f068c7e180c5019e3dac0af817f02fa05e40bd8fc11f6e3d3478a83432439057e229815e8cb705642858f4c82bf031475c80cb1cca068c7e18fbf0de21ca40678f6b0cb6130429d815f23751d763f384af04f209f47c894a31f5d16c62d885f08de7032c73280cf1ed612160958fbe834703447d982b10196399401a80c51d7200b402e80cf1ed602a44ea8fb9090a3efc220973d0dd61bb4379878d23da1e9437c875d1f6e05fc0bc817b1f823d3478a89e51f2246c414081a293cb038c04589e5099a13a420f83fd136d2796071808f011647a411f84b786b212da4ead1db0896100483589d50a5613042df841093ab032c73280cf1ed63efc26680d11f660ac401a80c51d7201740548fc10a8a121c0bf87c093831a541d6861f2975267612f838d8c360e34bb9877b0cde20a4936499b8c3639b4a6148838d2a220a4aac3a725e90e2e18583a70c4a15b4955977310461dd41c597ce92831a74ad0492b873e2b448d5490f8ace4f6c338977286cb22141b24887ae8e4652425c21705cd07e60fc8d468e87452cb3581fd0eea0a7c3c190d083f3243c190916b03f2363c1d38c830ebe415c8a4966b0292250418bd61f249e2bb2129c5f120e64ea20fcc1f91a8d091e93688270dc64f6ca968743142107e60fc82470c260e5c129892b16e9094e0fc82470c2654444a0424783f2091cac88940848f38841238e2912aa33c4bdb8691076a1b0c41187750fd255ac22c96650a25091e9db81f9862e243c425899b1c0a0c84710957112aa33c41848941039630040778ac5020251743af876b25ae0e8c0fc924d224e57fc1238253110e3bfa4cdc94112aa282a425c941180221744258e2890eb1a4443a495592820c5c0798c830da6072c0078e2912aa30044cbc36d24e9255618b884b9a8e45ac85c884a9257145c64a8e16921f0104641484b8616097cb65838d02920e8c0fcc1cb0732449c0fc8174897f2c84993435fadaa4744a9d934c84072a341af8202841b08344aa442180820c4a1eed06901de489a1e1c43b2ad90e5628a8a4086f71844487436f986e31cc16d8b8686d3317c28a8c7486c30d841b48e55087a395a1b4c43f08823e221b0cf831ca6110c7c2435f88861104812426d95362a020fcc2f305fa4492087c0412dc6043c0fc818c821f043c1b68b8483f3043c4a996e32ce2009c08796e31605043e087860b0ae65b8c1b685d10b862e740fc941b041e0c6cb1b826d06c2182c18d96370ae609b41af8b3286c3246455d435f93322b720fcc1f906da17442e1860b0ae62e7445b83c12c160e520fcc60b0ae60db42e895c115b2170c45b410fadc60104415818c801f0db4020800f021e06344c58368821f003c020801f25b203d2007d2c103a25e0400783c307821b4c1b6837b021e0dbc57a81f906be157c1b0884a86bf07e424780a700a212fc2f88b6b06bd0dee0e886d30ac20dec00783590786043c59c835120a60f0490296790d010dee00783c3021e0744369836f2f02) (q (ReplayFast.packedGroup 6 0xd4426681190a52048c3e5872b0365006e0678fbd000a3f040608f6b0a8e02fc0548f152f265dfc39386ef009d00167df80751cca02fc75c800300a63dac047800502ae056490d8f4c800b006c03a8e65017e3ae4001800500a63dac07080cf1f7a475c39587b300e6035420084031f723eec236891680e7033c7de801b00a63dac001800501c2153403a8e65017e3ae40648fb300e61c92070c17d02f63edc11f8f1481ab02fc75c80030cfa022c0188f9101c25d7a00dc0531ed60014001867f0cfa023c091812700363c5203ac0531ed600140678fbd0126035478a8fbf01c601d47dc40e389aa1fca06ac003000a023c0728121063608fc7db80531ed64d347df80d502ae5afa06ac17d019e453c7de4053800a000c33f867d011e031c73280530116024c048885f1f66023c42b8eb9018e3994001867d082a033c7de91b30dd61d0406a846d1f76100ca7f85e301c200ac4db81f71f224a147d740738006024413c828100e5035620a91b30dda1be400180910fce12bc13c807384fa3e447d781ed04dd014e091801b165500160678fbd000a11ec23b815f1f85013e73284152309001600280030cfa022c02784f108022214875404f80060d4487540098de24612002c0930122022c7db80091d7200147b580c710be3ecc1578011030648547a640119cca00b402e841501521bfa002cfb70342001473280c907e23efc0028e6501923ecc1e982af02fa002475c805d099a000c20a80cf1f7a023c045854d0022048c0938f1509ce0a847dc888500760ff4182401180ba2a744ae895100a62122002c17d00123ae402e84cd082a033c7de80a9006a00b47df854d02560014b9e86eb0de21c2c3d2872907525bd48dd92ad1e9a055c90e8f148013033c7de80bf018603047328fb31ed60f4c0be804f1f7d00162a6812b232e5cf2001c415019e3ef405480111f7e002473280731d72030c0608fb31ed61534095800301c6001406a973d1f6e1bc41e9817d2ced038e23d847708ea3f0c7dc8fbb09ca4cf206ac0731d723efc0048e6501823dac09580cf1f7a15340618fb3002200148c586490c963f0c2d591e6800b000c26680731d7203047b580091cca00440678fbd011600140178f9101aa3ee43f98f1509d2153a06ac003099a01cc75c80c11ed600247328fbf0022105405484e71e2a05ec7a440039f7e002473280731d7203047b5812b019e3ef42a680c31f6600d420a808f011603547dc847701c63f0c158864b010608948c587ad1e2a000c01791ed23d23e447db80dd096d038e0398eb91f7e002473280c11ed604ac20a9185019e3ef40398eb91f7e002473280c11ed604ac2a680c31f66004405486f10e52038cb9c8fb681c7024c047974b0ac21b4c8d440d5812601d6200844d086101ce06a808b0126004404880731ed6217c7d980091cca105403a87e704f20a0413e8f9103463eba03ac0d50116024c008809100e63dac42f80091cca033c7de808f02462cac62d80dd09d2139c8c389b700ea3ee206ac0cf08de3ef2039c0091cca00b47df8011082a033c7de854d2e7a04ac37686f10dea1be439487b32dea3d3403980af88da038a039c415019e3ef40548073095a11d432d400980123ee40498401089e16d2004c0bf1d7201740638f6b01923ecc7df8011019e3ef4054808b001211b47dd94cb0a163d340ac8179015e053406a80d706663c5427481372e6102be23b803b0a9a1c7c38e87190f661c1439196fb05ae06d2004c0cf1f7a11dc0638f6b1f7e004420a808f122e1ec43d787910f4e1be40578009083e133426a8f15026e316a057c0bf1d72031c0578f6a80eb3ecc7c8807522f612ba085cf4d01c7142c7dd40af815201cc9ca865a8023033c7de8fc1002201562a18fbe80233f0402a8fb900223ae40858f6b018e012c0058fba8097012c0668fb3018e399402e803b019e3ef423c84150152024c047808b084617dc7d78403055611a42f180af0e8a44ec3a486ef22fe4d448d981851e2a048c7a680e30dc902be13e82ab007609940f088b10b6202bc0c281891e9a038c78a410b8096017401d80cf1f7a11e420a80a9012605fc08591350e0645fc3d68271227612b4732846d01923eec7d984570685042e02580cf1f7a11e41ac8e6501923ecc1558faf02161ebc3d384231f760ffc236845a8847100cb3e410b882a033c7de80a9095a12c4236864902163eea1acc0cf1f7a11e420a80a904e21ec423784ac84e300b420a86ef08b9012e7e1804b1f66032473280cd1ed600ec20a80cf1f7a09c431187130f6218bc20a808f0f221bbc21191ad2366133478a812318b509c6732802d1ed601740678fbd082a44d4375845c8097017401d80cf1f7a11e420a80a9011e0ac4325808314f21ec43d68f6b0dde1e94ba39175018e01d40c48fb71e9a39940058f1523663eec071812302320d6484288b0802301547dc803b1f8210540678fbd018603047d98f6b00223eec031804b1f860ac43258a7880973f047dd83ff01823dac0bf80c31f6600ec0678fbd08f21054054804b1f5e5ffc3c8841f09a23efa025cfbb017e39940678fbd009601d414981a38b3210da03ace6516ca3e42025c0cf1f7a11e420a80a90dd61bd43c687b3231e12c42cd86490be100460608f6b02fe030c7d9803b019e3ef423c84150152004437586f50dde) (ReplayFast.packedGroup 6 0x14ec001800102925bd40ba87270d721bbc8d9843b0ac23efc2ae8441091a3ee4027c4c520d616fc88e40358096055c00481630376072c7a68035009e3c5201ac003030200d42a98fc11f7e6014386871b2d0900d606b81811cca02ac01a805d00063ef4041870b00a6041c23b8475099a3ee47dd844d2101020e7de8e6500061bac00591b280a70604001870b0e321e9488b814b05520ecc19c83c51f6d012e004800100963dac0e28ff68097014c7de8009009600047df81570a76000c0398fb9087a11dc00a8f15026e3fda00ac17b2efe135400a872280e7113c077805880a703bc834404b816202b47de8f6b038a41a200ac78d0e16107c00a8106803702ec00191b30dda1bc437c872925225bd408540098006014c7de8fbf00e6006c7dc80091e2a01540418e65016e10040258a8b01e203bc0a38c471676068404285090f761efc38586f12d2246cc79190ab02c1021626684d30862125c7e0404b80363ee420080531f7a020c73280b71f7e01cc0048f1500aa000c000854d0a863dac7e08497032610c4266804b1e9a5a4484586f123663c8c75c8f9100ca05bc14d89af03ad020e0298fbd1f7e01cc00d8fb900123c5402a908f1ed615344c2817b017600dc200825723823ecc7e1808308f60ac436e4055806e00042218e6504a2095cb918059211e3e447d98fc301de3dac23d82b10c9605ec9dc91191d7100260398fbf00a63ef400080090886399409b805880133efc0298fbd00e6006c7dc91e31f82150c0018a8b026e143473290811f7e014c7de844300363ee40398003099a139c7e085431516142409a87bf00123daa00dc055099a3efc0298fbd08ee104c039800300024b0400d8f1509da14dc29a80a7055208947b5908f1cca02dc17c8f4d0097058c90c401ba58201540398fbf00a63ef400080850a9a150c7b58fc1211e064c00d8135220e14d475c81dd0096029c1e08364810b01542668fbf00a63ef421e807300062a2c28481370f7e4d7c73240559f7e014c7de843d00e6189c26884d500aa3f0478a80e901de48840ce91e91ed615344c3899110d636c429c849309363f0c312861f1b663cf43f1407589aa015409b8f1480e701cc21d8fbf00a63ef4001800108ae11347328fb9005a3ae48de91191ed603bc2a68055154900b600191b30de21bd439487b3005a134426a8fc11e2a48847b5854d2dea245c0578f4c805b000c8d986f10f7e1bac38580110a123eec2a685431ed63f04910850b005a3c52039c43b1f7e014c7de8003000213342268fb900e603bc0758ff7081639949af908b0f7e14242a685431ed63f048de819302c63ae47a680112d223eec78a806b03be1b92039c053089a3ee4266843b1f7e3ef4001800122323ae422b8e6526be004484587bf1f7614242a685431ed63f040c9850b03ae3d3409a96911e29015626884d51f82550c78a405388a600048ea8fb900763efc001950f0102130426195d512961924239848f1f823eec7e184d10cce19a495a8fb31d720ac40088e65211e01341288f6b1e2a3e440bd93b8809b04dc834401188820042016d6911e9900468cf91b28007000c7b580111f7a01347328b2b2442441c351802d00a623c4899405380063dac0088fbd009a39945959221220e1a8c01680010246063c06e805302e2155c2a988f109d65eec07c919280a7075403c80f4809f587c910402d80223ef40018f6b2646000409180031ed600447de802d1d7201347328b2b031e014c7d980552442441c351804e80ab10ec0558649097212d40ee937107a21b4435e83f30caa216c5074053809a39940018f6b1656063c0088fbd0246000402984b90cca19ac0eb906503b9014e0018f6b009a3994595922100223ef40298553144d014e0018f6b009a39945959221220e1a8c0088fbd009f23c4263404d80223ef4091906880230044016c003237a3daa00dc16f22b201e484c40118022048c0008b2b1fee3992008c011000648847b5401180063dac0c7812305422c4c26680031ed6063c0088eb9024600047fb804b003601a40358faf1f7600b40ab81d501ea0f8c18a97b2805b399401680b1093a4a4422f86fb1f861e44b918fb904ea26ca025ce65005a133424e840508061004af88fbb1f7209d43c790988037063c88783648023048c0008ff70022010475c80b100063dac732825b005a5cbc2cc86ed0df22cac910910721321a8c0ab88311551004609180011fee3994005c4431f7d001623d84791f8623847e04003824612147328ff700030014287800102ae000c047921a8003033c7de80051f8201540278f6b018e006c75c80051f820044042800100163ee40258fba8023033c7de8415000a3f0423c801b1d72013c7b580c71cca03347d98053000614a4266804d1e2a08fc7db82af0021014e2d887c8809f033c7de80051f8211e400180a9011e151c0bf80531f6e013c78a804d0a521f2c39581b3024e3efa026c005009a3f02029c0051f82033c7de801b1d72014c48a83d31f66032473283e71f7d014e0028fc102fe033c7de854700ba11e420a80a90e461cac3d98713095a1afc324846d1f864a1c7dd85fb056a00043d2803b1f71006e0678fbd000a3f0423c80030152023c05f80c3018239947d98f6b006a151c00d804f1f6e0fc41e982af122a1c8cba3855b12bd013e072817f047e)))) (q (q (ReplayFast.packedGroup 6 0x1b452480551486172c522814b0d36258451f414b826a01b436585cb265e28d45228a490e2e28e41d691892b0e55920a3c61f069654143264055826a035451d806d149201542528a3c826b292c0298a4300da042c52440d580da29242ef8a4b00a6042c521406d8ba2290c02985db1495015636585d300aa01b42e08a4480db28fc347864926f61474bea40558ba620fc2e08a45146e55941da95291469014e353813500aa1a9c51b8a3900da20f441c805322be4f1c8608817090e05fc3c49177147a0ac405c85150a32443202ac055276e292202ac0d5061e015206ac6a7146a18fc024868b14721aac406880b0eea415c09a95850032185c51b90af1489015652086a7107a20e48af88170f12015451c805300da28dc3108623278e43041ea817f017203540ab910c80ab003c02a4135949628748af880d0fae1fa409a83130ace163433b8a490b8e28dc2358a44826b292c09a8a390c7e28f428a800f148104d650e8a4b0d0a20f441c915f026a204c40b8a450dc61e2451e85190a2a171c52482db2a0e188431194f5253216741d894ea826b3fcc52540539496014c51c410b835a042c2eb8a3a8217457c40986e3147a129415f8651026a28e408583db062504d616d82171439042e42e839481c71a3431280e2820f010462840f98c4a0c4a072d0052002110473d40e38ada20542d140e1968a13f45ae40d5a2be20343f487750fae0e9c0168617278e14740e781fd0a1e14340a484592c26495c33a830704ba1624a40893329f20c4ca2d90a8819f2edc1d38bc681930bbc67540c38aee0c4c8708c248183010460c40b787460f62059cc5d010a547204ec6a301de10b4075932906660c4a042c085013a5e0c058c0ef2c8d02763e88c7b013a23dc05880ef12fa15c2058c09d0fa231ec34280af0ca6021447b8a490a0e1f8c216842a815f4a7c18940ad801e0c4a04ecc8111ee027406f8ff318f602ae15f80a9881a530204ec0852c3e562c7f9840f18f5021647b8085057e027405482670156587c287851d280e185c56a893303d62d840c68c3f074e30b2055cc5d010a0afc865880d0fd2202c82b8c81015a185c31e80ab004a2ad432280a10c16439ca888154815720b428e80ab18b902b605689670a1a53dc18940ad88b2142ca2d8313126607ac055c5772c8102a6865880d0eea02143b893c70c2e1474287814901522b54499825d072230b2054c5c301090276042809d0da65b6c6348c19185a5d341da8a4901de103c8b681d128be48649168af906d613148758f64813b306461f80491b32182c2b986170c020974681408598f6021460c809d187e4144406880b0eea415c9da83ad0a3a143c4218c2c810b31ec0428c3f0d5e20343ba944f0cea30b4be994e72c25021662e88f70da6146457c80ef2fa2015a041c0df02d203d203ad413285901ce12f890e80e30e9c487406d874e28da02ac3130d0a457c406880b0fd2415c02a929f1485015602a85c314890156131831280a700b451b404f96ba10645a2404d955a069c6bb404b8d0e223c2d2403580520872016c3a70ee100561d3861b0d1e52ea008c44d2ad9002e12f83110c65002607b8384800b56cc7b940038bf6418a000cfbf0016002429d8003000a3ee400a8fbd244e3ae40008fbb005a00d473291b300221bc426884d50e523f0478a8553033a3dacb7a926f1e9900d601680051f72000400a8fbd1f7e002422a804d1e2a135490b8626805b00147dc800b002a3ef49138eb91f7e002429d800308761104732804d211e094412b8f151ed63e447d9817b00620a040ad87251f6e0564b998f4c800300547de80051f723efc00080351cca110400080151f7a00d4732800b244e3ae40028fb9000646cc37887290f7e3efc004853b000659bc2848f15099a13449108fc10a1600b201ac455292e1744b6a4015800a0052016cf4d2dea3daa00acfb9006a012c7328fbf087a00540168eb880973ee47df843d00ea115c3134035893a0024295801ba6da156a002cfbf0012000420080051cca113c02c908f026e3c54042801b1f7a156c02a852b0c4d00160028fbd0037112c835848b000244742df84c4800b005475c840100160024002846d1f7612442268b3d086100160018fbf088646cc37a87b30de21ca437686f90156002429d84ad08f211ec23a8fc11f863eec285806b0eba3d347d996f5000a3daa00ac0012232002e00d8eb902de3dac0b48f4d02f2055c00480010016013c00a83dd1cc900567dc853b000602cc0d987270e521bbc00a8f911e4611047df401580fa0a6414982411f663ebc0d496b28017006c75c816f1ed605a47a6817902ae002429d80031f7a02ec0d987270dde002c00a8e6504ea461200acfbd00163ee423b801b1d7205bc7b581691e9a05e4004853b0006055c05d81b30e4e1ef47df855b087a005478a8137033a316c26685088017000400580731cc9002e00d8eb902de3dac0b48f4d02f2002429d800302ae3ef405d81b30e4e1bbc8c2800b1f79006e00481570a76012c73280351ed6014c7de800b0156000c8d9801b0de23f04394897080a7014c7a680351ed6012c73280091f7e019c05581570a76000c000804f1f7211048d986ed0de21be439481b307ce05f47e08fb7091a26341608faf00e23eca027c44b0916013a029c0351ed6012c732806d0012) (q (ReplayFast.packedGroup 6 0x2dea1a5c40f2a510d0e3048ac6866b15e419a41038d2e040a19dc08b2c350c3ebe983a704be589428e9607029217b42884305abe642f463c42fb8d965f5a177c3a707d10b06113829b03150ad66ae82db17ad0a6e2ea829b05520aae8af880d0ec20afc0fe832885533f545a28993064203bc154836d0a360632154cd170eaa45acb93875f0292415c287961f0a3a5c54313429b96360afc0fe95971c890a4615f8291041e218a14cc51501510a0e2e887e28317089c0c58cb084cb02f423c88868317175465f915f10261b8c2e887e30b8632e430f87712812062c4858907057e060c4d481fd042e0abc254849f2b2e2e543829507077d089e687822704c908fe36882fb04ba47741d1823e844f089c86a8dbe844f176c1138d5500f231241418dbf21aa343a141c271196e089c8668d5484eb1b4c2ae96d3213213ba138c2271aaa09c428e80791892143c6878149076a5c9a138c2271aaa01e46248d0f124e5f22137cb71091a595a113cd0f044e27ca132c041189108fe1b6922e844f1f8c1d38227179e0b6c8bb95210f0a187c4078db922be172c6df4227844e36fc0209228844f089c6dd80410b9631241c58db8844f4ce451841d5801e047a0dbd039015106d60d98c75036a07ac46981e118d906ce04e85db18e502760da81eb036631d404e863f18da085c0db409d98ea19240da81d518de170c04e8c6c83ab06d40f5859b0d0e07520d9c1b3062607acbb881b4836706d411381b3219a31d20d9c23f18da089c0d981b4847f170c63781b503d651142ea825d253a31d2113c1b503d6089c636823f18ea170ca22865d18dd08fe11385d518d9089e60981b50c7e31d462a856703d609e446d88dd0c36223462385c9003231ba0dac22718de09046398c55036a0c4c30d823f18da159c44685cd188d06d6a41822718de09940f5860d04de09c40da82270b9631ba0dacc55048231cc5a781eb073e31d409781b5268e19bc1688f1b254109c612081eb0c1a419c36a81eb04de16141138c6f11be1a6413885790c1a1a04116949f063a119cad88caa84e309046398c55169e07ac306822718de30dc6098691075a4bd430b9497244509be1138c6f0b9207ac306906704821b52133c39f0c1a4e6c13594a684cb170c6364241844e171c637423f844e170c637422783d608fc1138c7522be205c3c4880b20ae30dc13c88db11ba507c3b890dd0c5a18bc05495f32aae45da11fc22718ea457c4059057047d089e2ed8c73044e31b42e98c470482209c3718fc918a909062ed8c73047f30dcacd80a8844f177c2b285db18e6187c1208c46844b1a5430f822483d7030c61b81df18e607ac6378b870d1a187ca0f95528187089c0618c75070617540618c750d9a311c11f8c6c8483223462a423f83d631bc0ef8c73018631d48df896118c1089e06185df18e908961d6955283d7030c2e58c7483bf030c2ed8c7483771aac40688130e9a1b8c06cc28301b2541a061c1bb18de1a1c5c381df18e6520c3559409030620341b787e903c231b428e82bf041e030a0f0c1b30c7d077e0dd85d12a8231b20ddcb870b8631b40dd8c130c7e1a2c61b83ad29ea171c63941bb970e170c63686a70b8e31cc0dd8c370d0a507ca7a41d7876a26720eac0a907a21aac405905710261b8c639827911b6237463793ff27ae187c0c583b718563e344d441c5821e0c4a0d9c6a7013b31d462a81c522be20343eb81b30a32027457841c598aa071463a8685015d071636886090a32419457841b398ea318434481b3062631d463981c5037502761cc88df013a03bc99493930b1e0c4c63781fd161606ec1b682350c1a44ba0e2c27901520f4446d88dd03aa071463741d5a2be204c37183b8838b315428c8af122be20343eb85790d421a0418e949f0c1a237c1b682f30942163c655870e837731d42c2833911be06ec63786a122be20343eb91cb039e0db411a80010b0e15ac113873f0f2e07140e0c0ef038107168af880d0fae31cc2c3856918aa204c371868511be133404e8c47025e2d3c98088910c4210920ddcc6d1fe631d20dac12f289d06ce2f180ae8353455c1008f0c83470e7c0c7c6d500dd02a6054818f034634e20c7c041184a063c054c1a91a72177c05441a9815206a42078d308353010461297ed01de03ac054893b03521a8c216833327c634d20d4c041184a5fb40778a691a4e2c1c344905521b2203433a9334815306142e181851a6602a42e88d36815306a469c80a90d0e1aa440986e31a1a3f2468d40a9815234e40d4c5d5030902a60c28d0d1276141c53482bf01d202a20d1c5cb035106160d18d391a62343468d85db1a6e12943ed81848347010469881a31a1a1a9c68d8c2512761a148af94a9253e3fcc4068813175e34d469987d70dc61834350858f03fa073c83385c7046a34dc36a930106da185c89783190f2506b697d88228353175469885db1a6e34cc0208c25192624dc49c93930fba1da4a2e8019a7261f5c3fc87d520ae187c9eb87db27fe006489e864e834730940c7ce9d1925062694b8f26830b172c69941838c3e52e20adc05502b6297a0c0c3a71b25057e697951f1aed056e789916a82b334bc5398101193903260648ba482ab0e5c037414d83fa073a0a5ca9714ee528452941358a2a299206ac04100a901b628a8ab680ab0cec09a80d51476) (ReplayFast.packedGroup 6 0x4e4c1fd87db0faa1dfc023853f2f1d08ee1608cd1295a336a0dec1550c3e1b3435a86830bbe17540de825704760e8c36188230fae4e4c0a98649033a2d2211dd08f07e106f62ea85df037a1b348df828d0b9655b40aa861f05a21924260864f0ff2118c3eb939304e106f636685d50bbe0a340aa861f0d6a1a0c0de83a30d86208c3eb9565272608ec11341bd8d9a46fc14681bd15fd0ece81b90410b3e3f4a146c6cd237e433414681d116e1057e4c58f2482ab05541d9815f0b9643342ea8425083610ec9c8844b8a2a2f7a21dc7dd0ed251b410090b7173d109666e8e0b17da108e1848415840249720aac6cd24ea48bc0c883a305e617542ef85db072e0ecc35a86830b9646fc866908f23a2055450c81fd0846109420a816306c5109670a8e0b2a5a384a211cdfb1c022c7c70144159692163c3ea905722c90ece2ed83b3033b067436681d122da272c50b96568767262c0af83210bbe07362ea8f2482bf01041d985cb033a07340af419d8d9a46fc866929723d2067414641cd8b9617541d985db190210ec36686b5131623b4341867b1e4a07448b688590846073450b919d0d765e9c18943b38b960104a9281b285530104632428d83a21b342ae415f8bbe312a072c51d093a494a03dc4f91e06407a018c5d51829001e35c86bb20ce0e5ca338e7903b2595407b8279082a16142e8821711a6170c0fc83f9103e0ecc322835101ca0e241218339000e0aa46284007800e187c2fc400780f606843be826d03c649e439b872f040e001c017803102be106471740e58d721aec833841511a659541cb85d11cf203941a885c30ae60a34a33864507f20ecc40f8fe308c61d5220ac6b90d76419cb2a8f24851b1aec14682f7303d0ff6350879281cb1ae435d906706610236072808c8767076435c83fc847f08fc12782be847f012411f839900861b4c83286670c2908fe12781ce821701041ac4053882a0cc407780f300a61a14355880d0ec2042c1d984ff00aa45ac11f43b39a524354631410b857e174420781fd0932109419485070215014e19880f301de11fc7f980532d620cc407792c12a06380431389950765014e27f868900a6450409a4431a2d604d2212c01909fe189a211c6d322da074424e8b5b0ab91056198841501e603bc0da8f810cc2103c9f19548883f45ac05444158a0a145427b80ef152d0ffe02081b487fb031c1bc43e99e2e167c79c43e79cb63bf478743e3a2c602a21eec3dd0bbe338a1eec3dd081e336a1eec0ef0ae10f1628a81b4877f163418942af8bbe0dd42ea8032826b04d411fc0d50bbe010402a801901aa1b2c532823f055e29ac28c8a090536390451042af803208fc53280190ba229c425280d50d962ad4be897bb14ce1474347937b0b8229b211fca6501aa29bc11f8a6b0ba229c41ed87f90fee1fa482b82630b9629b211fc0d526521f543eb90570f9e1fe413183db047d0a6e1cf806e847f29c42e28a6c81ab0abc53880d50c3e29b414d86a1077e15e411f880d0ec21a041838315064a01521d9c6a1293e1a04a0e842c853729cc1d98a6b01aa185c11f880b20ae0a6c5338a4d0c7e298452783c7276a4a5c1e2838980820e221e2c51d1e4e134caf640d5876629ac53986852542035453982af14e208fc1df880b20ae204c371864f05a24e8428e81fd1256073a1dfc3b3077e29aa1d9c5d700320abc538823f10261b8c1d98a64855f174409a8a6b055e0efe1df8a6e81ab035451043bfb07608fa157c6090d9e29ac53980d51442595402a8a7320ce0b1206ad4a901a90a6e0d48a6b14ca08fc40986e3053600641578a7107673f242e18a6c855f06a42e88a6a853706a42078a6a847f457c53941a9808229cc0d485711412145c47380a8835329cc02a8585295228848af880d0fae211c5328515015214acb0f97ab2f8a4d14bec8267158104d609a80a8803300643f181a90ba2089a0d4c23f053629d40d48a9100321f8c304926107323eb211fc23f14460a6c53a807900aa52a454a423f853629d403c805500321f8c1578a950c7e457c531880d2b2e1dd40fe823e85370a6c54a82af80320eda14dc019053603548af88170f1206a453192df22ee450ca05429b80824c9402a401981aa006454a90d514c500662ea80190d9a06a454881551446298c03c80550616089cbdc8834840b1754113401994ea08141d6804100aa214c42785d5044e47642e58019151d081653a820514460b6c020805514c6288c53a927d04020b02102ca510082015442a829b06ea081407b8247907600ca102c1a915221834a0a970483530abc2ea82af0bc6089c0d483b307a21b341c185cb0bb60e5c9e082f3151e18f438887e307463fb434682052aca4f6c05e8247110609821d9c2af07661a3441a43b394ea0ecc1d38a628767089c1d98b1f0fc50ee60d6950a876f176c3f141a99446010402a822707661f8c0d48a628767176c157c0d5055e1f8c2e88fad152a089c8af94a91026288c1cf861105ee171c7c38625151d0abe54a82af2d62089a157cfad152a16148af861b2a1a204c405877105a21b8c82b83a313362a2c8938a752a160b02132d15f0c36543440985170ee2501c15785190dc6099432643b1876a53ca1d4d75d01ea10442c895a8872b174c1a5857a870b03a4486888511fd0dbe1b98ad886b302cc6444351af3e))) (q (ReplayFast.packedGroup 6 0x3c40468389273603acbd58119022e18ac90a83c72b663dcc7939005024e056c0d441178c2209ac8c185810686195cac94115881e010407b84810c2202342b88049273609ac8c186370cae564c4c741138bbe023407b8113031e0122089c1130bbe010404681f906d24e4c3ee876922d642dc64e41138bbe103c020808d09c24b5408985152e9e3a5466d41139d3a3312078c1130c1a102c20780ef01ee03c408a8481135e09ac1058b4a822b044c20592c1139e26bc089860d01de03dc13591830c0a119458b869f04a5044e077833081eb010418f408d8426045404680f502261a8c2e68bac822703d404681150d46045c08981dd21de06f41b7842683bb045c07a91d12de6271a08bc0f5011a0454351824b022e06f62c18680822f084c0fd840b01d600ac117821303ba084c35181bd0426102c0fa8117049a0d9412a821303f6045420580eb00561a8ca6592b92ba22de2126c34722f22ae20fac1150426023412580f52662160c3fa90a7273607d422b82f3182d092e2e68212847757f4c014239a5161042109c0f5011a1a8ca8b41fb8082007a0f8d2b9261503d6309808d01ee4cc4bce859307560d2a00fc01f01e9023618d831d011a019401584012c5e0c5408a80830c55057e0fc95c927da03e2046c11525a61a8c18d831d02be00ac20084f1068a0d4c0468315081658bc0f880f703f6084c02c809104a207a2109c4c108c6096c11381fd13fe20cc72241fb8d460c6c18e815f00561004278811709d614d417a415f83e20c5418e815f01ee5bcc0fd92c301e907ee0af92f683e30c6c08a80f70c26212a046c115063603dc17582170636045407b82eb03fa184418a831d116219fc18386a309021d6c2ed82f70802102c151962f09e24f440f895fd2d3a0d14128808128de023423182270eaa589c11d9325025d057e0af97d106364b0435182130472184c4e381d927364fbc09c81fa8477089c00c84b3049907ee0af91bf042608e4308831b2582271c0ec939b2b4e184c08a823b0c86178418d831d005610bc0fd8a86847708e4309831b022a5f3410992c1138e569c0c9885710be0a740af91bf03b24e6c308831d005619fc3518af7242a144c20396d88473084c96080f702be045483381d91e02076c92597cd10be2e32109d2c106360c7418a89c701ea0bcc960831b038e03dc0af836d063a00ac1f983c104250776226931e82bf0c6c08a80f70d6e057c3698555263e4c9c2009159110a0b9c1258acc82bf1adc07b815f110a2b341f7827082bf1adc18d811501ee008c4e3815f23f6077451597cd1719077618d921502df218c289415f8636008c4e3823b0d6e045407b81d9051605bc0af80a1022e0644be6823906b9057e0ee979b0122057a145c31b0d6e045407b828a84770c7418d80f707da09c411d802a851746f41734271ac525dd211dc31b00460fb44e381d927360c7435188bd0271045608a831b063a22c411d424d9aba1d546288db7035e1d8a11dc041022a19fc18d831d0c1a1a8c07b85ff0c0a01a40158401081658bc037931f09e203d408b89e100ee14ac9e6860d0cfe17fc30289e1051608ec289921504a2034a082c24d020908ee32f84c0843f4d545e28058842b00ac81780f4822b1a8c9988115042a183417b8334842b03dcb7e8332822b03ac00fc01f022a1a8c0dec44d09e106ae10a81aa8367170c208401f803e010465985c32a75007e012801f004e26ba0cecfe520020f4c7ba415faf9a0a8a0aac69f2c2100c61c18030828f4b949c940e580aa25ec09a407b8c324f0a018c5db008206f4866807b006206cc0de90cd00f6055436691bf1822057c04e85df181a10640a380e52f51057e0de90cd02aa1b348df8c11295a177c606407b8bbe06f436691bf00f6308c36691bf00f606f40d98155076a2bbc2ea8c6280f706cc0aa81bd00f617541388c1f1586105a03dc1b302aa06f403d8055295a067404e407b8366177c10f823b020206cc0de90cd0d9a46fc03d809d0b0a057a03dc1230a3e01ea0afc12302bd08ee0aa861f0aca06f436691bf0c4e2234629421f8bbe048c0de81550d9a172c8df90cd0baa318c1138101051906ce02081b3047606f40aa85cb0d9a46fc8668c1900aa040410f828d883213f41e192971e7506ce0de80f101de067457c8517036508ee0de86cd237e0104634421f8bbe1f8a0dec5db043e06f40aa86cd0b9646fc2ef85d52ada089c6fe841916e62af411d819d1c1e0acc81d934b20f62cbc81b423b8d9a46fc6fe84f5033a383a10fc1bd219a087c2ed823b1c822e8a11dc1bd043e43342ed81550aca161411d81fd0b161f743b49163193508ee17986cd24ea0e5c2ef85cb219a47448478a18843f0c240aa856527060c920dec155047606f41729392837b08ec0de86490642087c28e85df0baa09c436691bf0b96177cab685d50a1a0d7c2318ff7189a3c7210fc21f02aa4ffc41386e30476187c32486cd237e177c2ea82712602373210fc15527fe20943ec87b90476187c32486cd0d6a1a0c2e591bf0bbe1754ab682712ea6106410f80470ce6138ca30901323ce404211dc5df02aa08ec14683fb01ca1f6a146c6cd237e172cab681bd02aa43340c585d514b22ddc668423b8baa055436685cb237e433411d41bd837a19240aa86cd0b9646fc86685df0baa067411dc23b0aca) (q (ReplayFast.packedGroup 6 0x1a9c08f85710d4e03b431f8585017e11fc1cf9629029614048e8953b0c1a22c40d885ff0c0a185c12e91671abe34648598cc082973fcc31f857108fe1a9c14d81a91bb103b60c8814b0ae218fc07684f709fe03bc53d40ed8c7e03b40a5857129a620343b080f30346145401541a38c7e052c2b880f32aaa4f8465041918c7e03b40a5837f1ad9061e0208c348297052c28a818701da11fc2b8863f002e1a9c5f2860d20ce3fcc0d48df2830f052c2b88017030e14540c881a3035603bc51441ab88fe15c431f86a70c1a419c0778ff3156206a62e386d4834713fc080837c83231a242b883dd14ae03cc27f861d21b206d20c3c29902973fcc07685710296372c6608d1901de0e949a18a96829711fc2f180170d121aac406880b0eea1dac0a58b972f7e2eaa0a5c6a70c7e15c423f81a30d121aac405905701da15c431f85c71a3e331c6ec80ef1c66052a076c1870ae2005c077800901e65ca40768ff3173e28b440c8b8a830f18fc2b8801700125ca4098cff3178504be8c1857681db005c7f98bec802f3fcc0c3863f06da03b4a5480f303c2457c405905710261b8c342851518b2171c11a80b3000214842e6812f13fe538c09892991122148c28f82d505ba005a0c7c99b0625061e0208187295255520c3c0410d0a1aac4059057295206d428a8c2101ef5df429e939881db52a41ad40e9ad2608740e740df8246037c2ee85d11e49037e02680978da20f82026c123009a025c06f85d10bba03a40c882ff07be18441c785e504b503a62ee85d128de0e6479240df8b8e177417f86d101be5d6483292e11966063206fc5d101be0f7c308821d004207bc0f6897e81bf0bfc12d834f06ae171c2e8822f0db21a0204bc04d0b8e174417f86d10246492493a83f107325a4c10e825b06aa08aa026c1230bba171c17f804c80d30f048f5404d90f241a402c808f0126031c1f895f711d100be21880548057107c0da401380d201ac04b809923e1001ebb7860d01d60cd400391ef25dd001ebb7860d01d60cd4003889300261044287816904cd004e8c1860d04d6181424a806f0aaa142cbb3817500ee029cb05943e800f5b8c5c896e30ba2103c00986b906d6001c38a802b04d6460c916829d2f762384161852f1781001e00986b90ae6174420781192b5203a406e896923be001c2b08a172e1a13148e9802f003208f44698754805f1ae420780070ac2174450b84c5012225a4b3086930a3a0e6c2b9860d0232474c2e188d30d4a17c456f835103f25fbc12e80df069a00bc30f8b5f07ce13f402640df845600be09a8055043256bc54240138ae603dc07695a901be03a406e85c300de18342b996e3081e161408c82790afe1a9419c850f0a5a14bc37e906f0aaa3be410b81cf043e0bd4009834d02be080c1b0877d04da078c93c87370e721cbc3ac8207226200bc2d98f211ce638dc8468e7482bf0b0462840138456004a08cc005001202fc2068b3c81ef5b8c3098715173200aa05fc005292e485c0028411080a525c004808d01ee523c024860d00de17fc32c86d48027118c00c4009822603dc00480eb017e0464306806f066a057c009818707da5a040c7820b0526218c302418f801203dc08c806f022602fc0af92c10b6d004e0468009022603cc07b80bf023201bc30680eb066a057c960869f29ae004c2db4187800a044c05f85e1011a002408980f7017e0464037818702bf587c36a4119817e00140798113011a0464a6b840d0d3e178208cc009025902fe07b800501de002405f80f301d6044c04685d107ea31fc87c838902be012408c83c72b66401473d84430cce400a0afc38901ee120430881b1023e104420184010bfe197c2314119803235746db8cbf1032314205fd08f00b202fc0ba411381de023434d803101e6001407886cb2df254e42e08394801303bc04680672bfe03ac0b480090d3613c420080f1005626dc35b81f0801303cc0b480eb00ce001404680090d3e260ca49831f03da4ae498586132a71002608980050bc2002408c811302c603ac077808d2bfe019c00280f70c26103438a821f057e08ac0fc8acb15460bcc00c8a4f0ec90026089816900ce00142f08009042254f208cc0ef011a0e240b482f30232093c14e411981de02341c4816905e6058c07b916107ee1adc12793e682270bdc075861102d203dc08b88b10c2205a407b82a701d6019c08b82a3276e02348338113036219642ff411381de1b241c481fd24fe03ac033802b01e60524024825d2de25a74ad9953502be4022041c0eb0106045c10a40f181ee00149c48c84800b0234078842b011a177c00281130c7e04640c79591291d063e02080f1059a046600292c1273606a4179811882270014089818f25824e6c0d4c20b0b6d063e20780050226056eac88b48822700141798113023303ac0028041081603c404680f7258218ac466808302c6045c35b920722c22de208bd181054d044e2078b49000a102c57e4005800a045408980f70c1a43e402080f101d60cd4960939b04d6460c302849520e6587c0419190822b485c295965f288e006a089c04101e2235a002c5df081e044c0028b49081e010407b848101e202349cd80eb022a0124bd58116822b31f46c48abf19d6206470840058bbe044c08a80f1011a0e2408c81d903560f1c002411981ee045420780410902) (ReplayFast.packedGroup 6 0x2292048c1fb12bd003602d800d0bb607d2006c05b001a4184001850b0a3a017c04887830bb603144a382db07aa53f41d1884506ee25047ab81f72c11024602f805d00c21d343ba923b24ae176c4a3400d8006142c02f8061001a05d4494805f00c20f1c48283b51ea10036001850b00be01840068191078e24041d68f50801b147402f80612b960e9c34686910d1e3d441e3819f07960b2c7a78f4b068e003477d400380c20244001850f00ba05a476440c580c2017cae5868d03e1024604880a7815214544974091814e024444b800300b6017c03083910ef21f9406281f52692274c91985bf13990316053805f00c20e443ba87830a8214541eb8956814f000c28781690189024628781690a1e000c048869b00ba01840628ec3078e029c760915309dd03160b280c5022505961d683b51251044e48283a71201031602e80610225024602d80910326017c030851f0d1a24d4adf895a8123166c21c80030a1e05a402e80612ff2167c75b86bf22e23b0a001c50f00b6017483080032832024413980a102a240cc34d869d0d32048421c889702d207b406286bf1d76167c76e40c59dce3bb475484db16990246287805b02ce03142ed81f5012205b42fa86bd0bfa176c2dd816528321acc0fd8ffd1ef6153480d409180b6059c06285db03ea143ca0c805d1dca3bc404884ab094e177c4bc40c582ce016c001906100ba031410385c5112e5d0c0f6420780b64184260805d0b9211440f6889682cf016c0b382110bb6122410386990b922e84b3f4207912e07d4a2c967f0d36187c10342118bb608440b385fd00b6143c0fa82132c1207dc340869b0d32081c30f88968427016c0fa941900ba084c2a18ed31dc6192c048421380ba1afc770421182d2143a0b3c50f00ba016c0c980030422059c2a08eb282cf016c2fa81930422084c0b388f924c25162109c00300ba3bcc2a18ef48423016c0c9800302ca031410885470a8a4102108cf8b0a863e3a103c51f138503162449269018a176426141dd80ba01840ee41f580be0174030895f015222b44eb9257247248ea0f8c5cb112d064e02f805d00c2257c05488ad2b7e495c3468779112e1d442e2923b13ad0646030805f02eb0dd47a7411386ea3b02053c05d00c20ddc760409192de0e9c4a340838c1a054419a814f005218ec596405b91de06441cf805b022603bc0ba814f02a207c40c9850d08ce119404880f3010502460898193073e05d40a880910a1a119c30688ef073e214419a826b054a2b7c34c89b6810718341cf80a701060cd4b0541938c1a0e7c0ba81510a164bcc24d91830c0505d60ba850f03260d8a0c8c8ef02d207d4103819100be01840fd821104263d547b182c7103d084e02f80610956129c4bc892f24ae1dec41493d70b92225a108c211094e0e9c4974211873e017c0308f55052e1af43598f5c840f49a428941fb8a2a255a0fac16913ae144c4af805b00be018c03080a924ae1de43bd87e5105217acacd89d3112e119c2bc850f0a3a246cbe4891280ef01dc19a85ff0c0a09ac4f0857683e307c402f806300c2257c4e989d70bd61fbc3bd9257015107c628a805f00c601844ab89ab134e17ac3f7877b03d3495c49741e181ea017c031806103c20e7ca0a81e9052e07c40b48f5283e34ce4a6581f102ca143a0f8c6cb0ab907a699c88ef11b2017403081e91d563b1ca2397f90a164ff49328ec9032a3a8c26d895b137224d44e189bf074e186c48741e980ba018c0f88ead073e505414a828f1d9e09e429d815703d23b7c81f81631d5d07a6163927f0d3a07a20f8d33903e2532c28741f18d96142ca1241ed9d7e3bdc2cf8eea83c303d402085df03c2231c46788a511aa07b42ed88f483db017403084a524760b6c92f865083c307840f881ed125207d43a787530ea21f4c401878703f6251ca5e85c5127a080e9c9889683f71b2c66a41f580ba01849c7893d247607be2e8894683c303bcb1081e103e207b40f7893509fa24b20f8c1ab115107be0f685cb125a24d402f805d112e0f2420c8ee902da3d9a0f6c05f00ba01849d293ed0ef208043a881e7247617544b141e78bb617544f341e180ba01844268837108a4e943bc8751271e48ec43085d110cd077691d95370b3903d601880f50297052c45040f583ba03d40f0959113f1078602088fb03c227ac91987ef0ef64e944a641e183ba03d4369809a83bb22e40ee89f901ea0174030804111f607843a5875f050a0b4440e836d216e24920f0c1e113d61744500806300c21f3c2f541e180ba018491b41dd917203d402e806110ba27ac020800f11f646d449241bda74a06120d5d251274906a696685ea8347145444441918a2a26aa08fc11f13b9061602088fa81eb03d4018811e829714644d8411f8a2a26c207ac03113b903b6968801281af035c28a85850d4e18fc23f811f0ae202fc1cf8ff30c1a533405486ab101a205c3eb87750f12163c0fe80ed1af6515466e40ed8b0a03b4353863f023e15c405f91d12a765334355880d0fae161c2b1881101ea1a0208fc0170c7e11fc07685e30b0a047c5df8b9b0d161aac7f9880d10161dd43b597bf0309047e28a80d7802e18fc23f85e3023e03b45e48b9717b61a2c355880d0eea202c3b585010d162eec5d590b32cb65f94a11837d03ce05e406b87470e3a259208fc0ed0b0a))))) (q (q (q (ReplayFast.packedGroup 6 0x16c542886f026a0c2c4ce83a31232481a031cabf00b62a140308ac90082015443792952ece018c0a4813513b628cc1748349224d018e31580619546018c55f860b00c1018e551804100aa01843068a3300b62a14036800f14be435c09a406180b62a1428c85151436544455b405b81aa000c020805510d20c2c1d3805b146616b40ab806115961744196927d27aa458cacf87632bc60b4c16c875f04ba05e45649057269207e4551868d255614540cd86c480c328cc020805505b645dc93e8781065a415cacd805f8b8607e202dc05b0b5a44acbab405b8b5a0e9c565804100aa21bc0048aad15461a3c28a8ab700b62b2402ec92724d9016ebb38055156a0bd4006825d01c90036306839f0e8646ac0a4820b02dd001e1f381270256391a001c003101a0242001c0030eea003402f80610082495c46040038eea4e940018321014e22a4003932511a601d2003c775274a24bc05388a9001a000c19087a900b60f44353806300ba07f415f81cf00ea0e7c7f98471112e14542e380a9128e1294496840b000d029e19087750e9a000c02e8061271e044c420807480b7024402d880c8123457c001405b80b6024402f80610fae1dd42c3867507262512048c05b284e48ca02dc003001a016c02f806122be20343ba92571289016e001805b27b21faa02dc05b00060034048889700be018405385bf22be20343ba92571279029e001800d07a2457c406877502d9024603180610bdd0036001800d0d561a14001400d801a20343ba8091014e047c0208775276e01d43f487750e9a000c02e80610c7e48cc07a8017271e02b208fc0030d4e251c9d2810a814f07bc020880d0eea4e9400186a70ba20d62048c00d01222034053811f000618fc0a589e32b22273428a899e8297000c46980a6823f1fa403180610bd5044e02e8061050d029e05388a7101a1dd403096af1151029e0898041014d044e406874d00c2017414381fd0eea4e94001863f057e24f2053c0030c7e20343a6805d00c2238c2d382bf00050246001880d0fd200340489233014e005ca5480410159029e406800d01221dd407a880d0fae024408987e924661dd408f814b274a5644053414b901a1dd43f4809124661f5c089811f101a1f5c04881132b224e1a09ec08d00ad047e18993a51289044e18a87f503fa47dc2c488970ac64a2207ac58500be017403088a9274a22941b387f5086e3b047a7934502d24552048c041101a024407a81c5101a02443ba93a5021e251207ac00300c24a742e1889681231dd40208075a756238a006c003001a54fa02dc00300c60184918915e801b1dd40208090800703d4006805b0005003603a811f001a0104452400d823e01d4001800d0a2e22b2006c11f00ea003408988b2801b047c0018075001a017c02e813d106e069c0b08721060642dcabb88a6827b047c03a800d20a6229c2e585d5112e0eb457788ae823f003402e806102ca000c08f800d0a2e176c4eb411f801a047c09e814b00ba01840b2d23b0ea6200c2e58733112d052e0a581e700ba01848da414b8296176c48f414b8bb6414c433413d823e000c006805d00c2069c0ee94b503cd047e29d8041000601d4006813d0bb6047c47a81a703b904f6020800d117e01042e585db112e089447a411f83d6414c02a40c5a18e45da001c003018a000c09e811f113504f6001805d01ea220403a887100c248ec3a59149274a21ea08fc075000621c4006805d00c217442e28895112e4e3c1008565270a1d3a048c8c7274a24a203ac0750a2e0242062c04110ed024600181a300eb000c07a8091000601d40a5887a80eb01d402f8061074e495c062805f00c2495c3bd88292b36225c2e5800c818b183400680f5018a047c0b2813d0082090209ec7770fa6003443f813d0b8a080a0b2d65511e9047e006800300be044c44d89d70e6a219c8299495123d044e2ed800c80eb003403a81130bb627d2089c075022603d408f816502da145c0b3416d80be01844a3925712dd059e02f806102ce495c4af887f118d059e460887f0151059608f807502264e940a5c519125d047e03a806300c21de43f292330bde047c44b413d91ea1744471411f801a047c2e289e6823f17040064113801a000c44c889b023e1de43f292330b9e225203ac00300c6018403a8517113206a408f407580c6018403a85eb0fde1dec0898519023f000c07a805f00c221ec92b88808227044c07a89568227018c03085eb0fde1dec02f81e880eb03d4006800300be01844a2896b13a6495c1d3813d0ef626fc414868f0d8a147403a40c58d921b2c4eb40919102016e28c8956801b052c001c00d0e96452407a800312e6017c030925712990036001800d117203d44b9805d00c248ec50085d113d64e3c0c2400d8006253407a8003001a016c08c89c880b7000c00681bd00be018407a89730d1e572c28e877b10521de43f281572fde018c07790f910da28048d185eb2b3624944fc8897293e15da006c11f000703d40f0800d00060dd402f806300ba3b5c0b48f5a801b029c001800d078e017c031805d074e3d840b48ede801b017c4948905076a456c3bd8829218a1474286400380be000c28e800d00b624a4482915b22e65f2202dc0030a3a00341e3850b00be03140548901075a5a5c7ac81af070e2112006c05b0082024400688a90356) (ReplayFast.packedGroup 6 0x3dfc5a940338c1a017483c805d017a00cc6cb86bb00065bbc3f186b7166e03c4313947b01de20a400c8789035e57cc7224033817a161402e8515130e1aec00196ef0fc60c8435b8b3701e2189c077801900ee32d41ba803280ef040403b40bd801a017471d40b78d3a1adc996405d80ba55dc001405d8d76000cb7787e30c1a003402e8cb11b3a0ee46a74077aa1656b448e405d8b0a017435d80032dde1f8c00686b700ee186c28c8c8501de189c5808b250d1e51ac1d690bb05a24f6c0fe836b2cb101de35d80032dde1f8c2c2832100ee5f1428e953907f61a6465c4077861201dc00c40ad8d6e0eb44bb407780061adc6428627001a468c7bf897719f1017635d80032dde183400686b71976356418483ad0a320bec5a0862701de25dc00c403f817a0982006c0310007003401f80410006089c8af880d0fae044c006803f0006089c8af880d0ec21f5c994916b1a25000e006803f00ba000c2c286e10581000e2e887e30082232c189807700062baa03bc041062617443f180770da60e640e58f6e80ef01044698b81062617443f18c3105b6543202ec05d044e00348af880d0ec201dc15f97f11c8901de02089fe80bb00fc83c96b1001900fe006803f0082457c40689ff0ec245ac722403f801a017491e800f001a00fc8af88170f121f8c02080ad00ee30c43968771278e533c30b851d025e2e0203bc00d00ba00fc8af880d015a1d8403b916b032501de91e82270c1a004c1cf87e300964c940fe915f101a204c371876122d6344404682350d4215e498883fd0d025d9c55a8999063a0bd403b973e815b003402e803f247a01043f18227015a02dc5758b25162a012ca05802d0f8e2cfa05bc0410a32310c1628226815b003402e915f102e089c0208193015a146405b8757170102dea548c42815b2b4ca548aea807f0174006923d00ba25b4006805d0b8e00fc056915f1016415c4068761008202dc04686270056525cb198f3c816f089c072800c807f089c01f80ef003102b68af880d0082089c00b932b007e0154077943480bb0034020805d016e0a0c8af88130dc620343a682ab057e07f406c80ac816f017419c85850582003402088d3170102b60878c3080bb1744020800d0fc602b405b868b00ba0afc0fe81ba816f16140b340ad801a01042c28167015a20343b080b7057e07f419389fe816f16140b382bf03fa0c9c6188c4310ba50ca056c00d00821614a07816680bb00342c2804102ce1a2c35585850082059c406876100ba07f410b89f680bb0afc006c107015a089c05b8d5d03c21f8c0068bd7056a080439d400d9faa2d1400486270d1e368428a8db703c202dc6ae87e31326345c3aa800d00ba371a006d767156a0bd4006825d12f502b60568fd5168a03bc00c80090c4e161419081d51a2d02b605b81e10fc60ad42c2832103ce02b43c1876102bd079e05b875482bf42dc0af41d5a346057a05bcecb163602dc42e81d4816f01e46288d1703961b4c0f08dc703ce02dc4cb8bd6816f0c2c3f180b71339079e6e3807918a2345c0f087e3197e1a441da805c83c3041c58d81e117ae174411382011a2e458c3af914920ae0c2c76581e71aba1d549ea81490b8e0c5a0f3c6cf03c22f5c4c98399039649acbb392951b8e1cf41d1960683c31844765839f1b4214544e88db683bb2ec469f82db1a0107461f48f42838b389c1ac8d4d2ab62c620dec0a927ee37c20dbd15f101a1d840d5c14d22c506a602092d48347025404c853883170f8c0da416783163032044c08902ce37ec0d188d303f1068e0b385d51bf5059e0b381f922be20343b0804118ca45ac69541678346059c8298df30a2e03bc5ab41a382ce01042c289bd06ea177c123416799a64e2c6e78df3008231940d681671ae201046328089276a14740b688170a322d5c0d1915f03f1068e365942d0536504a0b6d411276a121c1d683090f121da437383d507ae0c9c85080b902fe05b2044c2a9011237ec5f4820102ce35c40d18e0305b649f469541a38bb602246fd8be903f20104a548c6481131754044416780620aa40fc80891bf618fc9c58df3001e1a14695805321b502260fc804118ca457c40687610112458c695408983fa0222025c61f0aca0ce48af804b2812060ca3a877110260dc43ef86e30e72011c4d48477017a059a0cdc38f039d064e5d480411a2e089ca548c1e8007000c13241918006191a0c2c003221905e6001870682eb000c3e0416f800654ca0b6c0032739059e00192b082cb000c3844161800645fa0a5c0030f4904f60018702823f000c41040fb800643c207acded17c6097c69240ad87aa357201fc0f50c122744056811f0402171c00780fb0d9e073c0018685053600fc4558bd1056e2ee208fc5c700823fcc62540f58b8e457c40687d7008203d4089d329062503d605680fb0d9e08040e78c7f01cb3fcc5e840ada64a01048af880d015a5dbc07a85c701c903ee02081fd01f602b4a9f40fb8b8e07f4020860913a2039499280f582461a9c0208b81073e56440468aeb1862398c396976081cb52a44f740ad8fae1d841df858d22c6344a053ce3701f5026e0e8945f04de45b2048c52b28bd01d613e82811f2901b6020813c80c706dc0da40618d224f2202dd75715462a8402d8a850da6072c03185d11596026c9b392950082015451980611592)) (q (ReplayFast.packedGroup 6 0x204c371879f0fae055c342804b03ce000c28381e9029630cc61d815d0039052e8af880d0fae611c40b87891016415c3d483a7273245dc01692df3056533c243817f11462e0c0a5858e83d32dfc60e98431841079e0f481e11186079c61441e9919230ec0f3c42d0d42265434041e1a2be205c3c483a7299e17345c541d781e602cc34281d716fa30244918c0a83af1a1405991a516fe1b6c60e41d5a2be20343eb81cf037707f42c7419f856203ea01bc037124227644e282bd129104b6ac892d903961b4c1799127037615740cf8043142e4e6c25d885b004a00a4096816916f106ee0e586d3132e0bcc89389b503961b4c4cb82f3224e43ac8958a5480332dbcaa28018830f5c9c8b581490ebe553428740199c2203cc63e80190ebe45ac6a0401981e631f48a480191bfe587c2958d4102925b4cbe78d88803303cc63e80191c4a45246a08187029218aa0c3d76713da5b2cbe7966b17f636241d192951e11006682b868f00320e640b593e915c900664f680eb03621a3c8a4905701e631f400c97c5292e350428e85130d82052430b905d24690066bb78e2701e631f40778abf13da4e6c6a0876b20ae0c2c00c8ceb293e07e4acd93ff0fe23622062c0c52f9d04ce67a83b51a9501be0378d75037635bc0998d5f0a3214545948d6d01e644ac2e28c35177a040c044406f9abe061c09985df0a2a35b40dd8d6f0006129409986cb0a322ca4a4b8513280239040b58d7300de2ef20ddc5d5026735dc67e813301e6435461a419bae4e02a209acb55163a5d34584411f8c7a01241c48a9881fb1b7c5da40e5adc603ac484409d80f2166415f8079808202742b880ef000602748af880d0fae202c3b590570eea205c03c80e50ae201247f985870b1e19d42b580fd0c1a00241778135023e05b41d692d71845047e604867519d903f68af88170f1220343ba868501fa44fc5be8c0922ee09ecadb40fda2be205c3c4880b0ed6415c342890322fa557c0b683ad28220cfc5bf813505b20ab4243850701fa047a072c041013a15c406b915f101a01e40249767156a4b0440287d72b2a4cac2c78b9303fa183414d839f05ea600c153826903c9027603c809d0006329c07286a7078e3c140778389033629f204ec09d075a01e407280410d4e000c0778389078e3a7402a819b8a0e401204ec04104350246072959880f318fc04880792862432c405863f2bae45f4ae7407980f218fc00180910da65b6c3da943b0ed24be2048c0ef00f218fc31440798c7e01e40cd8c7b0122551c04e409180f2066c31f8c150d16000c63d80910d52204c37186d303760e640e58c57094a19441688f1907ed06ee03c863f29010246283850109f601540da809118c5066e03c800305fe4edc0ea81bb0732066a0eac0790c7e4edc5c48c1503aa075c30495112901075e03c81d683ab2e240da81d503af0c4c865880d0eea576a0eac097273d06ee283850100aa2d1c0da4193881a22120c2c61b06250586281800282970b5c16f864b0296058437b87a72362118423841679fd601b20afc691076a5f2400c915b0d860e741a0412f894a000a083c8170f1220343ba95f322ee450cadb410384025e5204dc381013503c607285712b31039602083390ae20cda06dce0b002e2fb2056d15f01b61122019c6250065017670e861b1c3d00ce30f8e22801b09a4b0591908007010400180310019006634783b52169003605680191aae00640728d11006600345e84033800600cc102400d8006003402e86cb20cd00ce0018033040249f42ed82db0fc5039600c84dc8067000c00c803281b301040c640b7875a1db43c1882321424b5c08183d5276a504415d80b90a4a061202ec05d015b172c001405d844600660568019001a000c0208b810bb601743f1822724e21cb457740ad8006176c05680b70fc6249c20b40b780322ea47858e45073e0034a0a8002815b02dc05687e2816f006400180b7172a5e5c00c80b717520e9c57782c0816f003405b9067001a2cdc06c8c8d017a424c64f40d9a65e000a05bc0030d9a1b2c72280bd1c75006605b80ad0fc6006400182c12f720804183830b191a1a741ba8a9e816f010405687e30c3e00643468003181a307c03b90cd186101de16d9648803301dc02e82270082000ca8a8018815b176c0014077800608941db405d8baa000a00cc0311861003600c800d0d76000c02e96ef0c1a184c3f18227008230c418980ad00ee3032056c0b7000501deac1950a80bb00640018041183e2e042ed800d0032010461883a700061f8c16d83d50f02415cacd80338b96312a00cc03305821aec0018033044e52f43f1860b001a00646ac86b727122ee418481d719f1006635d80030066089ca5e87e30d6e4e24305805d0a2a14640568bd3179a2b4c17d80ef0582189c03b8018815b1aec0198227000652f43f1860b05b60b044e0946b0b96370202ec6bb0d6e00cc1139389000652f43f1860b1b3a2f2416d946b058100ce006805d1a9e000c1db805d006602b45e440bd924e566a056c54900ba187c00185cb1b35017600183b700ba14540198003015a0dd42e580bd01b2187c2a440d9800620ec6d840bd800620ec5e640ad8066192400180bd172a2f34544830905f603bc31380ad003102f616d820124fa51fc646405d8066003435b8003177208042e5932f1aae) (q (ReplayFast.packedGroup 6 0xb486a8c3880c7175c031805780ae00b48af880b20ae0082031c5d7005a01248af880d2582005c02088130dc61fa4969939b00a618aca4f92151346018c042806d015f34f486a831280db00b48af88130dc6005c30d806d2a0e358a042c02d0082005c0428d871bc234fa036c02d22be204c371880d0fd2005c30d83bd2a0e360a031cbf917ba2fd41de8bf6805b018c0168057a2be20343b08041005500b60318017008200b48af880d0ec21454aeb916b18ad00b602b806d258200b402082bf021e083c9d3890880db018c8af880d00da01043b08517005501b603685d122be2034057806d00c6202c82b87e9002e38342a585c716d102be02b8063002e02ba036c06300ae005c03680af821e2d22036c06300da4354bf6406d80c6457c405905710261b8c01680410186063c059406380ae0db44c5800f801e0cc202bc0570da65f4404e92c100ae175c369802d07d6018c03681cb07320922036c04101d1018e02b802d047e02bc1984057813a175c00b802d0082015c1dd81eb01521a140c34057802e571c00b80571036575a02bc0170082551a01fc3b5030d00b600b8057013a234c002868500da00b409695490d5a202c82b876b251e018c01f80b52f96571a05ac0172501018e00b83bb037a336a016c06d00ae02740028685002e234c02081cf03fa02d402986a9101a1d8401681350a2e5fdc03140b5802e234c0ad406d91a6005cbc0830c80af015c077814d00ae5e04469915f101a1d8404682f30082005c0c5806d22c6318c88283a31fd64e7a036c05711a6023417980171a5244141d18feb2fd1015e469808d0082005c02b81fd00da24fcacb88e480af0bcc02088d100ad02be0e586d3073249343fe83af032e37d2056c0171ade3784694400d8c1a16048c1826b001a440a03cc07921521464574959b15cd01e662c8c212b3630ca01fc01727d500b635380d522c60152010c0170a2a575c07b8d62802f005c2c28041007e073c00492c1005a008409681c0805b4b0400b803f039e0e7c23f80d70c1a00b4025c26b156a5d9c17a829e8043457c40986e3101a1f5c01f81cf0082008400b85850d4e012c30685f300f2000c2c38563015e042c9808617292e17fa03cc03f039e005c025895325824e6a025d15f101a1f5c2c3867500824ca49718312805b16149cd80788043005c2c2802d0c7e457c40687d7009602d401081bb05e6234403681c31fd608ec1974021804200b400b80ad009502d60258017005a183407680ad8c7e1614077806c8097073c0fe93250082073c0fe802d22be20343eb8017077e5644a41402d805a075201fc1fd293900b62c28017005a19241cf803f00f211fc30680130d0a1aac409939b0dc6460c13592a10c2e07f432782d1235500fe8af880d0fae00fc1838315009633b4089404b807e0c5418380ef009602b46768c20809716143538017017e357c6198685016a33ea01fc03f002e00b432480ef0b0a010434286a7017e012c0568d5f186602d653b84ff21b500fe8af8041101a1f5c994803e805b00b400b80db016a171c1fa8ff31ac902d600b80db001200b42c289ad1ad218fc09680b507460bcc0b340db8d4e036c69181b70215036e00b802d276e18440e781fd19f62c9cacb8c330736274428b8d60805b0f442c286a7002e02fc8af880b102e415c3c4802d0bc6036c9cc851d01be041c02081b51c72314a083c6a7008257cc0d08c7106b1037e8af830b020e565a06dcd230b8e3fcc68f402d87a2457c40b87891016415c2c286a7002e02fc13c96b1134a374469093992be645dc01685270a4a02e40cf40b59ba644146ee404b9a46012c68f8579251102b600b860d22be202c82b880d0eea1f5c9cc802d05de147430b8589230607f42bb81ce807f457c40687611a4245ac189401d85a2045a00bc01d0c7e00fcb588041002e02b405a860f03bd02d601f801d0c7e457c40696b1002e02b405a860900821b443b09065039e5fc40a540b580820db406f8a2f17de44b4c1740ad80820db48af880d0ec2003cb1f831303562ed201fd15f101a1f5c9948017003a00fc31f8c03001e074a01fc017015a5ac45da90d5007d02b601f801d0c7e01048af880d001e3fcc05692e90152129c0ae40ad803a18fc8af88130dc6193430b80170ca20ac40078585015a112c06d40ad803a18fc1b6801722be204c3cf833907a21a8411a8579000216f42e682290826000c39c875905c202d4223403f803a18fc1b68041002e457c40986e306720f440258b8b0d4208d40008b7f007e0c4c0078579018604c432686510c2e188c2de82290b9a104c39c80030eb2140417080b5015904c6020800f0186129c5c1403f8c7e457c40986e3101a1fa419c83d129f65de401f950c802f007431f915f101a1f5c00b932b0082003c089401d826217cc00e414b815214540ae413183aa171c098953f0fae075ca9f932b0295075e99494b082bb2eac9958c20826304c400b961d026205742f1915f1016415ca9f81d7008203dc0ef41318c12512c2f1915f2a7e1f5c057932b0262075c9c985c71765075e3b086490616041c8b14131829652a42e3813082bb005c7ec414b808202be07785c700aa02bc7f98c3a815f177434280030a0e457c7f980af289e20344058c290c121dd482b82ee803b075402081d722be203407780550166) (ReplayFast.packedGroup 6 0x6d2099c1df21f103b60a582010299035e2518002802f005c28a80ae802f055c18480170a2a02a43b992e9016d02b61fa80ad016607dc01680ed0a2a035a076c0a9071603a62e381ee81cb14540a540d78156249c71c40b3826214540ae40ad801200d609a8515030500b601a802d01da02cc28e850f015a05241d380412e4e0c4a059c0e5016604cc2e880e9081e000c252800901ae1a3c9bd803681cb02b401680b3017e010418980d70d1e07ec07640b3816600d206fc5c30031036e2e681ee8167037c07481ff005a03b405982db07aa1e0482b93d703de1e1c37187830ec204cc06d96bb00064e6ca4f80f313d203920ffc02d01da0e9c05640df815a04cc01680ed0a2a037c36797d101ae1a3c21081fb874e061a01bc5c303dd005e00b80368033005c00c41c5802e071207ac01701e907e600b94d880b7005c02d41f7802e0da20c0c0170301032600b80c883eb005c26b4159802e0562070c01701c1033e00b80ce809f005c02741f1802e1ba20f7c01703f107b600b95fa83d3005caad41e7802e2bca0f0c0171405077e00b97ee83bb005cbdb41d7802e5d6a0eac0172b65074e00b88ba839f005caef41c3802e57220e0c017291d06f600b88fc8377005c44e41b7802e22d20d5c01713bd06a600b89fc833f005c4ba418f802e38220c5c01719b1061600b8d2e8307005c6fc4167802e31aa0afc0171a0d057600b8d8082b7005c6c94153802e33320a6c01717c5052e00b8c5e826b005c6ea4133802e37b2098c0171ad5045e00b8dee8227005c6ef4111802e2d42087c01716f5041e00b8ae2820b005c62040f7802e30ba078c017183503b600b8d9081d3005c71640e5802e33d206fc0171c31036e00b89fa81af005c70340d5802e32ba069c017180d030e00b8bf2816b005c5e340b3802e3012057c01719c502b600b8d4a8157005c692409d802e2eda048c0171a99021600b8c9c8107005c4a74079802e2522036c01719ed018e00b8b3480bf005c591405d802e2faa02bc017171d014e00b8afa8097005c5ae4049802e2c42016c017005a00d40968678805b0cc400b802d074604cc1b6924d0cf100b600b802d039619e2016c0170cf2005c0ab80410626301401680190402352c185853b0da64ba48b1876d10461d7c144914905a220740a9836d00b6057c67a402d802e352c0208313006a00b40248cf502664ba441187f12189012600b85d11c5a352c020831300920e8c974882327ae017a024c02d07b200d600b8432805b005c33c4021830a0d6200bc021039e00b402580410042005c2e381ff0092174401a843504a2093c001968908c5012e2ee8016805b005c2ee809c802f008400b802d013a175c0484049809200840e7821701e10126024802d8042073c0fe802d0082457c406880b0ec2415c198804b065201e405940498bba0122025d2c10042243443e40498042073c10b896c806700cc02e40218042012404e804b00121a8c3038053082254ec458823100ad014e0258021009220ac04e404b8042010402588d3057e083c072404b8042012c029976f00ae008402580532ede18340099767156a0bd402480ef013a254c14d802d2f8a525c44995d12a8641bc2aa851301065cfc5ec810501a5014e0258021073e014c02b80490b8e000c07780170f6a0e7c35c86bb22be204c3cf806d010a02ac20c92c12ece2ad41808063093a1112055c041002e435463b4085805a010400b8c63015a2f9a036c0490b8e000c07780170f6a1ae435d915f10261e7c49f8d291a765d9c55a830100c6127482140638b8e457c4059057005a1a9c33686170c6e2624ae94057802e00b4024915f10261b8c001805700c643546808bb1308634fa031d15f10261b8c001802d0082005c0598b89308630e202bd15f101a1d84020801718ae45ac68e405385220082025c02122be012c35d839f00da0afc2b985d10b86083c45b80a1014a14e42bb404b8042015c01686a70ba2182c8db402180c6012c9d3804922be202c82b880d0ec200b4020805300120bdc89591d10c5604440a78539014a09dc1bd81fd0042062a029c0170096018c8af880b20ae20343f480531a7a098c2e38d3a80a7012c029915f101a1fa43ba802d0082005c042831317120c3c61c40858096014c975406d9016415c4068775002e01b4aeb89310109018e025806300a7012400180170a02141c02980ef0e022aba031c0490096005c02080631a7e43540594063a2be204c3718003005a005c0318d6307b63612031d15f10261b8c001801700c660ac1ed8d1c80c7010400b80ae80974e9c96080aa8093018c002804b00a6175c01680170bba1abc40986e3101a1fa40248041258202d49cd80b30626315ca4f83bd18ed02d603180050096014c2eb802d002e177435788130dc620343f4804925824e6ca4f92eb1a3a34f469f83bd1a75012e05a80630bba0e7c3068013081603ac9cd875b009502d60318005002e175c0779549005a1abc4059057101a1d84aeb8041004245ac0da4085805a005c920406d802e06a2031c5dd002e01042eb806d00c6309c059801700822e2416d818303c1018e2eb802d002e01b403192c12736102c2c080851e0a50ec3af876120ae45243c183d512620772042c01722be08b440688130ec21b8c8b58d3b17621ccc69f406d805a005c68080170082)))) (q (q (ReplayFast.packedGroup 6 0x39048b580fc827303ac351808d137606c4201840b05921adc6424115aab201a6034800f01de016c075808d022a102c0e589bb035e04e400c85cd03de01c40818202835f003c0758115081602340e589bb00d200642e681ef00e2040c04e80cf2e4e05240924071805a015c07b8105039e03e403841998376030a08ac1990a5604520ccc08d00d2003c077805b011e04e60a580ab022604c40d7951e822b464c98f408f8a2a07040614069801e03ac04681cb011e48540348115081626ecaf54115811e4854a8c4069811a072c98f8401110a071c35191930852045403482332d9d023e046800f039603ac047931f080226eca23850c811f003c075808d0396023c0cc81690d4614d428e81d303ca1014205840122de479409c8f3683cb0234351841111262214a4f81f303de5b3c1e0806903ca0bc425e8c8683cb00640fb83fb0206034a0ccc513080626eca7f408f8732023404781992641074e351852b04e9072e00c808303a620cc0de41c1803206ee0da80a90373080441941a780b602440c0818f00da4a5c1e3819b87125e2a0c3c4cd2ada07bc03a81dd0c7a404c1b9805b00ee40f2073c1bd0af21a84a4f86810296066cb53851301ce0d640d387790dc60f140c3939b07460e9c097810509e619420d3c3c506b215e43508681060e527c0de819b0a1a144c073851d0a5605249cd8167072604bc347825d25e2428a0cdc1bd08ce21f20c6c6a10af2182c16484671235061e3bd8829030e143428e852b27ba1b120c3d49f10c9017e0da805f06b104b607883ad0209049628785130a5a531208ac1b90441043e233851280cb01940f24047821e5b4c0188041022a1474092836d001e449c1d190eb008e052409680f12fc603da096c11b2e4e1d7ca428084824b0454018881d001d046e1028324822b00c408a825505da0bf40078047249a066408d83ce822b0454c0a411b81de4b641b6881d123214c406c411986b204bc0a541158396043e018800e81cf143428980e72c05041e9db80be81cb55cc5ac84c8800f001c1f38f47024a3a82039c0ef001d008601080728007111c00140e1888a000a05ec43d000502de21f8002813f1104001409b8956000a03fc443000501de27e800280eb1064001405389ea000a023c12d1be900560fb801506b20076895800e802b014c00c81bd001e007430b801501ee052c0238003001203bc9cd816700b6468c4a980f0802b003c03f80030c920074b26863d02964e9c28a80f7036a04b400a97d901de041456d86b70c56016c08d83a7242a514c11e401d83ee003c03b8649004200b40298019025a04640b3868f00e90056007812d020a01fc001802d073e06f408c8167273618ac07b8169003a005203fc6490042014c00c8047029501de00780530032183407b814b0a2a06d484980ef0232041402d8167074e468c57780f1007e07ba029c14b078a03dc0a58613037a1744207909306b2000c0828119094a0e9c0b3868f00a6362c508802c80a7184c849811902ce1a3c07b8105074e052c2e88359037a103c00184a500a60cc4486807716c2460c30b92f480ef04141d381bd00b6069c182918901e221f40f7407383da00b41ac80f710ea03c4039807703de0414a7887e5104e4aac1d1836d001e052c926851503d501ce07b802d00e603940f5407386b201dc08285c306da006403994ef001d01de03b83a70ce2267202fc4a70295013e18883b5071901361b6912d009a016a025d12b0159011e252888d0cde428c28e9401005a0f940fe804700920414179892b001d01261d380f6808f1294446866f25e900fe11a85cd07f9003e00785190082052c02781350d1e082c01f81fb026100fe0208047007e1a84960804f031a4b041c28330807f003c28c80410296013c09a868f02a600fc105400f8082014c007804f00961a3c0c3820a801f017c02481c104160e9c007806280bf014c103804f0096070419c807f00c6026c02d91a300bd01fe184804f009606ec0e0853b25c60eb43c180b707ad01d62b3858726321f5422c905712861432027c04f008e0704bec896c809f137c0e0404783824b04023852b022a42b425f906d0d9e083c20787fe808f4b0405e81ef0382041c2e8810f0c3e103c001804f03ce053403a80470fc21f7c3ec8761104e1fec9eb864f0e660e8c16881310082027c0c6814b216e054a03ac1c1020e174408781ef0c3e103cab6804f0006079c05e814d0ada00b455a860b0ac62b74233856f0b0a01fc2cc807520e60954809407580ea59f47768ff90e623ea203ac19b00ea3b1413d8ecc80eb01d413f404f820e1744087840f000607bc30f868d0a32012c02784a51f92428c97a87f90ff6147429285270f521e743ec850d0b52116415c95bb088e11c407090ec820f02f40f780190416084428c81070082227c0294211808202f40a6820b03de006444f814a841f043c00c81ef03820fec3ed851d093a2024287410f821e146408b40bd83de0704103820b017a103c00c83312b22083c28c810f1116018a107c1ef022e222c09840bd8006082c10381c112da0104a7480bc841702ac28c805e817b07bc1058519022e052c05e8130841707bc3468111021e018c30f84a512a9081e2e8832a840b0c2c18480848407145406141ff853202aa0efc0c30a2a05320cdcf951d6a09f47cb41838336) (q (ReplayFast.packedGroup 6 0x242034c00b03aa0f1c0398067801600141c48159031101360238007003202ac026802d0b9a171c048812f2801013605580050c1a171c01f85cd0122185c097864d263a1fea023c00f000e00640028047040201340c2805f00ea07bc0778067082a0c1c11c40678016057c002808502b23a3202fc0830016057c100800501de017c9cd81ef0652527c3af808502b21dac48e404fa3ee07ba026c047000e06e400c4049a2c61d843c1875f20ae00141d393d5305a0524bed85dd031d011e0058007000a033c04e97df00b9010e0a4972680434a6ca7380c4800f001c020801500ad001e02080190016003c08281bd01ee0e9c07780212736001c0f78aef0bba042a003c05b01ee002c08283a7000a059c003949f078e066c0784021801e00140b380f701de01d40f7804301ce0082021c05b01ee002c08283a7000a059c1e380f107120404a9d811d1e4d008613c85c7004100d6306803e8047002c02080490209002e023800b0b9a003c01a804d000a008c0ff80430292013c09a811302a6456c8b997ca809f07fc01a8041001614541e280af01860ed48a5820101bd010e005810f0365008e01181f503c2130401a8005005a186c077804301fe4a5c50f90631e8202040ac404d8016170c01181f503c2002c00c91d12a765004016860d1162001428696b925e500d601181f5004600d4002836d009a01cc06c404d800a022c04c92ff0356068c264809b203500d62e6800a8047171c005c04700164edc0ef80470082008c00593b703de00b42b6800f009a189403488eb03fd002e0278023008e01cc01a81dd03de00b42b680050356030c06c80af001602a2027c023008e01cc01a802d000a4b040fa851501b203d4055804f02a5017e20781030031010e00284c103c203fc8204035804607740398047005a07bc00280350a3a143c03380d90ada001428e850d08b2179c3f2882721f607e41da806d015e51ec0c54035804607740f7802d0ada51f441188250fd21dbc2f4825d288a0064039805b008e008c01681ef000a009c96081f501b23cfc021982902a5008e023803500fa07d401185d703de006402183fb03de187c01380350026001428e851f0a1e0524030800f01de03640574043800a010c0fc937c806b008c2eb80190c12183401381ef03ea010401a805f03ae0804a8d87dd244a010a01ac61f000a4df4326851f00f61fe499581b4804f001401a40238046182c30485e0804701f40028023086a01cc0f78005008e03fc26081e1206e01d401a402380e6009c0118041000a036435296f1066501ee03d80c281033f84816825f03e101ee28f805c808702a425380aa805f07bc0ee92aa804b1e843b3401f80ea038200dc005026a145c719811101de016a004d3290eae1f72003c025293e0472002c02f01ba0024003800500820e3a004c041005e001400d8009003e011c0f0401f805e01cc003802f017e007c0178389000e002400d849d003200140ea83c70bc23e64802869f03d201fcbcc8e7b04ae5c8c7f14009805e01cc0048047005e01040038009276e006c00c8005003e010c03d407da48a003a03dc02f276e001c00c801f02a605340a5807b0612025c986802c8087035c02180ae8013007c0178389000e010402d801b093a006400281d5078e3e6407e8009019201f436785330ac20a848478b0480fb03b4021c0d7036a108c061401b8082006c002801f00860204260950f00fa01ec19d95d5010f252c286407d805e006c021800f000a543c04084c1003e0f340178007020e0064077838903aa3e6433480ed0a2a01f4b0080c28087006c01780070032007c02380bf00fa010c082812d00ae003c0778389078e548cb008f990cd207a2021c02f000e00142088019003e003c07781550236051c0f7401b808200bc043805b000e001400f807b022a464c00d80eb008647fc0464115800e00bc08a8019003e066428a81530296108c0a64115805e037207ec007000a3c9206ec009001d001e2cc8006811b0e2407c4007805e003c0468005005e03bc2e880eb00b6001c2b9860b081a03f442e90650982078406e83ed04b2090c2e181ef2c8a1b1c33e84ed09961b5c4cc83b303a2049c0948e5481fb00bc02d8005003e0e241e381d51e4e2c14802908f024e3dca06ec4c101f9001e01780ef00b600142e8808d003e037400383890982174407ec1e101f1001e01780050ba203740f084c101de016c04680f904b216542e1906503ba18f41f6800681f33cac80c8129024e39fc8478f7681bb011c01780ef0ba2007c2e1811e811b021c06e801f16c5021e077807b805e003a034c02d01e2015c07b80f9001500162ee8005005e007c034840f003217340f780470082075457781c480d317342078041005e00640f78005003e07dc0fa8aef020607c2019c07f1cf900be00f85d50d36177c0209538803f007c2ea802f01d6003a017c173003f0104034807b003e00bcaac80312df2588a017c06900f6007c08a8139005e021c2ef83750b9618f401990210982464c80e80bd2025021e2ec86c9190901ee9608318805f1a8c01785630aca159c0348031011a588c2e586cb010e5a1cb7c8139062639045fe402f80d200c4351808d022a176cb1185df06ea172c043801f2df204e4819863d0b0e1f743b4802b005e05847ef902101fa0c4c03d96b681fb) (ReplayFast.packedGroup 6 0x3f9c0008f9d105e407201ac00d004d00c601080f9000a00c49108f76806300d40188e7e806b001c02080351eee048c80c81271e56001462d9297262e02541574035800e031c09185df00b100c60959018805f028c04980a5091a021a016c0051426011a013c0050021008e1ba80068043177c003401f8baa001a00ec1b519c2108c707401b8062001a00cc6630981005e00085972046134cc0940159cf6401404f956d2001003e0b181d8801b172c0034009800e00241cd81cc8017176c0034009800e1b2c9c48ab2800f01040058009001e4b046c580068017003c00385d1001600340ad800500de00b4960840f0c36057c315814900c20354a9e949f030d0036007800d074e002400a80430c55003600392c1081e1744002818501de005c0c994f9030d0026020800b001204c400385d10012002c05a800500de001c207815f001a00b412f803700ea038a006c0090016146403180ef02b6001c207812f02be04140cf800d031a07bc30f864d25d21fe2006c05b0016001403780d5252e0e240ea978c8013003c00380090ae610342eb92c10ba203bc02d8019074e003401f80568033002c002809d0156024400c8184801b001c00685c30292143c28e83a700d1006603b812f209e548c3fd81d50f3a246c00f81ee801b0e9cb9340098c56058c00385d10c5603bc00281950012001c0058259048a3fdc2e191d306ba047a004c007258218ac0a88575081a0014077819500b6103c2e8800b04560e244d085c3047a061c00d4007801a17740078007001a00740048019008200840f4810b0092034a010c00d00120e9c00c8aef01b500760068019013a010402f80f6800f001c2e6800c800f0024005800f000e0e9c00680ef2582006400281ef27362bbc0d38009001e001c1d380f3002a4ba44a98823005d001e006800f01de4b04003801901224e6c00b949f03de15944ac4017801607541e38066801b010400681ff001a005c0478009074e00640028135029603b40264017801a0064005800f002e1b540f0829b03ea50040164017801a0014a9d91d10082012c458850d1e7a18d4979400d804e007400580210046002400d8041004e001c00c80cf040200d4bb783a101de016c03b85c7001a005c99587dd0f6e1da49d18322806b008401180190016033c1008009004e0e9c2e381c3002d00860058041004e00640108015006a01c40744047a102143201ac0272ede171c0078005008200840b3801903de4e4c3ea905702d65f6a010c035004e003c0ab8019000a008409981b900b9008601a8027001e03bc004802100b6192400c912b009a08040db804f02925f3c3ba8046809f249cbed404d809a452a01ac027001e03bc02d80410d9e19240048019000a01e40c280ab01ee1a3c895809d04024fec3c287ab0fd620941eb83d50d861b140d080b9034a0b4c28e852502ca157c28687cd093a1164238827d2456040c31840278082009c0278035001d013e0048057004600fe08c952306b100d60138009000a00d401f8135029a045c16d8020807f00241d38019000a00fc0c781e927aa01369fd8149104a5f6a01fc009074e03bc02d8007000a04bca91805d00ee00fa01ac009003202740558091025e52ca013c009000e00640028015001e03bc02d8027030a02ac0488077025e50043ed80e1005a07bc3cc87a30f42183482b816d100200d40424027802a00240028027026a045c03b868f004200241d3800725d21e6c41180e10c961b0a013c015001209e40028027031e06a401092e9008f1a3c1d38783104657cc36186c501720694158852501f5009e0048007025e4ba43c1879b2be6038409580028013003c02385dd0016057c01380470082041400c8131033e056c004802d024a4e6c0a48f3f2e4e07bca4f81d48013002c004815f008e0104082830b033e4e6c8c18617064a1d7c82b895307620352023c00b0012009c077805b02be04c4002806f000e01dc02081052256056c097803f81c24ba43cd40358c9a185c01f4027801602ca004c00b003201040048104803700141d38184802f001c00c81ef0d1a0822006c04f00310026005815f037202d2003c00b006a003400480070262044c00d8152800f00d40048027001e002c00380050a2a005c0ae4009804e003c0238035000e0c8400480ad0b8e254c0238035001e001c19080ad001602cc0078047073e002c01a9629001a001c00283a7124e2bb4bed851d02a21022004c00b006a00340078047000e006436a829b001200b2013c027006b0134006800f008e001c00c800b00ca00d40f7806907f644ac0c04069800a249c576406580160014aa881d5124e1b1201ac04d008e002c007801900ca04c4005800500de1a3c0cf81570266527c0ad939b025e5004851802d0c2e00d2032c04d001a003c023800702ae006400283a70266527c960939b2fd604d40c7812f280200b4306803f25d2185ca80404d808e003c077805b09061474006839f0016001c0ab803b00320134286850f02661164035814f2fd6056c419931903fa00b423282f52e7e46ac1348064809b147429d815700160014037850f026605240c788c5018a02e40d282d702e900360078047073e00140c28069009a07bc03a81ff00da1474286850f289205a490a8865001a597c2ad406d803201a40268005030a07bc03a83fb0bba))) (q (ReplayFast.packedGroup 6 0x1c40058005003a01040da80a9001a37dc667805f011206b4acd401d803a00562298041002a007ca9c4025800a476a00ec05d003a003400b85592576009200ec02b00ba003400291070042009c10680952696007402c402b80e20ffc038805d064200ac038850f029200ba015c51d06421a3c36288230ec200aa017cf7d030500a603a80771d250096010801b012900060a1800080474c24000401d828a000200dc2590001005e0348000802b0194000400f801e00540b8800100d25a3a00ac0010082050403283a880270954000401184860002007c00100d20104032841100d6535a004c00f0a1d001e01b80008007008c000c021000200c40058091000a001c0008031001a002c02f80092d82583c001806100a61f0a001c0010062002c00496c1000e017c006969b0006007c02080750c3e004400d80cb0992123c009903c8023002c00080310022002600080310016598403e80170036091400080310196001c004800d0016011c00a84c5136a123452d40178036091400080310196001c02f800d2d36002c262848f091a005a00ac51d0029006e003805f00060004004801f001a4fcc115804b00ae01d42b2861f15ae1932003c00b000e43ac0008031136a1312003c00700160004018806d0981001e0008031000e032c00588f3000200c400380cb0012002c00a802f09910046b6091e8800f000401880090016001c5b8808f2d82019c0df4007800e000c94b8010802b019c2ae4011801256e40008031001a5a6c0ce809f003e08ac00884d51e3e38d2008c0890fb62a9a003c0010062002400580d1098213140338a1680070004018800b000e5b0400d8003001a001401391e9002233bc66b801519c10046000803100165b04b0783ad002100560298075201d0046004800b200a3dcc10690070a8a37da003c003001a002c0208067000e32049218cee800f019c0008031001a01b4b4d80030012007c005855d142e001c67480c119ae390403a8ba3201e01dc52e80ef16e2489c028825104ae0a74439819c800f019c0368003001601040038075248631a2003c00100620034036969b00123dd48078007024604ac8348e7c800f002c020800701620152003c0672486000e00080310012003400580410092010c026800700ce01b4b4d805f00ea403c03b804f0aba2dc402290b7004a000a003c00b001a012400080312d8200fc002802700be583c03a857c800300140108007093a002400f800d00160104038956d0126004405e807f0a9a39f412b82451fca000401c8013033a2444808817f002a26d48e19012802b192c00e816e802700d402f401180120034ab680930176001c24e801f0016403c01d8477007a095c12882451fd23e7c171800103c617c402c81232a7600448e197a5200a56e47ef817d21e50046051849b136a048480f90051e5a136c0844007801a00840028015048a000401c8063000e04341288257003e002c03586b7067212740048011012602ec0148477017a3fa47cf82e3055a0dc431e8739002606c409e817f292e1b5c80f4029817600e419c8fe51f360ab41b88739292e402c23a813d02f604dc7944015807a0044019900e800f00140458021001a0104003809910f200a2004c009002a022c03780ef010100f605e80b71d01005601e80050012008400689b500b6023400a405b8042423a01ec021007a016c03f800d004e423c73e405b801200be0178030807b0034013900e8013008400583f9001200840068031027e00a60148e81016e4714807402980fe02f48e28e7c8013001404b800d0042007c020803d00b601ec033808b010600a406680c7001208dc20e825a807b008400f809b039200f4a8c409bab46008400f97c4812f008400583f8812b025c04a807f017a3a1a04bce89204a027c81640959d1602dc81340939ef202f47ba40298052007c208409181161302047c03727e5006e00d80e4811b006c2d04007855e001a045c83b000d021e00d84d8810b006c5a6408380360de2040c01b03b500f600d803c80fb4544003407b8036519a03cc01b174d01ce00d8a4e80e34c5c003406f8036569a036d3b3000d01ae997800680d31acc00340678d96001a032c6b1000d018e34e800680c3006c6bd405f803601ba02ec01b078d016e00d81d880af006c53e404f80362a0a026c01b187d012e00d8a7e8093006c6c64047803632a2021c01b195900fe00d8d7e806f0e1c003400f8036003a01ac01b00a606d46bf8d79194a35ecbd486910c3e0c242b284cf100d00c600385df000e172c0138007203200d4806809f1cfe095c7f385d5048a0944a4b80011f3a4054018803f06e200dc80182cf058e40747ee8a0d0b3e5caa01fc007201a406404f8e7f006a175412282511f3a525c80a8031014200040f1953b04ae3f9c19c813f1eee00fc0028120807f02e40008f2b067a05ec1678191203900c600d9019013e39fc01a803f067200c409d91fd067900c600d803f067211f480c809f1cfe095c7f38001055a00d40188f77017204dc795833d09aa0be41e681971eb900fe00d9019013e39fc12b8fe700020ab401a83710e7200dc801813f1eee02e431c8177079500de1568037017204fc7bb4037a1fe1ce423e863902f205f4795813b1eed00d60039019001a00d4806809f1cfe4d5402c82571db2176c12282510be2) (q (ReplayFast.packedGroup 2 0x429d800b000e01bcad1853b0011002e010800b000214ec02e8017000a00b400d809500325c2c35e850f2a1e4cfa005c005005a008c00d800c800300140058087001e01c4012802100460004006c085000e0034009801100e601e40468077014e00a47c28f3b0aa23f3a007c021001d002e010800f002a) (ReplayFast.packedGroup 0 0x3000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38208 : (runProg 6 (evenMask 217) (s38208,get4 s38208 0) p38208).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h63 h64 h84 h93 h102 h106 h108 h109 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have u98 := (R (R (R (R u106 (R Z2183 u105 105) 106) u108 108) u110 110) u122 122)
  have u74 := (R (R (R (R u106 (R Z2185 u105 105) 106) u108 108) u110 110) u122 122)
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u10 := (R u74 Z440 74)
  have u34 := (R u98 Z1712 98)
  have good : Claims4 f s38208 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3831,(R Z7734 u28 28),(R u1 Z3 1)⟩,⟨Z882,Z4723,Z882,Z882⟩,⟨(R u98 (R u65 Z1689 65) 98),Z5305,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R Z2767 u125 125),Z5807,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z308 7),Z4071,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1088,Z4834,Z1088,Z1088⟩,⟨(R u7 Z1993 7),Z5409,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R (R Z6844 u28 28) u108 108),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125)⟩⟩,⟨⟨Z503,(R Z4315 u93 93),Z503,Z503⟩,⟨(R u84 Z1227 84),Z4954,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2259,(R Z5515 u93 93),Z2259,Z2259⟩,⟨Z3384,Z7189,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z716 7),Z4485,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u84 Z1437 84),Z5196,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u121 Z2551 121),Z5636,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3614,Z7458,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3881,(R (R Z7765 u28 28) u108 108),(R u65 Z29 65)⟩,⟨Z935,(R Z4770 u93 93),Z935,Z935⟩,⟨Z1788,(R (R Z5329 u93 93) u102 102),Z1788,Z1788⟩,⟨(R u63 Z2833 63),Z5855,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u71 Z330 71),Z4115,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1125,(R Z4856 u102 102),Z1125,Z1125⟩,⟨Z2036,(R Z5432 u102 102),Z2036,Z2036⟩,⟨(R u121 Z3059 121),(R Z6880 u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z545,Z4361,Z545,Z545⟩,⟨Z1288,(R Z4976 u93 93),Z1288,Z1288⟩,⟨(R u63 Z2409 63),(R (R Z5538 u93 93) u102 102),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3454,Z7241,Z3454,Z3454⟩⟩,⟨⟨Z758,(R Z4534 u102 102),Z758,Z758⟩,⟨(R Z1547 u93 93),Z5218,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2633,(R Z5661 u102 102),Z2633,Z2633⟩,⟨Z3658,(R Z7535 u108 108),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3990,(R Z7845 u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z4792,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1827,Z5350,Z1827,Z1827⟩,⟨Z2874,Z6759,Z2874,Z2874⟩⟩,⟨⟨(R u71 Z362 71),(R Z4259 u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1163 71),Z4894,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2077 u102 102),(R Z5455 u102 102),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6972 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u74 Z584 74),(R Z4402 u93 93),(R u74 Z584 74),(R u74 Z584 74)⟩,⟨(R Z1364 u28 28),Z4998,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u46 Z2458 46),(R Z5575 u93 93),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3517,(R Z7283 u108 108),Z3517,Z3517⟩⟩,⟨⟨Z794,Z4609,Z794,Z794⟩,⟨Z1584,Z5241,Z1584,Z1584⟩,⟨(R u116 Z2694 116),Z5698,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3742,(R Z7594 u28 28),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4027,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1038,(R Z4813 u93 93),Z1038,Z1038⟩,⟨(R Z1897 u45 45),Z5383,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2913,(R Z6802 u108 108),Z2913,Z2913⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4290,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R Z1203 u20 20),Z4934,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2214,Z5491,Z2214,Z2214⟩,⟨Z3333,Z7004,Z3333,Z3333⟩⟩,⟨⟨(R (R Z673 u10 10) u30 30),Z4446,(R (R Z673 u10 10) u30 30),(R (R Z673 u10 10) u30 30)⟩,⟨Z1390,Z5037,Z1390,Z1390⟩,⟨(R (R Z2506 u108 108) u110 110),(R Z5601 u102 102),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3564,Z7364,Z3564,Z3564⟩⟩,⟨⟨Z811,Z4674,Z811,Z811⟩,⟨Z1638,(R Z5265 u102 102),Z1638,Z1638⟩,⟨(R u116 Z2713 116),(R Z5738 u102 102),(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨Z3786,(R Z7678 u108 108),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3854,(R Z7740 u28 28),(R u1 Z7 1)⟩,⟨(R Z890 u20 20),(R Z4737 u93 93),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R u65 Z1704 65),(R Z5313 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2800 126),Z5814,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4079 u102 102),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4840,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2007 71),Z5415,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3021 57),Z6851,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z518,Z4322,Z518,Z518⟩,⟨(R u57 Z1239 57),Z4960,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2264 u42 42),(R (R Z5521 u93 93) u102 102),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3390,Z7195,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z723 7),Z4490,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1443,Z5202,Z1443,Z1443⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z5641,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3619,(R Z7479 u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3886,Z7779,(R u65 Z33 65)⟩,⟨(R Z942 u20 20),Z4777,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1796,(R Z5335 u93 93),Z1796,Z1796⟩,⟨Z2838,Z5864,Z2838,Z2838⟩⟩,⟨⟨Z334,(R Z4199 u93 93),Z334,Z334⟩,⟨Z1129,Z4872,Z1129,Z1129⟩,⟨Z2046,Z5438,Z2046,Z2046⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6916,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z555,(R Z4371 u93 93),Z555,Z555⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),Z4982,(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58)⟩,⟨(R Z2423 u45 45),(R Z5553 u93 93),(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3472,(R Z7250 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z771,(R Z4542 u102 102),Z771,Z771⟩,⟨Z1558,(R Z5223 u93 93),Z1558,Z1558⟩,⟨(R Z2638 u52 52),Z5676,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3672,Z7551,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3997,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1008 84),Z4796,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1843 u52 52),Z5357,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2878,(R Z6775 u108 108),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z366 71),Z4264,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1171 71),Z4899,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2081,(R Z5460 u102 102),Z2081,Z2081⟩,⟨(R u126 Z3301 126),Z6979,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z599,(R Z4413 u93 93),Z599,Z599⟩,⟨Z1374,(R Z5006 u102 102),Z1374,Z1374⟩,⟨(R u46 Z2467 46),(R Z5581 u93 93),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3524,Z7298,Z3524,Z3524⟩⟩,⟨⟨Z799,Z4615,Z799,Z799⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5247 u102 102),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u116 Z2700 116),Z5705,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3753,Z7602,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4041,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1053,(R Z4819 u93 93),Z1053,Z1053⟩,⟨(R Z1920 u102 102),Z5387,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u116 Z2923 116),Z6813,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u106 (R u74 Z470 74) 106),Z4294,(R u106 (R u74 Z470 74) 106),(R u106 (R u74 Z470 74) 106)⟩,⟨Z1210,Z4939,Z1210,Z1210⟩,⟨Z2234,Z5496,Z2234,Z2234⟩,⟨Z3341,(R Z7018 u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u74 Z683 74),Z4454,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R u84 Z1422 84),Z5042,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u57 Z2515 57),(R Z5605 u102 102),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3570,(R Z7407 u108 108),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z840 65),Z4686,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1644,Z5280,Z1644,Z1644⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z5745 u102 102),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3803,(R (R Z7693 u28 28) u108 108),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3861,(R Z7751 u28 28),(R u1 Z14 1)⟩,⟨Z897,Z4744,Z897,Z897⟩,⟨(R (R u98 (R Z1761 u66 66) 98) u102 102),Z5318,(R (R u98 (R Z1761 u66 66) 98) u102 102),(R (R u98 (R Z1761 u66 66) 98) u102 102)⟩,⟨(R u126 Z2813 126),Z5841,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4096,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1107,Z4845,Z1107,Z1107⟩,⟨(R u71 Z2016 71),(R Z5422 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6864,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z526,Z4335,Z526,Z526⟩,⟨(R u57 Z1248 57),Z4964,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),(R Z5527 u93 93),(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨Z3427,(R Z7211 u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z739 71),Z4506,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5208 u93 93),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u116 (R u98 Z2589 98) 116),Z5648,(R u116 (R u98 Z2589 98) 116),(R u116 (R u98 Z2589 98) 116)⟩,⟨Z3645,(R Z7491 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3963,Z7790,(R u1 Z41 1)⟩,⟨(R u84 Z947 84),Z4781,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1813,Z5340,Z1813,Z1813⟩,⟨Z2848,(R Z6727 u108 108),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z338 7),Z4234,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1139 7),Z4884,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2055,(R Z5443 u102 102),Z2055,Z2055⟩,⟨(R u116 Z3106 116),(R Z6942 u108 108),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R Z571 u28 28),(R (R Z4380 u93 93) u102 102),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u74 Z1326 74),Z4987,(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨Z2432,(R Z5566 u93 93),Z2432,Z2432⟩,⟨Z3491,(R Z7256 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z779,(R Z4547 u102 102),Z779,Z779⟩,⟨(R u63 Z1563 63),(R Z5229 u93 93),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u116 Z2645 116),Z5688,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3691,Z7577,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4002,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z4801,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u116 Z1850 116),Z5361,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6784,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4269 u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1182,(R Z4923 u93 93),Z1182,Z1182⟩,⟨Z2194,Z5475,Z2194,Z2194⟩,⟨(R u126 Z3305 126),Z6987,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u109 Z632 109),Z4421,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1379,(R Z5010 u102 102),Z1379,Z1379⟩,⟨Z2488,Z5589,Z2488,Z2488⟩,⟨Z3531,Z7334,Z3531,Z3531⟩⟩,⟨⟨Z803,Z4655,Z803,Z803⟩,⟨Z1606,Z5253,Z1606,Z1606⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z5721 u102 102),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z3762,Z7615,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z268,Z4055,Z268,Z268⟩,⟨Z1072,(R Z4823 u93 93),Z1072,Z1072⟩,⟨(R (R Z1947 u34 34) u54 54),Z5399,(R (R Z1947 u34 34) u54 54),(R (R Z1947 u34 34) u54 54)⟩,⟨(R u57 Z2941 57),(R Z6825 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u106 (R u74 Z482 74) 106),Z4299,(R u106 (R u74 Z482 74) 106),(R u106 (R u74 Z482 74) 106)⟩,⟨Z1217,Z4945,Z1217,Z1217⟩,⟨(R (R Z2239 u105 105) u108 108),Z5501,(R (R Z2239 u105 105) u108 108),(R (R Z2239 u105 105) u108 108)⟩,⟨Z3355,Z7028,Z3355,Z3355⟩⟩,⟨⟨(R u74 Z690 74),Z4462,(R u74 Z690 74),(R u74 Z690 74)⟩,⟨Z1427,Z5047,Z1427,Z1427⟩,⟨(R u121 Z2535 121),Z5620,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3579,(R Z7440 u108 108),Z3579,Z3579⟩⟩,⟨⟨(R u65 Z849 65),Z4698,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1653,Z5295,Z1653,Z1653⟩,⟨Z2746,Z5796,Z2746,Z2746⟩,⟨Z3823,Z7704,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3866,(R (R Z7759 u28 28) u108 108),(R u1 Z18 1)⟩,⟨(R u84 Z905 84),Z4748,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1773,Z5324,Z1773,Z1773⟩,⟨Z2826,Z5848,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z326 71),Z4107,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1114,(R Z4852 u102 102),Z1114,Z1114⟩,⟨(R u71 Z2022 71),(R Z5427 u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3046 121),(R Z6870 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z540,Z4346,Z540,Z540⟩,⟨(R u121 Z1271 121),(R Z4970 u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R (R Z5533 u93 93) u102 102),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3441,(R Z7223 u108 108),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z746 71),(R Z4526 u102 102),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u126 Z1542 126),Z5213,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u116 (R u98 Z2602 98) 116),(R Z5657 u102 102),(R u116 (R u98 Z2602 98) 116),(R u116 (R u98 Z2602 98) 116)⟩,⟨Z3652,(R Z7522 u28 28),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3985,Z7826,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z997 84),Z4786,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1817,Z5346,Z1817,Z1817⟩,⟨Z2863,Z6753,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z342 7),Z4247,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1146 7),Z4889,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2073,Z5449,Z2073,Z2073⟩,⟨(R u126 Z3203 126),(R Z6961 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u74 Z575 74),(R Z4395 u93 93),(R u74 Z575 74),(R u74 Z575 74)⟩,⟨Z1341,Z4993,Z1341,Z1341⟩,⟨(R Z2452 u127 127),(R Z5570 u93 93),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3501,Z7273,Z3501,Z3501⟩⟩,⟨⟨Z787,Z4599,Z787,Z787⟩,⟨(R u63 Z1569 63),Z5235,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2651,Z5693,Z2651,Z2651⟩,⟨Z3719,(R Z7590 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4014,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z4807,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1871,(R Z5368 u102 102),Z1871,Z1871⟩,⟨(R u116 Z2909 116),Z6790,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R u1 Z401 1),Z4278,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1196,Z4930,Z1196,Z1196⟩,⟨Z2204,Z5479,Z2204,Z2204⟩,⟨Z3319,(R Z6996 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z654,Z4434,Z654,Z654⟩,⟨Z1386,Z5025,Z1386,Z1386⟩,⟨(R (R Z2501 u108 108) u110 110),Z5594,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3547,(R Z7353 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z807,Z4665,Z807,Z807⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5259 u102 102),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u116 Z2709 116),(R Z5733 u102 102),(R u116 Z2709 116),(R u116 Z2709 116)⟩,⟨Z3778,(R Z7633 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4062,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1076,Z4829,Z1076,Z1076⟩,⟨(R u7 Z1986 7),Z5404,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6838,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z496,Z4306,Z496,Z496⟩,⟨Z1222,Z4949,Z1222,Z1222⟩,⟨Z2249,(R Z5509 u93 93),Z2249,Z2249⟩,⟨Z3373,Z7173,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z707 7),(R Z4471 u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u84 Z1431 84),Z5052,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u121 Z2544 121),Z5632,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3594,(R (R Z7449 u28 28) u108 108),Z3594,Z3594⟩⟩,⟨⟨(R u65 Z856 65),Z4715,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1657,Z5300,Z1657,Z1657⟩,⟨Z2758,Z5800,Z2758,Z2758⟩,⟨Z3827,Z7717,Z3827,Z3827⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3832,(R Z7736 u28 28),(R u1 Z4 1)⟩,⟨(R Z885 u20 20),Z4734,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z5307,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R Z2769 u125 125),Z5808,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z309 7),Z4072,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4835,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1995 7),Z5410,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3018,(R Z6845 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z512,Z4318,Z512,Z512⟩,⟨Z1228,(R Z4955 u102 102),Z1228,Z1228⟩,⟨Z2260,(R Z5516 u93 93),Z2260,Z2260⟩,⟨Z3385,Z7191,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z719 7),Z4486,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u84 Z1438 84),(R Z5197 u102 102),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2556,Z5638,Z2556,Z2556⟩,⟨Z3615,Z7469,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3882,(R Z7767 u28 28),(R u65 Z30 65)⟩,⟨(R Z938 u20 20),Z4772,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1790,(R Z5331 u93 93),Z1790,Z1790⟩,⟨(R u63 Z2834 63),Z5857,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u71 Z331 71),Z4189,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1126,(R Z4857 u102 102),Z1126,Z1126⟩,⟨Z2041,Z5434,Z2041,Z2041⟩,⟨(R u121 Z3060 121),Z6905,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z546,Z4362,Z546,Z546⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z4977 u93 93),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u63 Z2411 63),(R (R Z5539 u93 93) u102 102),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3469,(R Z7244 u108 108),Z3469,Z3469⟩⟩,⟨⟨Z761,(R Z4535 u102 102),Z761,Z761⟩,⟨Z1553,Z5219,Z1553,Z1553⟩,⟨(R Z2634 u52 52),Z5673,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3660,Z7538,Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3994 u93 93),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z4793,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1836,(R Z5352 u102 102),Z1836,Z1836⟩,⟨(R Z2875 u127 127),(R Z6760 u108 108),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4260 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1165 71),Z4895,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2078 u102 102),(R Z5457 u102 102),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6973,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u74 Z586 74),(R Z4403 u93 93),(R u74 Z586 74),(R u74 Z586 74)⟩,⟨Z1368,Z4999,Z1368,Z1368⟩,⟨Z2459,(R Z5577 u93 93),Z2459,Z2459⟩,⟨Z3519,Z7286,Z3519,Z3519⟩⟩,⟨⟨Z796,Z4611,Z796,Z796⟩,⟨Z1585,Z5242,Z1585,Z1585⟩,⟨(R u116 (R u84 Z2696 84) 116),Z5699,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3749,(R Z7596 u28 28),Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4030,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1044,(R Z4814 u93 93),Z1044,Z1044⟩,⟨(R u109 Z1908 109),Z5384,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R u116 Z2916 116),Z6805,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u65 Z424 65),Z4291,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1205 u20 20),Z4935,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2215,Z5492,Z2215,Z2215⟩,⟨Z3335,(R Z7005 u108 108),Z3335,Z3335⟩⟩,⟨⟨(R u74 Z679 74),Z4447,(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1391,Z5038,Z1391,Z1391⟩,⟨Z2507,(R Z5602 u102 102),Z2507,Z2507⟩,⟨Z3566,Z7365,Z3566,Z3566⟩⟩,⟨⟨(R u1 Z814 1),Z4679,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1640,(R Z5266 u102 102),Z1640,Z1640⟩,⟨Z2719,(R Z5740 u102 102),Z2719,Z2719⟩,⟨Z3787,(R Z7688 u28 28),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3858,(R Z7748 u28 28),(R u1 Z11 1)⟩,⟨(R u84 Z891 84),Z4738,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u106 (R u98 Z1740 98) 106),Z5314,(R u106 (R u98 Z1740 98) 106),(R u106 (R u98 Z1740 98) 106)⟩,⟨(R u126 Z2803 126),Z5838,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4086,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1103,Z4842,Z1103,Z1103⟩,⟨(R u71 Z2010 71),(R Z5418 u93 93),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3022 57),(R Z6852 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z519,Z4323,Z519,Z519⟩,⟨(R u57 Z1242 57),Z4961,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u109 Z2336 109),(R Z5523 u93 93),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3422,(R Z7198 u108 108),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z725 7),Z4494,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1461,Z5203,Z1461,Z1461⟩,⟨(R (R (R Z2584 u34 34) u52 52) u58 58),Z5643,(R (R (R Z2584 u34 34) u52 52) u58 58),(R (R (R Z2584 u34 34) u52 52) u58 58)⟩,⟨Z3620,Z7482,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3923,Z7781,(R (R u65 Z34 65) u66 66)⟩,⟨Z943,Z4778,Z943,Z943⟩,⟨Z1799,(R Z5336 u93 93),Z1799,Z1799⟩,⟨(R u63 Z2840 63),Z5866,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u7 Z335 7),Z4205,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1132 7),Z4873,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2047,Z5439,Z2047,Z2047⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6920,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z564,(R Z4374 u93 93),Z564,Z564⟩,⟨(R u74 Z1317 74),Z4984,(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨(R u109 Z2428 109),(R Z5554 u93 93),(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3475,(R Z7252 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z774,(R Z4543 u102 102),Z774,Z774⟩,⟨Z1559,(R (R Z5224 u93 93) u102 102),Z1559,Z1559⟩,⟨(R u116 Z2640 116),Z5677,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3674,(R Z7557 u108 108),Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z163,Z3998,Z163,Z163⟩,⟨(R u116 (R u84 Z1009 84) 116),Z4797,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u98 Z1845 98),Z5358,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2888,Z6780,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z367 71),Z4265,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1172 71),Z4901,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2082 u102 102),(R Z5461 u102 102),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u126 Z3302 126),(R Z6982 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z620,(R Z4414 u93 93),Z620,Z620⟩,⟨Z1375,(R Z5007 u102 102),Z1375,Z1375⟩,⟨(R u46 Z2469 46),(R Z5582 u93 93),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3527,Z7320,Z3527,Z3527⟩⟩,⟨⟨Z800,Z4650,Z800,Z800⟩,⟨(R (R Z1603 u93 93) u127 127),Z5249,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z5718 u102 102),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3754,Z7604,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4042,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1056,(R Z4820 u93 93),Z1056,Z1056⟩,⟨(R u46 Z1926 46),Z5388,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2924,(R Z6814 u108 108),Z2924,Z2924⟩⟩,⟨⟨(R u106 (R u74 Z473 74) 106),Z4295,(R u106 (R u74 Z473 74) 106),(R u106 (R u74 Z473 74) 106)⟩,⟨Z1212,Z4940,Z1212,Z1212⟩,⟨(R (R Z2236 u105 105) u108 108),Z5497,(R (R Z2236 u105 105) u108 108),(R (R Z2236 u105 105) u108 108)⟩,⟨Z3351,Z7019,Z3351,Z3351⟩⟩,⟨⟨(R u74 Z684 74),Z4455,(R u74 Z684 74),(R u74 Z684 74)⟩,⟨Z1424,Z5043,Z1424,Z1424⟩,⟨(R u57 Z2516 57),(R Z5606 u102 102),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3572,(R Z7413 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u65 Z843 65),Z4687,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1646,Z5283,Z1646,Z1646⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z5747 u102 102),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3805,(R Z7694 u28 28),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3862,(R Z7753 u28 28),(R u1 Z15 1)⟩,⟨Z899,Z4745,Z899,Z899⟩,⟨Z1765,Z5320,Z1765,Z1765⟩,⟨(R u126 Z2816 126),Z5843,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4098,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1108,Z4846,Z1108,Z1108⟩,⟨(R u71 Z2018 71),(R Z5424 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3032 57),(R Z6865 u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z529,Z4343,Z529,Z529⟩,⟨(R u57 Z1253 57),(R Z4966 u93 93),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R Z5528 u93 93),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125)⟩,⟨Z3428,Z7214,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z740 71),Z4508,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5209,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u98 Z2596 98),Z5650,(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3647,(R Z7502 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z88,Z3967,(R Z7791 u108 108),Z88⟩,⟨(R u84 Z948 84),Z4782,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1814,(R Z5341 u102 102),Z1814,Z1814⟩,⟨Z2852,Z6730,Z2852,Z2852⟩⟩,⟨⟨(R u7 Z339 7),Z4243,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1141 7),Z4885,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2061,Z5445,Z2061,Z2061⟩,⟨(R u116 Z3115 116),Z6945,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R (R Z572 u10 10) u28 28),(R Z4386 u93 93),(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,⟨(R u74 Z1328 74),Z4988,(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨Z2434,(R Z5567 u93 93),Z2434,Z2434⟩,⟨Z3495,Z7258,Z3495,Z3495⟩⟩,⟨⟨Z780,Z4594,Z780,Z780⟩,⟨Z1564,(R Z5230 u93 93),Z1564,Z1564⟩,⟨(R u116 Z2646 116),Z5689,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3696,(R Z7578 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z185,Z4003,Z185,Z185⟩,⟨(R u84 Z1013 84),(R Z4802 u102 102),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u116 (R u98 Z1856 98) 116),(R Z5364 u102 102),(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,⟨(R u116 Z2905 116),Z6786,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z386,(R Z4270 u102 102),Z386,Z386⟩,⟨Z1184,Z4925,Z1184,Z1184⟩,⟨Z2196,Z5476,Z2196,Z2196⟩,⟨(R u126 Z3306 126),(R Z6988 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u109 Z638 109),Z4422,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1381,Z5022,Z1381,Z1381⟩,⟨Z2489,Z5591,Z2489,Z2489⟩,⟨Z3534,Z7337,Z3534,Z3534⟩⟩,⟨⟨Z804,Z4659,Z804,Z804⟩,⟨Z1614,Z5254,Z1614,Z1614⟩,⟨(R u116 Z2706 116),(R Z5722 u102 102),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3763,(R Z7623 u108 108),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z269,Z4057,Z269,Z269⟩,⟨(R Z1073 u93 93),(R Z4824 u93 93),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z1977,Z5400,Z1977,Z1977⟩,⟨(R u57 Z2945 57),Z6832,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u106 (R u74 Z485 74) 106),Z4301,(R u106 (R u74 Z485 74) 106),(R u106 (R u74 Z485 74) 106)⟩,⟨(R u84 Z1219 84),Z4946,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2241 u105 105),Z5503,(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨Z3357,Z7030,Z3357,Z3357⟩⟩,⟨⟨(R u74 Z695 74),Z4463,(R u74 Z695 74),(R u74 Z695 74)⟩,⟨(R u84 Z1428 84),Z5048,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u121 Z2538 121),Z5621,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3589,(R Z7444 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z851 65),Z4702,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1654,Z5296,Z1654,Z1654⟩,⟨Z2751,Z5797,Z2751,Z2751⟩,⟨Z3824,Z7713,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R Z7760 u28 28),(R u65 Z25 65)⟩,⟨Z908,Z4749,Z908,Z908⟩,⟨Z1779,Z5325,Z1779,Z1779⟩,⟨(R u63 Z2827 63),Z5850,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u71 Z327 71),Z4111,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1121,(R Z4853 u102 102),Z1121,Z1121⟩,⟨(R u71 Z2023 71),(R Z5428 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3047 121),(R Z6874 u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z541,Z4350,Z541,Z541⟩,⟨(R u121 Z1276 121),(R Z4972 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u46 (R (R Z2370 u42 42) u45 45) 46),(R (R Z5535 u93 93) u102 102),(R u46 (R (R Z2370 u42 42) u45 45) 46),(R u46 (R (R Z2370 u42 42) u45 45) 46)⟩,⟨Z3443,Z7224,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z748 71),(R Z4527 u102 102),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u126 Z1544 126),Z5215,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2613,(R Z5658 u102 102),Z2613,Z2613⟩,⟨Z3653,(R Z7524 u28 28),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3986,(R Z7827 u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z999 84),Z4787,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1818,Z5347,Z1818,Z1818⟩,⟨Z2864,(R Z6754 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u7 Z343 7),Z4248,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1148 7),Z4890,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2074,Z5450,Z2074,Z2074⟩,⟨(R u126 Z3208 126),Z6962,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z577,(R Z4396 u93 93),Z577,Z577⟩,⟨Z1355,Z4995,Z1355,Z1355⟩,⟨Z2454,(R Z5572 u93 93),Z2454,Z2454⟩,⟨Z3503,(R Z7274 u108 108),Z3503,Z3503⟩⟩,⟨⟨Z788,Z4602,Z788,Z788⟩,⟨(R u63 Z1571 63),(R Z5236 u102 102),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2656,Z5694,Z2656,Z2656⟩,⟨Z3725,(R Z7591 u28 28),Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z194,Z4022,Z194,Z194⟩,⟨(R u84 Z1017 84),Z4809,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1893 u45 45),(R Z5369 u102 102),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u116 Z2910 116),Z6792,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u1 Z402 1),Z4285,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1197,Z4931,Z1197,Z1197⟩,⟨Z2207,Z5488,Z2207,Z2207⟩,⟨Z3320,(R (R Z6997 u28 28) u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u46 Z656 46),Z4435,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1387,Z5026,Z1387,Z1387⟩,⟨(R (R Z2502 u108 108) u110 110),Z5595,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3548,(R Z7356 u28 28),Z3548,Z3548⟩⟩,⟨⟨Z808,Z4666,Z808,Z808⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5261 u102 102),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z5734 u102 102),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z3780,Z7636,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u102 102),(R Z4067 u93 93),(R (R Z295 u66 66) u102 102),(R (R Z295 u66 66) u102 102)⟩,⟨Z1077,Z4831,Z1077,Z1077⟩,⟨(R u7 Z1987 7),Z5405,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2955 121),(R Z6839 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z497,Z4307,Z497,Z497⟩,⟨Z1223,Z4950,Z1223,Z1223⟩,⟨Z2250,(R (R Z5510 u93 93) u102 102),Z2250,Z2250⟩,⟨Z3375,Z7176,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z710 7),Z4477,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1433,Z5054,Z1433,Z1433⟩,⟨(R u121 Z2547 121),Z5633,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3596,(R Z7450 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z859,Z4716,Z859,Z859⟩,⟨Z1658,Z5301,Z1658,Z1658⟩,⟨Z2761,Z5802,Z2761,Z2761⟩,⟨Z3828,(R Z7723 u108 108),Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3833,(R (R Z7737 u28 28) u108 108),(R u1 Z5 1)⟩,⟨(R Z886 u20 20),Z4735,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z5308,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R Z2770 u125 125),Z5809,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z314 7),Z4074,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4836,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1996 7),Z5412,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6847 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z514,Z4319,Z514,Z514⟩,⟨Z1232,Z4957,Z1232,Z1232⟩,⟨Z2261,(R Z5518 u93 93),Z2261,Z2261⟩,⟨Z3386,(R Z7192 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z720 7),Z4487,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1439,Z5199,Z1439,Z1439⟩,⟨Z2560,Z5639,Z2560,Z2560⟩,⟨Z3616,(R Z7470 u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3883,Z7777,(R u65 Z31 65)⟩,⟨(R Z940 u20 20),(R Z4773 u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1791,(R Z5333 u93 93),Z1791,Z1791⟩,⟨(R u63 Z2836 63),Z5858,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z332 71),Z4191,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1127,Z4869,Z1127,Z1127⟩,⟨Z2042,Z5436,Z2042,Z2042⟩,⟨(R Z3069 u127 127),(R Z6907 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z551,Z4363,Z551,Z551⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),Z4979,(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58)⟩,⟨(R u63 Z2418 63),(R (R Z5540 u93 93) u102 102),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3470,Z7247,Z3470,Z3470⟩⟩,⟨⟨Z764,(R Z4537 u102 102),Z764,Z764⟩,⟨Z1554,Z5220,Z1554,Z1554⟩,⟨(R Z2635 u52 52),Z5674,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3661,Z7547,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z141,(R Z3995 u93 93),Z141,Z141⟩,⟨(R u116 (R u84 Z1006 84) 116),Z4794,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R (R Z1839 u34 34) u52 52),Z5354,(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,⟨(R Z2876 u127 127),Z6761,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z364 71),Z4262,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1167 71),Z4896,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2079 u102 102),(R Z5458 u102 102),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6975,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z589,(R Z4407 u93 93),Z589,Z589⟩,⟨Z1370,Z5000,Z1370,Z1370⟩,⟨Z2461,(R Z5578 u93 93),Z2461,Z2461⟩,⟨Z3521,(R Z7287 u108 108),Z3521,Z3521⟩⟩,⟨⟨Z797,Z4613,Z797,Z797⟩,⟨(R Z1600 u93 93),Z5244,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u116 Z2697 116),Z5702,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3750,Z7600,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4038,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1046,(R (R Z4815 u93 93) u102 102),Z1046,Z1046⟩,⟨(R u109 Z1911 109),Z5385,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨Z2920,(R Z6808 u28 28),Z2920,Z2920⟩⟩,⟨⟨(R u65 Z427 65),Z4292,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1207 u20 20),Z4937,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2232,Z5494,Z2232,Z2232⟩,⟨Z3337,Z7006,Z3337,Z3337⟩⟩,⟨⟨Z680,Z4450,Z680,Z680⟩,⟨Z1392,Z5039,Z1392,Z1392⟩,⟨(R u57 Z2509 57),(R Z5603 u102 102),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3568,(R Z7366 u108 108),Z3568,Z3568⟩⟩,⟨⟨(R u1 Z817 1),Z4682,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1641,Z5278,Z1641,Z1641⟩,⟨Z2735,(R Z5741 u102 102),Z2735,Z2735⟩,⟨Z3789,(R Z7690 u28 28),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3859,(R Z7749 u28 28),(R u1 Z12 1)⟩,⟨(R u84 Z892 84),Z4739,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u106 (R u98 Z1746 98) 106),Z5315,(R u106 (R u98 Z1746 98) 106),(R u106 (R u98 Z1746 98) 106)⟩,⟨(R u126 Z2807 126),Z5839,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4093,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1104,Z4843,Z1104,Z1104⟩,⟨(R u71 Z2012 71),(R Z5419 u93 93),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6853,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z522,(R Z4326 u102 102),Z522,Z522⟩,⟨(R u57 Z1244 57),Z4962,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R Z5525 u93 93),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125)⟩,⟨Z3424,Z7199,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z733 71),Z4498,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5205,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R (R Z2585 u34 34) u54 54) u58 58),Z5644,(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R (R Z2585 u34 34) u54 54) u58 58)⟩,⟨Z3642,(R Z7483 u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3939,(R Z7787 u108 108),(R u1 Z36 1)⟩,⟨(R u84 Z944 84),Z4779,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1802,(R Z5337 u93 93),Z1802,Z1802⟩,⟨(R u63 Z2842 63),Z5869,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u7 Z336 7),Z4227,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1135 7),Z4874,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2052,Z5440,Z2052,Z2052⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6926,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z569 u10 10) u28 28),(R Z4375 u93 93),(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,⟨(R u74 Z1320 74),Z4985,(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨(R u109 Z2429 109),(R Z5556 u93 93),(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3488,(R (R Z7253 u28 28) u108 108),Z3488,Z3488⟩⟩,⟨⟨Z775,(R Z4544 u102 102),Z775,Z775⟩,⟨(R u63 Z1560 63),(R Z5226 u93 93),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u116 Z2642 116),Z5678,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3689,(R Z7563 u108 108),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3999,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1010 84),(R Z4799 u93 93),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u116 (R u98 Z1847 98) 116),Z5359,(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6782,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),Z4266,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1174 71),Z4921,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2189,(R Z5462 u102 102),Z2189,Z2189⟩,⟨(R u126 Z3303 126),Z6985,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z621 u45 45),(R Z4415 u93 93),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1376,(R Z5008 u102 102),Z1376,Z1376⟩,⟨Z2472,(R Z5584 u93 93),Z2472,Z2472⟩,⟨Z3528,(R Z7322 u28 28),Z3528,Z3528⟩⟩,⟨⟨Z801,Z4651,Z801,Z801⟩,⟨(R Z1604 u127 127),Z5251,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z5719 u102 102),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,⟨Z3756,Z7613,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z247,Z4043,Z247,Z247⟩,⟨Z1062,(R Z4821 u93 93),Z1062,Z1062⟩,⟨Z1928,Z5397,Z1928,Z1928⟩,⟨Z2928,Z6815,Z2928,Z2928⟩⟩,⟨⟨(R u106 (R u74 Z476 74) 106),Z4296,(R u106 (R u74 Z476 74) 106),(R u106 (R u74 Z476 74) 106)⟩,⟨(R u84 Z1213 84),(R Z4941 u102 102),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z2237 u105 105) u108 108),Z5499,(R (R Z2237 u105 105) u108 108),(R (R Z2237 u105 105) u108 108)⟩,⟨Z3352,Z7021,Z3352,Z3352⟩⟩,⟨⟨Z686,Z4458,Z686,Z686⟩,⟨(R u84 Z1425 84),Z5044,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u57 Z2518 57),Z5618,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3574,(R Z7419 u108 108),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z845 65),Z4688,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1651,Z5293,Z1651,Z1651⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z5748 u102 102),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3806,(R Z7696 u28 28),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3863,(R Z7754 u28 28),(R u1 Z16 1)⟩,⟨(R u84 Z901 84),Z4746,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1768,Z5321,Z1768,Z1768⟩,⟨(R Z2821 u102 102),Z5844,(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨(R u71 Z324 71),Z4099,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1109,Z4847,Z1109,Z1109⟩,⟨(R u71 Z2019 71),(R Z5425 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3033 57),Z6866,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z535,Z4344,Z535,Z535⟩,⟨(R u121 Z1265 121),(R Z4967 u93 93),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5529 u93 93),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3433,(R Z7217 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R u71 Z742 71),(R Z4518 u102 102),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 Z1539 126),Z5210,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u116 (R u98 Z2598 98) 116),(R Z5654 u102 102),(R u116 (R u98 Z2598 98) 116),(R u116 (R u98 Z2598 98) 116)⟩,⟨Z3649,Z7505,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3974,(R Z7793 u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z952 84),Z4784,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1815,Z5343,Z1815,Z1815⟩,⟨Z2854,Z6749,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z340 7),Z4245,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1143 7),Z4886,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2062,Z5447,Z2062,Z2062⟩,⟨(R (R Z3120 u108 108) u122 122),Z6952,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u74 Z573 74),(R Z4387 u93 93),(R u74 Z573 74),(R u74 Z573 74)⟩,⟨(R u74 Z1331 74),Z4989,(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨(R u109 Z2438 109),(R Z5568 u93 93),(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3498,(R Z7261 u108 108),Z3498,Z3498⟩⟩,⟨⟨Z782,Z4596,Z782,Z782⟩,⟨(R u63 Z1566 63),(R Z5231 u93 93),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u116 Z2647 116),Z5690,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3716,(R Z7584 u108 108),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4004,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z4804,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u98 Z1857 98),(R Z5366 u102 102),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2907,Z6788,Z2907,Z2907⟩⟩,⟨⟨Z387,(R Z4271 u102 102),Z387,Z387⟩,⟨Z1186,(R Z4926 u102 102),Z1186,Z1186⟩,⟨Z2198,Z5477,Z2198,Z2198⟩,⟨(R Z3315 u127 127),(R Z6992 u28 28),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4426 u102 102),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1384,Z5023,Z1384,Z1384⟩,⟨Z2490,Z5592,Z2490,Z2490⟩,⟨Z3545,Z7338,Z3545,Z3545⟩⟩,⟨⟨Z805,Z4662,Z805,Z805⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5255,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z5723 u102 102),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z3775,(R Z7627 u108 108),Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z270,Z4058,Z270,Z270⟩,⟨(R Z1074 u93 93),Z4826,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u7 Z1981 7),Z5401,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2946 57),Z6834,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u74 (R Z487 u66 66) 74),Z4303,(R u74 (R Z487 u66 66) 74),(R u74 (R Z487 u66 66) 74)⟩,⟨(R u84 Z1220 84),Z4947,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2247,Z5504,Z2247,Z2247⟩,⟨Z3359,(R Z7033 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R Z702 u110 110),Z4464,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u84 Z1429 84),Z5049,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u121 Z2541 121),Z5622,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3591,(R Z7446 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u65 Z853 65),Z4711,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1655,Z5298,Z1655,Z1655⟩,⟨Z2755,Z5798,Z2755,Z2755⟩,⟨Z3825,(R Z7714 u108 108),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3875,(R Z7762 u28 28),(R u65 Z27 65)⟩,⟨(R Z915 u66 66),Z4768,(R Z915 u66 66),(R Z915 u66 66)⟩,⟨Z1782,(R Z5327 u93 93),Z1782,Z1782⟩,⟨Z2828,Z5853,Z2828,Z2828⟩⟩,⟨⟨(R u71 Z328 71),Z4113,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1123,(R Z4854 u102 102),Z1123,Z1123⟩,⟨Z2030,(R Z5429 u93 93),Z2030,Z2030⟩,⟨(R u121 Z3048 121),Z6875,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z543,Z4351,Z543,Z543⟩,⟨(R u121 Z1277 121),(R Z4973 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2401,(R (R Z5536 u93 93) u102 102),Z2401,Z2401⟩,⟨Z3446,Z7226,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z749 71),(R Z4530 u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u126 Z1545 126),Z5216,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2629,(R Z5659 u102 102),Z2629,Z2629⟩,⟨Z3654,(R Z7526 u28 28),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3987,(R Z7829 u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z4788 u102 102),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1823,Z5348,Z1823,Z1823⟩,⟨(R Z2872 u127 127),Z6755,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u7 Z344 7),Z4254,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1149 7),Z4891,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2075,Z5451,Z2075,Z2075⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z6967 u108 108),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨Z578,(R Z4399 u93 93),Z578,Z578⟩,⟨Z1358,Z4996,Z1358,Z1358⟩,⟨(R u46 Z2455 46),(R Z5573 u93 93),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3505,Z7275,Z3505,Z3505⟩⟩,⟨⟨Z790,Z4604,Z790,Z790⟩,⟨(R u63 Z1572 63),Z5238,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2665,Z5695,Z2665,Z2665⟩,⟨Z3727,(R Z7592 u28 28),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4024,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,Z4810,Z1023,Z1023⟩,⟨Z1894,(R Z5370 u102 102),Z1894,Z1894⟩,⟨(R u116 Z2911 116),Z6799,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4287,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1198,Z4932,Z1198,Z1198⟩,⟨Z2210,Z5489,Z2210,Z2210⟩,⟨Z3326,Z7002,Z3326,Z3326⟩⟩,⟨⟨(R u46 Z661 46),Z4441,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1388,Z5027,Z1388,Z1388⟩,⟨(R (R Z2503 u108 108) u110 110),Z5596,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3550,(R Z7357 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z809,Z4667,Z809,Z809⟩,⟨Z1634,(R Z5262 u102 102),Z1634,Z1634⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z5735 u102 102),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,⟨Z3783,(R Z7647 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u102 102),(R Z4068 u93 93),(R (R Z296 u66 66) u102 102),(R (R Z296 u66 66) u102 102)⟩,⟨Z1079,Z4832,Z1079,Z1079⟩,⟨(R u7 Z1990 7),Z5406,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2957 121),(R Z6841 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z499,Z4308,Z499,Z499⟩,⟨(R u84 Z1225 84),(R Z4952 u93 93),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2251,(R Z5512 u93 93),Z2251,Z2251⟩,⟨Z3380,Z7179,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z713 7),Z4478,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u84 Z1434 84),Z5193,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u121 Z2548 121),Z5634,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3610,Z7456,Z3610,Z3610⟩⟩,⟨⟨Z864,Z4721,Z864,Z864⟩,⟨Z1659,Z5303,Z1659,Z1659⟩,⟨Z2764,Z5804,Z2764,Z2764⟩,⟨Z3829,(R Z7727 u108 108),Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3835,(R Z7738 u28 28),(R u1 Z6 1)⟩,⟨(R Z887 u20 20),Z4736,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1698 65),Z5310,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2771 u125 125),Z5812,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4078 u102 102),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4838 u102 102),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1997 7),Z5413,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3020 57),Z6849,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z515,Z4321,Z515,Z515⟩,⟨Z1235,Z4959,Z1235,Z1235⟩,⟨Z2262,(R Z5519 u93 93),Z2262,Z2262⟩,⟨Z3388,Z7193,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z722 7),Z4488,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u84 Z1440 84),Z5201,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),Z5640,(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58)⟩,⟨Z3617,Z7471,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3884,(R Z7778 u108 108),(R u65 Z32 65)⟩,⟨(R Z941 u20 20),Z4775,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1793,(R Z5334 u93 93),Z1793,Z1793⟩,⟨Z2837,Z5860,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z333 71),Z4195,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1128,Z4870,Z1128,Z1128⟩,⟨Z2044,Z5437,Z2044,Z2044⟩,⟨Z3071,(R Z6913 u108 108),Z3071,Z3071⟩⟩,⟨⟨Z553,(R Z4370 u93 93),Z553,Z553⟩,⟨(R (R (R Z1312 u10 10) u28 28) u58 58),(R Z4980 u102 102),(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R (R Z1312 u10 10) u28 28) u58 58)⟩,⟨(R u63 Z2420 63),(R Z5552 u93 93),(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3471,(R Z7248 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z770,(R Z4539 u102 102),Z770,Z770⟩,⟨(R u63 Z1557 63),(R Z5222 u93 93),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2637 u52 52),Z5675,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3663,(R Z7548 u108 108),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z156,(R Z3996 u93 93),Z156,Z156⟩,⟨(R u84 Z1007 84),Z4795,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1841 u34 34) u52 52),Z5356,(R (R Z1841 u34 34) u52 52),(R (R Z1841 u34 34) u52 52)⟩,⟨(R Z2877 u127 127),Z6763,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z365 71),Z4263,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1169 71),Z4898,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2080 u102 102),(R Z5459 u102 102),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6976,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z597 u108 108),(R Z4411 u93 93),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1373,(R Z5005 u102 102),Z1373,Z1373⟩,⟨Z2463,(R Z5579 u93 93),Z2463,Z2463⟩,⟨Z3522,(R Z7289 u108 108),Z3522,Z3522⟩⟩,⟨⟨Z798,Z4614,Z798,Z798⟩,⟨(R (R Z1601 u93 93) u127 127),Z5245,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z5703,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3752,(R Z7601 u108 108),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4039,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1050,(R Z4817 u93 93),Z1050,Z1050⟩,⟨(R u109 Z1914 109),Z5386,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R u116 Z2921 116),Z6811,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R u65 Z430 65),Z4293,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1209 84),(R Z4938 u93 93),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2233,Z5495,Z2233,Z2233⟩,⟨Z3339,Z7008,Z3339,Z3339⟩⟩,⟨⟨Z681,Z4451,Z681,Z681⟩,⟨Z1421,Z5040,Z1421,Z1421⟩,⟨(R u57 Z2512 57),(R Z5604 u102 102),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3569,(R Z7379 u108 108),Z3569,Z3569⟩⟩,⟨⟨(R u1 Z823 1),Z4683,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1642,Z5279,Z1642,Z1642⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5744 u102 102),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3801,(R Z7692 u28 28),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3860,(R (R Z7750 u28 28) u108 108),(R u1 Z13 1)⟩,⟨(R u84 Z894 84),Z4742,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u106 (R u98 Z1752 98) 106),(R Z5316 u102 102),(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,⟨(R u126 Z2809 126),Z5840,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4095,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1106,Z4844,Z1106,Z1106⟩,⟨(R u71 Z2013 71),(R (R Z5420 u93 93) u102 102),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6855,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z525,Z4334,Z525,Z525⟩,⟨(R u57 Z1245 57),Z4963,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R Z5526 u93 93),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125)⟩,⟨Z3425,Z7201,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z736 71),Z4502,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5206,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),Z5645,(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58)⟩,⟨Z3644,(R Z7485 u108 108),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3947,Z7788,(R u1 Z38 1)⟩,⟨(R u84 Z945 84),Z4780,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1805,(R Z5338 u93 93),Z1805,Z1805⟩,⟨(R u63 Z2843 63),Z6724,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u7 Z337 7),Z4231,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1137 7),Z4883,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2054,Z5441,Z2054,Z2054⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6940,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z570 u10 10) u28 28),(R (R Z4379 u93 93) u102 102),(R (R Z570 u10 10) u28 28),(R (R Z570 u10 10) u28 28)⟩,⟨(R u74 Z1322 74),Z4986,(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨(R u109 Z2431 109),(R Z5557 u93 93),(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3489,(R Z7254 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z777,(R Z4546 u102 102),Z777,Z777⟩,⟨(R u63 Z1562 63),(R Z5228 u93 93),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u116 Z2644 116),Z5687,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3690,(R Z7568 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4001,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z4800,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u98 Z1848 98),Z5360,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6783 u28 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z369 71),Z4267,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1175 71),Z4922,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2190,Z5474,Z2190,Z2190⟩,⟨(R u126 Z3304 126),Z6986,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u109 Z629 109),(R Z4416 u93 93),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1378,(R Z5009 u102 102),Z1378,Z1378⟩,⟨(R Z2479 u64 64),(R Z5587 u102 102),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3530,(R Z7333 u28 28),Z3530,Z3530⟩⟩,⟨⟨Z802,Z4654,Z802,Z802⟩,⟨(R (R Z1605 u93 93) u127 127),Z5252,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u116 Z2703 116),(R Z5720 u102 102),(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3757,(R Z7614 u108 108),Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z267,Z4044,Z267,Z267⟩,⟨(R Z1070 u93 93),(R Z4822 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u46 Z1939 46),Z5398,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u57 Z2939 57),Z6817,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u106 (R u74 Z479 74) 106),Z4297,(R u106 (R u74 Z479 74) 106),(R u106 (R u74 Z479 74) 106)⟩,⟨(R u84 Z1215 84),Z4943,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R Z2238 u105 105) u108 108),Z5500,(R (R Z2238 u105 105) u108 108),(R (R Z2238 u105 105) u108 108)⟩,⟨Z3353,(R Z7027 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u74 Z689 74),Z4459,(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1426,Z5045,Z1426,Z1426⟩,⟨(R u57 Z2522 57),Z5619,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3575,Z7420,Z3575,Z3575⟩⟩,⟨⟨(R u65 Z847 65),Z4694,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1652,Z5294,Z1652,Z1652⟩,⟨(R Z2745 u61 61),(R Z5750 u102 102),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3809,(R Z7701 u108 108),Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3864,(R (R Z7755 u28 28) u108 108),(R u1 Z17 1)⟩,⟨(R u84 Z903 84),Z4747,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1771,Z5323,Z1771,Z1771⟩,⟨Z2825,Z5845,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z325 71),Z4103,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1112,(R Z4850 u102 102),Z1112,Z1112⟩,⟨(R u71 Z2021 71),(R Z5426 u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3034 57),Z6868,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z538,Z4345,Z538,Z538⟩,⟨(R u121 Z1270 121),(R (R Z4968 u93 93) u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5530 u93 93),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3437,Z7222,Z3437,Z3437⟩⟩,⟨⟨(R u71 Z745 71),(R Z4525 u102 102),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 Z1541 126),(R Z5211 u102 102),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u116 Z2599 116),(R Z5656 u102 102),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3651,Z7515,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3983,(R Z7823 u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨Z969,(R Z4785 u93 93),Z969,Z969⟩,⟨Z1816,Z5345,Z1816,Z1816⟩,⟨Z2855,Z6750,Z2855,Z2855⟩⟩,⟨⟨(R u7 Z341 7),Z4246,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1145 7),Z4887,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2064,Z5448,Z2064,Z2064⟩,⟨(R u126 Z3201 126),Z6959,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u74 Z574 74),(R Z4393 u93 93),(R u74 Z574 74),(R u74 Z574 74)⟩,⟨(R Z1336 u122 122),(R Z4991 u102 102),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u109 Z2440 109),(R Z5569 u93 93),(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨Z3500,Z7262,Z3500,Z3500⟩⟩,⟨⟨Z783,Z4598,Z783,Z783⟩,⟨(R u63 Z1568 63),(R Z5233 u93 93),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u116 Z2649 116),Z5691,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3718,(R Z7588 u28 28),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4006 u102 102),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z4806,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u116 (R u98 Z1860 98) 116),(R Z5367 u102 102),(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,⟨Z2908,(R Z6789 u108 108),Z2908,Z2908⟩⟩,⟨⟨(R u1 Z398 1),(R Z4272 u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1191,Z4928,Z1191,Z1191⟩,⟨Z2200,Z5478,Z2200,Z2200⟩,⟨Z3318,(R Z6995 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z652,(R Z4427 u102 102),Z652,Z652⟩,⟨Z1385,Z5024,Z1385,Z1385⟩,⟨Z2500,Z5593,Z2500,Z2500⟩,⟨Z3546,(R Z7343 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z806,Z4663,Z806,Z806⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5256,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z5732 u102 102),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,⟨Z3776,(R Z7629 u108 108),Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z287,Z4059,Z287,Z287⟩,⟨(R Z1075 u93 93),(R Z4827 u102 102),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u7 Z1984 7),Z5403,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2947 57),(R Z6835 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z493,Z4304,Z493,Z493⟩,⟨(R u84 Z1221 84),Z4948,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2248,Z5506,Z2248,Z2248⟩,⟨Z3372,Z7035,Z3372,Z3372⟩⟩,⟨⟨Z705,(R Z4470 u102 102),Z705,Z705⟩,⟨Z1430,Z5051,Z1430,Z1430⟩,⟨(R u121 Z2542 121),Z5623,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3593,(R Z7448 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u65 Z854 65),Z4714,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1656,Z5299,Z1656,Z1656⟩,⟨Z2757,Z5799,Z2757,Z2757⟩,⟨Z3826,Z7715,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3880,(R (R Z7763 u28 28) u108 108),(R u65 Z28 65)⟩,⟨Z917,Z4769,Z917,Z917⟩,⟨Z1787,(R Z5328 u93 93),Z1787,Z1787⟩,⟨(R u63 Z2830 63),Z5854,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u71 Z329 71),Z4114,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1124,(R Z4855 u102 102),Z1124,Z1124⟩,⟨Z2033,Z5431,Z2033,Z2033⟩,⟨(R u121 Z3058 121),(R Z6878 u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z544,Z4359,Z544,Z544⟩,⟨(R Z1282 u93 93),(R Z4974 u93 93),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u63 Z2407 63),(R (R Z5537 u93 93) u102 102),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3449,(R Z7238 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u71 Z751 71),(R Z4531 u102 102),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u126 Z1546 126),Z5217,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2632,(R Z5660 u102 102),Z2632,Z2632⟩,⟨Z3656,(R (R Z7527 u28 28) u108 108),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3988,(R Z7843 u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1002 84),Z4790,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1825,Z5349,Z1825,Z1825⟩,⟨(R Z2873 u127 127),Z6757,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u71 Z361 71),Z4255,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1158 71),Z4892,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2076,Z5452,Z2076,Z2076⟩,⟨(R u63 Z3231 63),Z6968,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u74 Z583 74),(R Z4400 u93 93),(R u74 Z583 74),(R u74 Z583 74)⟩,⟨(R Z1363 u28 28),Z4997,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u46 Z2456 46),(R Z5574 u93 93),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3506,Z7277,Z3506,Z3506⟩⟩,⟨⟨Z791,Z4607,Z791,Z791⟩,⟨Z1574,Z5240,Z1574,Z1574⟩,⟨(R u116 Z2693 116),Z5696,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3729,(R (R Z7593 u28 28) u108 108),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4026,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1032,Z4811,Z1032,Z1032⟩,⟨(R Z1895 u45 45),(R Z5371 u102 102),(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨Z2912,Z6801,Z2912,Z2912⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4288,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1202,Z4933,Z1202,Z1202⟩,⟨Z2213,Z5490,Z2213,Z2213⟩,⟨Z3328,Z7003,Z3328,Z3328⟩⟩,⟨⟨(R u46 Z667 46),Z4443,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1389,Z5036,Z1389,Z1389⟩,⟨(R Z2504 u110 110),(R Z5599 u102 102),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3563,(R (R Z7358 u28 28) u108 108),Z3563,Z3563⟩⟩,⟨⟨Z810,Z4668,Z810,Z810⟩,⟨Z1635,(R Z5263 u102 102),Z1635,Z1635⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z5736 u102 102),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,⟨Z3784,(R (R Z7648 u28 28) u108 108),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u102 102),Z4070,(R (R Z298 u66 66) u102 102),(R (R Z298 u66 66) u102 102)⟩,⟨Z1082,Z4833,Z1082,Z1082⟩,⟨(R u7 Z1992 7),Z5408,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2962 121),(R Z6843 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z500,(R Z4314 u93 93),Z500,Z500⟩,⟨(R u84 Z1226 84),Z4953,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2252,(R Z5514 u93 93),Z2252,Z2252⟩,⟨Z3382,Z7188,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z714 7),Z4479,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u84 Z1435 84),(R Z5194 u93 93),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u121 Z2550 121),Z5635,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3613,(R Z7457 u108 108),Z3613,Z3613⟩⟩,⟨⟨Z881,Z4722,Z881,Z881⟩,⟨(R u1 Z1672 1),Z5304,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2766 u125 125),Z5805,(R Z2766 u125 125),(R Z2766 u125 125)⟩,⟨Z3830,(R Z7729 u108 108),Z3830,Z3830⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38208 ok38208)
