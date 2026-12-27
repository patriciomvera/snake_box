import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s36850 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408183) (lf 90117) (lf 90117)) (node (lf 10846928735012479320070) (lf 119856968712216) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5033746499) (lf 900825484228100160) (lf 5033746499) (lf 5033746499)) (node (lf 15772442819) (lf 138001863180320) (lf 15772442819) (lf 15772442819))) (node (node (lf 1155211) (lf 3309935) (lf 1155211) (lf 1155211)) (node (lf 97318390292621) (lf 117659287601196) (lf 97318390292621) (lf 97318390292621)) (node (lf 14564270217) (lf 8855446071655795523656) (lf 14564270217) (lf 14564270217)) (node (lf 9224444023324234301610) (lf 134704671424600) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10182981059645083369476) (lf 1080966174479351866) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12282405043) (lf 119858847760436) (lf 12282405043) (lf 12282405043)) (node (lf 102157552558725185994768402) (lf 8634085152666482901082) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1728691) (lf 7305577262904345001996) (lf 1728691) (lf 1728691))) (node (node (lf 6375612447) (lf 94568200896536) (lf 6375612447) (lf 6375612447)) (node (lf 103916399648939) (lf 123157516910646) (lf 103916399648939) (lf 103916399648939)) (node (lf 1008925627905540248) (lf 1130511267736879112) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3178761) (lf 855785095679164458) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335435) (lf 3547567) (lf 1335435) (lf 1335435)) (node (lf 12416589991) (lf 136349643374616) (lf 12416589991) (lf 12416589991)) (node (lf 11953868501719538221060) (lf 8265105220901695832128) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13208400238163494748198) (lf 1130525563267301412) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 385041) (lf 3506553) (lf 385041) (lf 385041)) (node (lf 3154468903) (lf 125355869110316) (lf 3154468903) (lf 3154468903)) (node (lf 129207314768067) (lf 1117010363385823316) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129856929839) (lf 1103490773510832196) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 100066162573458) (lf 125351037141003) (lf 100066162573458) (lf 100066162573458)) (node (lf 101716973740181) (lf 8412553067204515938358) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038939215151174) (lf 9150666044325327929434) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577781943) (lf 8191327223218675843084) (lf 16577781943) (lf 16577781943))) (node (node (lf 87046201075363972919787536) (lf 100065759117336) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1581245) (lf 8855301948771138011194) (lf 1581245) (lf 1581245)) (node (lf 1126021967331803290) (lf 1130494775330652172) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3326223) (lf 7969885249331675054128) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630814725) (lf 3293515) (lf 4630814725) (lf 4630814725)) (node (lf 1400875) (lf 100067101294636) (lf 1400875) (lf 1400875)) (node (lf 98531217821732469624815622) (lf 9150593972437638709312) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870067985174806694) (lf 1130534359494672422) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1695919) (lf 94563637493767) (lf 1695919) (lf 1695919)) (node (lf 8781505959783715651750) (lf 8264979113515059462196) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6375989319) (lf 1117018059967332436) (lf 6375989319) (lf 6375989319)) (node (lf 1974385) (lf 1130522267282505802) (lf 1974385) (lf 1974385))) (node (node (lf 14563877001) (lf 1080983764853276683) (lf 14563877001) (lf 14563877001)) (node (lf 16577405111) (lf 8633977046484216512566) (lf 16577405111) (lf 16577405111)) (node (lf 9076798002144061571270) (lf 9150621013826612281444) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056429) (lf 107764488110112) (lf 2056429) (lf 2056429))) (node (node (lf 15235113123) (lf 8412580072309605793816) (lf 15235113123) (lf 15235113123)) (node (lf 106115691405471) (lf 1080966172667183162) (lf 106115691405471) (lf 106115691405471)) (node (lf 123710025162959) (lf 1130494775867523092) (lf 123710025162959) (lf 123710025162959)) (node (lf 3178789) (lf 1071975470918910040) (lf 3178789) (lf 3178789)))) (node (node (node (lf 40133852274697) (lf 3375461) (lf 40133852274697) (lf 40133852274697)) (node (lf 129205167022243) (lf 109962706092076) (lf 129205167022243) (lf 129205167022243)) (node (lf 48933166948361) (lf 1026930672914825288) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925227) (lf 1103489672657010736) (lf 1925227) (lf 1925227))) (node (node (lf 5570207763) (lf 900819990360948790) (lf 5570207763) (lf 5570207763)) (node (lf 11879686289) (lf 963869282075836468) (lf 11879686289) (lf 11879686289)) (node (lf 15101190345) (lf 8855446079352376918102) (lf 15101190345) (lf 15101190345)) (node (lf 679987) (lf 7231979435594699227144) (lf 679987) (lf 679987))) (node (node (lf 14698111123) (lf 1117021359777448042) (lf 14698111123) (lf 14698111123)) (node (lf 106115288703129) (lf 8486466144289054965814) (lf 106115288703129) (lf 106115288703129)) (node (lf 48933972287513) (lf 1103466580228128776) (lf 48933972287513) (lf 48933972287513)) (node (lf 3187075) (lf 7969903257133114802212) (lf 3187075) (lf 3187075))) (node (node (lf 125905692565667) (lf 1026904284635758616) (lf 125905692565667) (lf 125905692565667)) (node (lf 175926222913568) (lf 8634085135074296856634) (lf 175926222913568) (lf 175926222913568)) (node (lf 17248821465) (lf 1130507970409906202) (lf 17248821465) (lf 17248821465)) (lf 3391789)))) (node (node (node (node (lf 155655) (lf 3391803) (lf 155655) (lf 155655)) (node (lf 88859811120685952352403462) (lf 9150593950447406153752) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15235326147) (lf 8633977051981774651456) (lf 15235326147) (lf 15235326147)) (node (lf 55531981545509) (lf 138003205521440) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1155085) (lf 3457393) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 8855419034664868462636) (lf 97318390243469) (lf 97318390243469)) (node (lf 58829979639883) (lf 125357748158536) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906726117) (lf 134706147819630) (lf 15906726117) (lf 15906726117))) (node (node (lf 10268876933) (lf 900825483422728203) (lf 10268876933) (lf 10268876933)) (node (lf 12550856883) (lf 8855446060660679245876) (lf 12550856883) (lf 12550856883)) (node (lf 14698569923) (lf 8486529214475047567450) (lf 14698569923) (lf 14698569923)) (node (lf 2007221) (lf 8781316788803793485836) (lf 2007221) (lf 2007221))) (node (node (lf 1302683) (lf 7896017195049270280216) (lf 1302683) (lf 1302683)) (node (lf 102816351084699) (lf 125356540198966) (lf 102816351084699) (lf 102816351084699)) (node (lf 1117015867454455960) (lf 1130514566271811592) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3293449) (lf 7969849217236121141290) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597603) (lf 3260741) (lf 1597603) (lf 1597603)) (node (lf 1515687) (lf 7896017206044386557996) (lf 1515687) (lf 1515687)) (node (lf 15369543875) (lf 8855401031261475225664) (lf 15369543875) (lf 15369543875)) (node (lf 16577847527) (lf 1130500274633703462) (lf 16577847527) (lf 16577847527))) (node (node (lf 647199) (lf 3416479) (lf 647199) (lf 647199)) (node (lf 7449468967) (lf 131952938975276) (lf 7449468967) (lf 7449468967)) (node (lf 1663117) (lf 1080983764853276756) (lf 1663117) (lf 1663117)) (node (lf 110620845065368920025317422) (lf 1103503967650562116) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 117659959279762) (lf 131948912214027) (lf 117659959279762) (lf 117659959279762)) (node (lf 9002857885867424759956) (lf 7379562420672666271798) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564384979) (lf 9150612004428334268512) (lf 14564384979) (lf 14564384979)) (node (lf 206716307161176) (lf 7453376399873705295892) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 2885984291) (lf 8043618169236979400728) (lf 2885984291) (lf 2885984291)) (node (lf 1564735) (lf 8043681238323460374586) (lf 1564735) (lf 1564735)) (node (lf 745557) (lf 134702523580428) (lf 745557) (lf 745557)) (node (lf 3277077) (lf 882809992917844030) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221568645) (lf 3391829) (lf 13221568645) (lf 13221568645)) (node (lf 90067113590792198824411146) (lf 7896044227642150830124) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 127007083520195) (lf 8855464081656258527296) (lf 127007083520195) (lf 127007083520195)) (node (lf 1974503) (lf 1130507971483648042) (lf 1974503) (lf 1974503))) (node (node (lf 2214731789) (lf 1053936877918584843) (lf 2214731789) (lf 2214731789)) (node (lf 62126769446957) (lf 7896071253637961613364) (lf 62126769446957) (lf 62126769446957)) (node (lf 1695943) (lf 1117019159478976596) (lf 1695943) (lf 1695943)) (node (lf 17248952559) (lf 1130525566756962392) (lf 17248952559) (lf 17248952559))) (node (node (lf 972878684850651272) (lf 1080987065200279648) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 9076653869361651925158) (lf 963870381587464246) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426882133) (lf 128658162139236) (lf 66526426882133) (lf 66526426882133)) (node (lf 2105533) (lf 972888576092618784) (lf 2105533) (lf 2105533))) (node (node (lf 55528357404707) (lf 9150449835259330035736) (lf 55528357404707) (lf 55528357404707)) (node (lf 105015911309471) (lf 8486466146488078221370) (lf 105015911309471) (lf 105015911309471)) (node (lf 1008928926708973774) (lf 134702523645972) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3162407) (lf 7969885257028256448574) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9740205143286557491204) (lf 3506533) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8633913990596238000266) (lf 1026915279752036396) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13490512069) (lf 13422461000) (lf 13490512069) (lf 13490512069)) (node (lf 1630363545429098538) (lf 1103500667773452336) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 14161191059) (lf 1008906381418037302) (lf 14161191059) (lf 14161191059)) (node (lf 12953460881) (lf 1035926877187506228) (lf 12953460881) (lf 12953460881)) (node (lf 1974497) (lf 8634103164865969160278) (lf 1974497) (lf 1974497)) (node (lf 2007267) (lf 8781532959386884407304) (lf 2007267) (lf 2007267))) (node (node (lf 10403094669) (lf 16643981323) (lf 10403094669) (lf 10403094669)) (node (lf 136901614280857) (lf 8265123229802647207990) (lf 136901614280857) (lf 136901614280857)) (node (lf 66526963769369) (lf 1103472077786349576) (lf 66526963769369) (lf 66526963769369)) (node (lf 3252619) (lf 882806693175001126) (lf 3252619) (lf 3252619))) (node (node (lf 15369347237) (lf 1116976278525345816) (lf 15369347237) (lf 15369347237)) (node (lf 106115557171377) (lf 8486529196882861523002) (lf 106115557171377) (lf 106115557171377)) (node (lf 7181475939) (lf 1130522264061280282) (lf 7181475939) (lf 7181475939)) (lf 3178801)))) (node (node (node (node (lf 548883) (lf 3244351) (lf 548883) (lf 548883)) (node (lf 15503581351) (lf 8855464059666025971736) (lf 15503581351) (lf 15503581351)) (node (lf 14161633475) (lf 981890277923520576) (lf 14161633475) (lf 14161633475)) (node (lf 195719848296484) (lf 1130500274499485732) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 11611021453) (lf 3391859) (lf 11611021453) (lf 11611021453)) (node (lf 8707709976289488486540) (lf 8486511174787770613804) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12175328519692063694858) (lf 131954818023496) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1974509) (lf 1103490773108179006) (lf 1974509) (lf 1974509))) (node (node (lf 810731505810817156) (lf 105562445086784) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12550824083) (lf 125356405981236) (lf 12550824083) (lf 12550824083)) (node (lf 5704933397) (lf 125358956118106) (lf 5704933397) (lf 5704933397)) (node (lf 8121147447) (lf 891813890684928012) (lf 8121147447) (lf 8121147447))) (node (node (lf 1826975) (lf 98966247473176) (lf 1826975) (lf 1826975)) (node (lf 9224218816401005428890) (lf 128655075131446) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6107586635) (lf 1130525561388253192) (lf 6107586635) (lf 6107586635)) (node (lf 3244301) (lf 8191327239711350259754) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409359877) (lf 3293511) (lf 1409359877) (lf 1409359877)) (node (lf 12416491657) (lf 7379517379178834346028) (lf 12416491657) (lf 12416491657)) (node (lf 1026930679425286276) (lf 8486484164185122619456) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15503777959) (lf 1103489671985922086) (lf 15503777959) (lf 15503777959))) (node (node (lf 1302673) (lf 864774695634010123) (lf 1302673) (lf 1302673)) (node (lf 12819243183) (lf 8043600170231632674868) (lf 12819243183) (lf 12819243183)) (node (lf 1613965) (lf 1035951066443415636) (lf 1613965) (lf 1613965)) (node (lf 131407411994831) (lf 1103492972668338246) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 48929945329673) (lf 1026938369496236043) (lf 48929945329673) (lf 48929945329673)) (node (lf 1499191) (lf 8412580088802280210486) (lf 1499191) (lf 1499191)) (node (lf 135804250415303) (lf 8855491120846208843872) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775325369) (lf 909828290133966874) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 6644097059) (lf 8633913979596758794264) (lf 6644097059) (lf 6644097059)) (node (lf 35738356211759) (lf 8855337977568157040698) (lf 35738356211759) (lf 35738356211759)) (node (lf 52232909938767) (lf 1130512367516958732) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244315) (lf 972885284000301124) (lf 3244315) (lf 3244315)))) (node (node (node (lf 11074183301) (lf 3408215) (lf 11074183301) (lf 11074183301)) (node (lf 102816082665643) (lf 8855274919476792344620) (lf 102816082665643) (lf 102816082665643)) (node (lf 1035941177416278210) (lf 8855491103254022799424) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 16175112393) (lf 1130514568553513002) (lf 16175112393) (lf 16175112393))) (node (node (lf 3288604689) (lf 11543085063) (lf 3288604689) (lf 3288604689)) (node (lf 11216124826914795126800) (lf 8855301945472603127860) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14966972619) (lf 15704342612) (lf 14966972619) (lf 14966972619)) (node (lf 16175194289) (lf 5460866824533992112136) (lf 16175194289) (lf 16175194289))) (node (node (lf 10404224882845061103626) (lf 15301640199) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 136901614297269) (lf 1035927976699134006) (lf 136901614297269) (lf 136901614297269)) (node (lf 53332287348761) (lf 131956831289446) (lf 53332287348761) (lf 53332287348761)) (node (lf 1153058959936815292) (lf 891813892295540772) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 55528357404677) (lf 8043681219631762702360) (lf 55528357404677) (lf 55528357404677)) (node (lf 864796144299262110) (lf 8265123232001670463546) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1008928926440472734) (lf 1130534358286712852) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3309863) (lf 7969903274725300846660) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10268844169) (lf 3359083) (lf 10268844169) (lf 10268844169)) (node (lf 26941055131661) (lf 1116987273641623596) (lf 26941055131661) (lf 26941055131661)) (node (lf 13490512009) (lf 8486466154184659615816) (lf 13490512009) (lf 13490512009)) (node (lf 131407546245323) (lf 1130534360165761072) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 12013756563) (lf 900822184887795723) (lf 12013756563) (lf 12013756563)) (node (lf 1466419) (lf 12080283700) (lf 1466419) (lf 1466419)) (node (lf 15101141137) (lf 9150621006130030886998) (lf 15101141137) (lf 15101141137)) (node (lf 2023651) (lf 666609712812425228) (lf 2023651) (lf 2023651))) (node (node (lf 10335977612) (lf 7379472332187444281368) (lf 10335977612) (lf 10335977612)) (node (lf 16711622809) (lf 8855419040162426601526) (lf 16711622809) (lf 16711622809)) (node (lf 123709622509721) (lf 1130496974085505032) (lf 123709622509721) (lf 123709622509721)) (node (lf 3318163) (lf 999900283486847014) (lf 3318163) (lf 3318163))) (node (node (lf 99517413499013) (lf 8412679151501408124952) (lf 99517413499013) (lf 99517413499013)) (node (lf 1153027620231151800) (lf 125356808634426) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7181459491) (lf 137999715434528) (lf 7181459491) (lf 7181459491)) (lf 3309873)))) (node (node (node (node (lf 1204357) (lf 3408193) (lf 1204357) (lf 1204357)) (node (lf 11879637157) (lf 126454038577176) (lf 11879637157) (lf 11879637157)) (node (lf 55530236715075) (lf 1053947873035190336) (lf 55530236715075) (lf 55530236715075)) (node (lf 1892455) (lf 1103490771363348516) (lf 1892455) (lf 1892455))) (node (node (lf 1155205) (lf 3408249) (lf 1155205) (lf 1155205)) (node (lf 3288719403) (lf 123156845821996) (lf 3288719403) (lf 3288719403)) (node (lf 14698504387) (lf 1026938369496236116) (lf 14698504387) (lf 14698504387)) (node (lf 1941677) (lf 1130522266477199422) (lf 1941677) (lf 1941677))) (node (node (lf 14429708441) (lf 1116998270033264704) (lf 14429708441) (lf 14429708441)) (node (lf 169328347856932) (lf 136351522422836) (lf 169328347856932) (lf 169328347856932)) (node (lf 5704818709) (lf 126458467762266) (lf 5704818709) (lf 5704818709)) (node (lf 16712130791) (lf 7969849200743446724620) (lf 16712130791) (lf 16712130791))) (node (node (lf 53330676293657) (lf 8264961083723387158552) (lf 53330676293657) (lf 53330676293657)) (node (lf 12685107373) (lf 864793388674187322) (lf 12685107373) (lf 12685107373)) (node (lf 122610245066907) (lf 1130484879725854732) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211535) (lf 1071957878195994672) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2483134469) (lf 3162443) (lf 2483134469) (lf 2483134469)) (node (lf 1515697) (lf 8264961094718503436332) (lf 1515697) (lf 1515697)) (node (lf 56630687899719) (lf 119859653066816) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805726941383) (lf 1130514568285077542) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1433739) (lf 10200743947) (lf 1433739) (lf 1433739)) (node (lf 16040452267) (lf 100067638165556) (lf 16040452267) (lf 16040452267)) (node (lf 1695823) (lf 15033172052) (lf 1695823) (lf 1695823)) (node (lf 8855513644349823500462) (lf 1103503967784779846) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10268876937) (lf 1035947770391609434) (lf 10268876937) (lf 10268876937)) (node (lf 12416639155) (lf 900819986669961270) (lf 12416639155) (lf 12416639155)) (node (lf 14430134471) (lf 131956428636256) (lf 14430134471) (lf 14430134471)) (node (lf 2056427) (lf 7969885237237047148570) (lf 2056427) (lf 2056427))) (node (node (lf 11476983971) (lf 864774696976515096) (lf 11476983971) (lf 11476983971)) (node (lf 11732417495893935505438) (lf 1008908577555513402) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 12913148743045081579550) (lf 1130534357749841932) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3178785) (lf 1071965575314260038) (lf 3178785) (lf 3178785)))) (node (node (node (lf 73735) (lf 3211615) (lf 73735) (lf 73735)) (node (lf 129205167038635) (lf 105564659515436) (lf 129205167038635) (lf 129205167038635)) (node (lf 1646665) (lf 136352327729216) (lf 1646665) (lf 1646665)) (node (lf 2040049) (lf 1130534359763107882) (lf 2040049) (lf 2040049))) (node (node (lf 1187977) (lf 1026919677798285323) (lf 1187977) (lf 1187977)) (node (lf 132503030849709) (lf 8043681235024925491252) (lf 132503030849709) (lf 132503030849709)) (node (lf 16040845519) (lf 9150566962934502342742) (lf 16040845519) (lf 16040845519)) (node (lf 974947) (lf 8781397851398063046664) (lf 974947) (lf 974947))) (node (node (lf 10671579283) (lf 15435874315) (lf 10671579283) (lf 10671579283)) (node (lf 12416639129) (lf 12214501430) (lf 12416639129) (lf 12416639129)) (node (lf 53332287332425) (lf 136355146301546) (lf 53332287332425) (lf 53332287332425)) (node (lf 17248952545) (lf 8781505953182282924068) (lf 17248952545) (lf 17248952545))) (node (node (lf 11611185315) (lf 9150485864056349065240) (lf 11611185315) (lf 11611185315)) (node (lf 35738356162593) (lf 9150566947541339553850) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690018337) (lf 1130496975293464602) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244331) (lf 8191327257303536304202) (lf 3244331) (lf 3244331)))) (node (node (node (lf 106507) (lf 3539307) (lf 106507) (lf 106507)) (node (lf 1351106279510458380) (lf 8412679162496524402732) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1646789) (lf 8412697192288196706376) (lf 1646789) (lf 1646789)) (node (lf 131407411765419) (lf 134703463465030) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 46732801122323) (lf 981886982677020730) (lf 46732801122323) (lf 46732801122323)) (node (lf 3959873587) (lf 117659824472116) (lf 3959873587) (lf 3959873587)) (node (lf 6107603027) (lf 9150666042126304673878) (lf 6107603027) (lf 6107603027)) (node (lf 2056403) (lf 6493920523659648335884) (lf 2056403) (lf 2056403))) (node (node (lf 12617678988) (lf 8412490000317058220056) (lf 12617678988) (lf 12617678988)) (node (lf 1414164371814629418) (lf 8486511180285328752694) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 136904298930377) (lf 138001058430984) (lf 136904298930377) (lf 136904298930377)) (node (lf 3482023) (lf 8781532975879558823974) (lf 3482023) (lf 3482023))) (node (node (lf 8412526040113556504708) (lf 9150548914451132366872) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1597507) (lf 8855491099955487916090) (lf 1597507) (lf 1597507)) (node (lf 15369789603) (lf 16443179040) (lf 15369789603) (lf 15369789603)) (lf 3473717))))) (node (node (node (node (node (lf 155653) (lf 3424567) (lf 155653) (lf 155653)) (node (lf 10847144907794593103878) (lf 8412724187497681911832) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13356277955) (lf 7896107289032050409536) (lf 13356277955) (lf 13356277955)) (node (lf 15772442787) (lf 134703462531104) (lf 15772442787) (lf 15772442787))) (node (node (lf 1269899) (lf 3375473) (lf 1269899) (lf 1269899)) (node (lf 103915460059301) (lf 8265123224305089069100) (lf 103915460059301) (lf 103915460059301)) (node (lf 1646729) (lf 9150593976835685220424) (lf 1646729) (lf 1646729)) (node (lf 9224435015574619766954) (lf 138003206307928) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 10268876947) (lf 1116994971498381370) (lf 10268876947) (lf 10268876947)) (node (lf 12550840499) (lf 8412724202890844700724) (lf 12550840499) (lf 12550840499)) (node (lf 14698602707) (lf 8855446081551400173658) (lf 14698602707) (lf 14698602707)) (node (lf 9224480056518695862450) (lf 7453151215494289850380) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 4228112411) (lf 6715425574329711493144) (lf 4228112411) (lf 4228112411)) (node (lf 105015911276715) (lf 8486529194683838267446) (lf 105015911276715) (lf 105015911276715)) (node (lf 1117015867454570648) (lf 1103490769484300296) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3211529) (lf 891813892698193962) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597579) (lf 3178821) (lf 1597579) (lf 1597579)) (node (lf 11879637129) (lf 6715425585324827770924) (lf 11879637129) (lf 11879637129)) (node (lf 11953940559313576148996) (lf 8412679173491640680512) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040911075) (lf 1130534359360454692) (lf 16040911075) (lf 16040911075))) (node (node (lf 647185) (lf 3539321) (lf 647185) (lf 647185)) (node (lf 4228243499) (lf 126455380754476) (lf 4228243499) (lf 4228243499)) (node (lf 8634058124478159274122) (lf 14362001492) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856897071) (lf 1103492972534120516) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 117658348617874) (lf 128649974677515) (lf 117658348617874) (lf 117658348617874)) (node (lf 99517816152213) (lf 8633913996089433210934) (lf 99517816152213) (lf 99517816152213)) (node (lf 12618104422856315822162) (lf 131956025983066) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 16577650871) (lf 828753600833699860) (lf 16577650871) (lf 16577650871))) (node (node (lf 10625756967207516176400) (lf 7379535382582227583000) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 12685058221) (lf 105565599039546) (lf 12685058221) (lf 12685058221)) (node (lf 1126020317460381850) (lf 1130496974353940492) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3178773) (lf 7969903263730184568880) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9463472261) (lf 3342667) (lf 9463472261) (lf 9463472261)) (node (lf 58827831877675) (lf 7084387488397454164012) (lf 58827831877675) (lf 58827831877675)) (node (lf 98531217821735768226848774) (lf 123158187999296) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16711999717) (lf 1130500274902138922) (lf 16711999717) (lf 16711999717))) (node (node (lf 927837191354318986) (lf 94563637493771) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 1450033) (lf 102266661453876) (lf 1450033) (lf 1450033)) (node (lf 7449731143) (lf 15301640276) (lf 7449731143) (lf 7449731143)) (node (lf 24696987758) (lf 1130525565817438282) (lf 24696987758) (lf 24696987758))) (node (node (lf 14564139161) (lf 1117012563684425818) (lf 14564139161) (lf 14564139161)) (node (lf 12819292339) (lf 8855337975369133785142) (lf 12819292339) (lf 12819292339)) (node (lf 1777753) (lf 126459138850916) (lf 1777753) (lf 1777753)) (node (lf 2056381) (lf 108863999754272) (lf 2056381) (lf 2056381))) (node (node (lf 8338730055520019054755) (lf 8486367048604578218008) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115691372719) (lf 1116994970223018042) (lf 106115691372719) (lf 106115691372719)) (node (lf 123710025162911) (lf 1130496974890811412) (lf 123710025162911) (lf 123710025162911)) (node (lf 3195173) (lf 7305793463174249873470) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9739988966106397196292) (lf 3391845) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 6862972516324592599178) (lf 963864884029325356) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12101460469257547055112) (lf 1053952271081701448) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 61030076801067) (lf 1103490772168654896) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1220755) (lf 100061195714567) (lf 1220755) (lf 1220755)) (node (lf 16174686381) (lf 981883680853753908) (lf 16174686381) (lf 16174686381)) (node (lf 1843401) (lf 9150593984532266614870) (lf 1843401) (lf 1843401)) (node (lf 1666396739890462770) (lf 7305766411889671651336) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14698373275) (lf 15704342539) (lf 14698373275) (lf 14698373275)) (node (lf 136902151184565) (lf 8634040096878999814198) (lf 136902151184565) (lf 136902151184565)) (node (lf 66526426865689) (lf 1130488177992351752) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195139) (lf 828755801064947750) (lf 3195139) (lf 3195139))) (node (node (lf 125906229436579) (lf 1035911484024717336) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115691421873) (lf 8855446063959214129210) (lf 106115691421873) (lf 106115691421873)) (node (lf 140752589668568) (lf 1130511268944838682) (lf 140752589668568) (lf 140752589668568)) (lf 3440941)))) (node (node (node (node (lf 286731) (lf 3440955) (lf 286731) (lf 286731)) (node (lf 11745419427) (lf 123155503644696) (lf 11745419427) (lf 11745419427)) (node (lf 13624729795) (lf 9150485886046581620800) (lf 13624729795) (lf 13624729795)) (node (lf 195719848542276) (lf 138003608223776) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 9887652990688889487364) (lf 3482023) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 6936768500368374268044) (lf 9150566939844758159404) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 58829979607107) (lf 8634112164368642523208) (lf 58829979607107) (lf 58829979607107)) (node (lf 1941739) (lf 138004682702958) (lf 1941739) (lf 1941739))) (node (node (lf 12147957909) (lf 900825487919087680) (lf 12147957909) (lf 12147957909)) (node (lf 12282388643) (lf 9150593965840568942644) (lf 12282388643) (lf 12282388643)) (node (lf 14698569875) (lf 8634103167064992415834) (lf 14698569875) (lf 14698569875)) (node (lf 2023543) (lf 828753600296828940) (lf 2023543) (lf 2023543))) (node (node (lf 12819095707) (lf 8264952076524132401176) (lf 12819095707) (lf 12819095707)) (node (lf 9224227824150620029098) (lf 8855473083357955145782) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1794139) (lf 1103500665089097736) (lf 1794139) (lf 1794139)) (node (lf 3326217) (lf 7453376411968333201450) (lf 3326217) (lf 3326217)))) (node (node (node (lf 873787397950750852) (lf 3162439) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 1368201) (lf 8264952087519248678956) (lf 1368201) (lf 1368201)) (node (lf 15369576645) (lf 9150548936441364922432) (lf 15369576645) (lf 15369576645)) (node (lf 16040911047) (lf 134702523793446) (lf 16040911047) (lf 16040911047))) (node (node (lf 647215) (lf 3383707) (lf 647215) (lf 647215)) (node (lf 7449600047) (lf 136350985551916) (lf 7449600047) (lf 7449600047)) (node (lf 13624713357) (lf 1117012562409111636) (lf 13624713357) (lf 13624713357)) (node (lf 13503521126143398363182) (lf 1130525565414785092) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1253401) (lf 131950724382804) (lf 1253401) (lf 1253401)) (node (lf 9002839869819446395028) (lf 864791189650931766) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610110881991) (lf 125359358771296) (lf 122610110881991) (lf 122610110881991)) (node (lf 25233924214) (lf 7969903248337021779988) (lf 25233924214) (lf 25233924214))) (node (node (lf 3422855203) (lf 8264979098121896673304) (lf 3422855203) (lf 3422855203)) (node (lf 35738356244535) (lf 8265042167208377647162) (lf 35738356244535) (lf 35738356244535)) (node (lf 794709) (lf 1130507969470382092) (lf 794709) (lf 794709)) (node (lf 3490073) (lf 891817192172601406) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10000375941) (lf 3490133) (lf 10000375941) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 8043618180232095678508) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 127008023044291) (lf 125357211287616) (lf 127008023044291) (lf 127008023044291)) (node (lf 16711999689) (lf 1130511270018580522) (lf 16711999689) (lf 16711999689))) (node (node (lf 3288473613) (lf 1053936880133685292) (lf 3288473613) (lf 3288473613)) (node (lf 62125695672337) (lf 8043645206227906461748) (lf 62125695672337) (lf 62125695672337)) (node (lf 1827023) (lf 15435874388) (lf 1827023) (lf 1827023)) (node (lf 1974511) (lf 1103512765085892696) (lf 1974511) (lf 1974511))) (node (node (lf 1269787) (lf 15033524320) (lf 1269787) (lf 1269787)) (node (lf 106115288719541) (lf 981884780365381686) (lf 106115288719541) (lf 106115288719541)) (node (lf 48934106603545) (lf 131956697071716) (lf 48934106603545) (lf 48934106603545)) (node (lf 2007277) (lf 828753601907441700) (lf 2007277) (lf 2007277))) (node (node (lf 55528894275619) (lf 105563317338136) (lf 55528894275619) (lf 55528894275619)) (node (lf 7084410014100092207262) (lf 8634040099078023069754) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 8265145767599913156766) (lf 138001058529300) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3211559) (lf 7969903271426765963326) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9740205143287027277830) (lf 3539301) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 8633913991695749628042) (lf 1035922479140995116) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 110514274869385) (lf 8043744296414825070664) (lf 110514274869385) (lf 110514274869385)) (node (lf 1630363545428901930) (lf 1130522265537675312) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1269907) (lf 1080963973643681799) (lf 1269907) (lf 1269907)) (node (lf 16174817457) (lf 1053941275965423668) (lf 16174817457) (lf 16174817457)) (node (lf 1843345) (lf 8855464093750886432854) (lf 1843345) (lf 1843345)) (node (lf 2007251) (lf 8781541966586139164680) (lf 2007251) (lf 2007251))) (node (node (lf 12684845205) (lf 16644137080) (lf 12684845205) (lf 12684845205)) (node (lf 12953526425) (lf 8412697182392592056374) (lf 12953526425) (lf 12953526425)) (node (lf 66526426767385) (lf 1103473177297993736) (lf 66526426767385) (lf 66526426767385)) (node (lf 3260675) (lf 891813892429758502) (lf 3260675) (lf 3260675))) (node (node (lf 12148056197) (lf 10201235480) (lf 12148056197) (lf 12148056197)) (node (lf 141300197695665) (lf 8634103149472806371386) (lf 141300197695665) (lf 141300197695665)) (node (lf 6778806339) (lf 1130525562596212762) (lf 6778806339) (lf 6778806339)) (lf 3211569)))) (node (node (node (node (lf 548899) (lf 3277119) (lf 548899) (lf 548899)) (node (lf 15503646887) (lf 125354526933016) (lf 15503646887) (lf 15503646887)) (node (lf 15235375299) (lf 1008911876090396736) (lf 15235375299) (lf 15235375299)) (node (lf 15369789605) (lf 134702523777060) (lf 15369789605) (lf 15369789605))) (node (node (lf 1187981) (lf 3424627) (lf 1187981) (lf 1187981)) (node (lf 8707709974640019669132) (lf 8634085127377715462188) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 99740291233317385788735498) (lf 136352864600136) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177901) (lf 1130512370872401982) (lf 16175177901) (lf 16175177901))) (node (node (lf 12282175635) (lf 963875879145439243) (lf 12282175635) (lf 12282175635)) (node (lf 6863008549520194945170) (lf 126455917625396) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 5973385285) (lf 8634112174264247173210) (lf 5973385285) (lf 5973385285)) (node (lf 7986798679) (lf 909828289194442764) (lf 7986798679) (lf 7986798679))) (node (node (lf 14966841503) (lf 7379517368183718068248) (lf 14966841503) (lf 14966841503)) (node (lf 9224227823600260169882) (lf 131953610063926) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6107586587) (lf 1103512759717183496) (lf 6107586587) (lf 6107586587)) (node (lf 3260685) (lf 882806693846089776) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2483101701) (lf 3342663) (lf 2483101701) (lf 2483101701)) (node (lf 1515685) (lf 819749695819005996) (lf 1515685) (lf 1515685)) (node (lf 1630279) (lf 8634058116775067467840) (lf 1630279) (lf 1630279)) (node (lf 131407143526599) (lf 1130511269750145062) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1433745) (lf 1026904284635267083) (lf 1433745) (lf 1433745)) (node (lf 16040468655) (lf 8264961099116549947444) (lf 16040468655) (lf 16040468655)) (node (lf 1941645) (lf 1053965465221333076) (lf 1941645) (lf 1941645)) (node (lf 131407411994799) (lf 1130514570432561222) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 48930482233353) (lf 1080981565829988363) (lf 48930482233353) (lf 48930482233353)) (node (lf 11437512784544503578662) (lf 8486367065097252634678) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14564384967) (lf 9150639026026098540640) (lf 14564384967) (lf 14564384967)) (node (lf 141303956054201) (lf 972878684917268506) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 11476967587) (lf 8855274908481676066840) (lf 11476967587) (lf 11476967587)) (node (lf 35738356211743) (lf 109963645616186) (lf 35738356211743) (lf 35738356211743)) (node (lf 105784551419033653416149022) (lf 1130514566540247052) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277083) (lf 1071964475802632260) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13221666949) (lf 3424599) (lf 13221666949) (lf 13221666949)) (node (lf 129204361732267) (lf 102266124582956) (lf 129204361732267) (lf 129204361732267)) (node (lf 1035945575462789314) (lf 9150639008433912496192) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1974501) (lf 1103500667370799146) (lf 1974501) (lf 1974501))) (node (node (lf 9731940489) (lf 11543085067) (lf 9731940489) (lf 9731940489)) (node (lf 11216124835161333678096) (lf 105565196386356) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16040714443) (lf 1117024657037197396) (lf 16040714443) (lf 16040714443)) (node (lf 1974509) (lf 891787497707929608) (lf 1974509) (lf 1974509))) (node (node (lf 10404368998033136959498) (lf 15301640203) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12953526455) (lf 1053942375477051446) (lf 12953526455) (lf 12953526455)) (node (lf 66526426882121) (lf 136354877866086) (lf 66526426882121) (lf 66526426882121)) (node (lf 17249018097) (lf 972878685588357156) (lf 17249018097) (lf 17249018097))) (node (node (lf 55528894275589) (lf 8265042148516679974936) (lf 55528894275589) (lf 55528894275589)) (node (lf 864796144030826654) (lf 8412697184591615311930) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1004422578034032798) (lf 137999044313114) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3326247) (lf 8191327254005001420868) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13490135177) (lf 3391851) (lf 13490135177) (lf 13490135177)) (node (lf 24741897609229) (lf 11543412780) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564270279) (lf 8634040106774604464200) (lf 14564270279) (lf 14564270279)) (node (lf 131407546245291) (lf 134702926594110) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 14161240211) (lf 102260219002891) (lf 14161240211) (lf 14161240211)) (node (lf 3691421747) (lf 8043744285419708792884) (lf 3691421747) (lf 3691421747)) (node (lf 1080987069697294480) (lf 126458199326806) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 2023635) (lf 6051198665889813790732) (lf 2023635) (lf 2023635))) (node (node (lf 12617728148) (lf 774702704428941336) (lf 12617728148) (lf 12617728148)) (node (lf 9150449853405433594008) (lf 9150566945342316298294) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 136903762043081) (lf 1103478674856214536) (lf 136903762043081) (lf 136903762043081)) (node (lf 3326211) (lf 1071957877524906022) (lf 3326211) (lf 3326211))) (node (node (lf 125906229502117) (lf 8486466127796380549144) (lf 125906229502117) (lf 125906229502117)) (node (lf 1153027620231151792) (lf 8634112156672061128762) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15504023779) (lf 137999849668640) (lf 15504023779) (lf 15504023779)) (lf 3375413)))) (node (node (node (node (lf 1335429) (lf 3440961) (lf 1335429) (lf 1335429)) (node (lf 12416508069) (lf 8855491081263790243864) (lf 12416508069) (lf 12416508069)) (node (lf 55531042021443) (lf 1080969471202066496) (lf 55531042021443) (lf 55531042021443)) (node (lf 61029808136231) (lf 1130512369127571492) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 11610988677) (lf 3424633) (lf 11610988677) (lf 11610988677)) (node (lf 3288719399) (lf 8634103141776224976940) (lf 3288719399) (lf 3288719399)) (node (lf 15772246211) (lf 1035945568885194836) (lf 15772246211) (lf 15772246211)) (node (lf 1957999) (lf 1130525565012131902) (lf 1957999) (lf 1957999))) (node (node (lf 14429905049) (lf 12885426187) (lf 14429905049) (lf 14429905049)) (node (lf 169328347856916) (lf 837769591886659638) (lf 169328347856916) (lf 169328347856916)) (node (lf 12544182333624451366932) (lf 8855491117547673960538) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16712130775) (lf 7453376395475658784780) (lf 16712130775) (lf 16712130775))) (node (node (lf 10625612834976808763408) (lf 8412535036313332006936) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 1548475) (lf 8043645209526441345082) (lf 1548475) (lf 1548475)) (node (lf 122610245001371) (lf 1130488178260787212) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244303) (lf 7969849220534656024624) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630618117) (lf 3195211) (lf 4630618117) (lf 4630618117)) (node (lf 1450121) (lf 8412535047308448284716) (lf 1450121) (lf 1450121)) (node (lf 56630687948871) (lf 8412724209487914467392) (lf 56630687948871) (lf 56630687948871)) (node (lf 135805726941351) (lf 1103500667102363686) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1695883) (lf 810742494416699403) (lf 1695883) (lf 1695883)) (node (lf 12819226791) (lf 7084387492795500675124) (lf 12819226791) (lf 12819226791)) (node (lf 5302214727) (lf 1035953265466703956) (lf 5302214727) (lf 5302214727)) (node (lf 1080995317913600174) (lf 1130525565549002822) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 12416393365) (lf 1053962166686400519) (lf 12416393365) (lf 12416393365)) (node (lf 105015777091751) (lf 8265042165009354391606) (lf 105015777091751) (lf 105015777091751)) (node (lf 14967038151) (lf 136354475212896) (lf 14967038151) (lf 14967038151)) (node (lf 2056411) (lf 7969903251635556663322) (lf 2056411) (lf 2056411))) (node (node (lf 12013854883) (lf 7896071238244798824472) (lf 12013854883) (lf 12013854883)) (node (lf 11732412989545260630046) (lf 1026922976333430842) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123710025195735) (lf 1130488178797658132) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211553) (lf 972888582535184458) (lf 3211553) (lf 3211553)))) (node (node (node (lf 319495) (lf 3277151) (lf 319495) (lf 319495)) (node (lf 102816082649251) (lf 900814489111822380) (lf 102816082649251) (lf 102816082649251)) (node (lf 48933166964805) (lf 963880277192114248) (lf 48933166964805) (lf 48933166964805)) (node (lf 1974473) (lf 134702523875376) (lf 1974473) (lf 1974473))) (node (node (lf 1450129) (lf 12080021511) (lf 1450129) (lf 1450129)) (node (lf 12953460911) (lf 8486403092794760036404) (lf 12953460911) (lf 12953460911)) (node (lf 1695945) (lf 119861129461846) (lf 1695945) (lf 1695945)) (node (lf 974899) (lf 7305703361494888349704) (lf 974899) (lf 974899))) (node (node (lf 12550660251) (lf 1080992560946429959) (lf 12550660251) (lf 12550660251)) (node (lf 16711622839) (lf 8043744286519220420662) (lf 16711622839) (lf 16711622839)) (node (lf 66526963769429) (lf 136355548954736) (lf 66526963769429) (lf 66526963769429)) (node (lf 17248952513) (lf 8781532974780047196196) (lf 17248952513) (lf 17248952513))) (node (node (lf 12148056227) (lf 109961363914776) (lf 12148056227) (lf 12148056227)) (node (lf 175926223028272) (lf 119859250413626) (lf 175926223028272) (lf 175926223028272)) (node (lf 6510288929) (lf 1130500273828397082) (lf 6510288929) (lf 6510288929)) (node (lf 3309867) (lf 8781650096957661364312) (lf 3309867) (lf 3309867)))) (node (node (node (lf 221195) (lf 3244399) (lf 221195) (lf 221195)) (node (lf 1351104630041640972) (lf 8634040091381441675308) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 13490495625) (lf 9150566955237920948296) (lf 13490495625) (lf 13490495625)) (node (lf 129207851638955) (lf 138001998348358) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 46732801155093) (lf 1026922976333217803) (lf 46732801155093) (lf 46732801155093)) (node (lf 3691405347) (lf 8634058110177997701172) (lf 3691405347) (lf 3691405347)) (node (lf 6107619411) (lf 131955757547606) (lf 6107619411) (lf 6107619411)) (node (lf 2056371) (lf 828743704692031500) (lf 2056371) (lf 2056371))) (node (node (lf 1302559) (lf 8633850929201975492632) (lf 1302559) (lf 1302559)) (node (lf 1414164371814629402) (lf 8634085132875273601078) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123709622395033) (lf 1103486371437723656) (lf 123709622395033) (lf 123709622395033)) (node (lf 3514795) (lf 7453376409769309945894) (lf 3514795) (lf 3514795))) (node (node (lf 1368103) (lf 117657945423896) (lf 1368103) (lf 1368103)) (node (lf 4765294659) (lf 128655343566906) (lf 4765294659) (lf 4765294659)) (node (lf 15772475619) (lf 16845832224) (lf 15772475619) (lf 15772475619)) (lf 3506485))))) (node (node (node (node (node (lf 286725) (lf 3522871) (lf 286725) (lf 286725)) (node (lf 10847144912192639614982) (lf 8486511163792654336024) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13624713411) (lf 8265042170506912530496) (lf 13624713411) (lf 13624713411)) (node (lf 8634112179769926238370) (lf 138001997414432) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1400971) (lf 3408241) (lf 1400971) (lf 1400971)) (node (lf 95119232770189) (lf 8412697176895033917484) (lf 95119232770189) (lf 95119232770189)) (node (lf 14564270217) (lf 123158724870216) (lf 14564270217) (lf 14564270217)) (node (lf 9224444022773874507946) (lf 134705074077790) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 99516071190675) (lf 12482723851) (lf 99516071190675) (lf 99516071190675)) (node (lf 12148170915) (lf 8486511179185817124916) (lf 12148170915) (lf 12148170915)) (node (lf 14430134467) (lf 9150593986731289870426) (lf 14430134467) (lf 14430134467)) (node (lf 2040053) (lf 7969660049559096819724) (lf 2040053) (lf 2040053))) (node (node (lf 6375596059) (lf 7084360455804573614104) (lf 6375596059) (lf 6375596059)) (node (lf 105015911276699) (lf 8634103147273783115830) (lf 105015911276699) (lf 105015911276699)) (node (lf 1117012018962432152) (lf 1130512367248523272) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3227913) (lf 972878685991010346) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335443) (lf 3195205) (lf 1335443) (lf 1335443)) (node (lf 1450151) (lf 7379508371979579588652) (lf 1450151) (lf 1450151)) (node (lf 11953940565910645915652) (lf 8486466149786613104704) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15504007367) (lf 1130496976098770982) (lf 15504007367) (lf 15504007367))) (node (node (lf 385035) (lf 3187075) (lf 385035) (lf 385035)) (node (lf 7449468971) (lf 9150638997438796218412) (lf 7449468971) (lf 7449468971)) (node (lf 1663173) (lf 1026940568519524436) (lf 1663173) (lf 1663173)) (node (lf 61030076833871) (lf 1103500669115629636) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 117659959230610) (lf 128652189450324) (lf 117659959230610) (lf 117659959230610)) (node (lf 101716973625493) (lf 8855274924974350483510) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104419557713788998) (lf 136354072559706) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1117028512710705334) (lf 972878684514615316) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1335331) (lf 837753099212242968) (lf 1335331) (lf 1335331)) (node (lf 1548469) (lf 900822185693216826) (lf 1548469) (lf 1548469)) (node (lf 9224371956382669815962) (lf 1103478675124649996) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195157) (lf 8191327243009885143088) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10000343173) (lf 3195219) (lf 10000343173) (lf 10000343173)) (node (lf 32438747488291) (lf 7379535393577343860780) (lf 32438747488291) (lf 32438747488291)) (node (lf 98531217821735768159698950) (lf 8486529200181396406336) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15504023753) (lf 134702523826218) (lf 15504023753) (lf 15504023753))) (node (node (lf 1187857) (lf 981879282806915083) (lf 1187857) (lf 1187857)) (node (lf 62126769446959) (lf 7379562419573154644020) (lf 62126769446959) (lf 62126769446959)) (node (lf 7449862223) (lf 1053968763756265556) (lf 7449862223) (lf 7449862223)) (node (lf 202317723713584) (lf 1130534361910591562) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 119307280490633) (lf 14630469643) (lf 119307280490633) (lf 119307280490633)) (node (lf 12819292327) (lf 9150485880549023481910) (lf 12819292327) (lf 12819292327)) (node (lf 53332287348821) (lf 8855491123045232099428) (lf 53332287348821) (lf 53332287348821)) (node (lf 2105589) (lf 118759604551712) (lf 2105589) (lf 2105589))) (node (node (lf 1351717) (lf 8633941001194523066392) (lf 1351717) (lf 1351717)) (node (lf 106115691372703) (lf 12482936890) (lf 106115691372703) (lf 106115691372703)) (node (lf 122610245099727) (lf 1103478675661520916) (lf 122610245099727) (lf 122610245099727)) (node (lf 3227941) (lf 7969876249829001691198) (lf 3227941) (lf 3227941)))) (node (node (node (lf 79791760533807327459983364) (lf 3424613) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8633859947400709554314) (lf 981879282807242796) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1477229061188648968) (lf 1080973869248577608) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 61030076604459) (lf 1130512369932877872) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10403094675) (lf 100061195714571) (lf 10403094675) (lf 10403094675)) (node (lf 106114751766673) (lf 1008905279020630068) (lf 106114751766673) (lf 106114751766673)) (node (lf 1974473) (lf 123159664394326) (lf 1974473) (lf 1974473)) (node (lf 2023669) (lf 7969849198544423469064) (lf 2023669) (lf 2023669))) (node (node (lf 120409073901723) (lf 15704612970) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416622745) (lf 8855401025763917086774) (lf 12416622745) (lf 12416622745)) (node (lf 66526963769417) (lf 134699301470216) (lf 66526963769417) (lf 66526963769417)) (node (lf 3219847) (lf 828759099599880230) (lf 3219847) (lf 3219847))) (node (node (lf 12148121765) (lf 1053925882802634776) (lf 12148121765) (lf 12148121765)) (node (lf 106115691389105) (lf 9150593969139103825978) (lf 106115691389105) (lf 106115691389105)) (node (lf 1859683) (lf 1130512368456482842) (lf 1859683) (lf 1859683)) (lf 3457325)))) (node (node (node (node (lf 548875) (lf 3473723) (lf 548875) (lf 548875)) (node (lf 12282290339) (lf 8486529178191163850776) (lf 12282290339) (lf 12282290339)) (node (lf 14161600707) (lf 109964048269376) (lf 14161600707) (lf 14161600707)) (node (lf 195719848542244) (lf 138004682096672) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 1206973497100812292) (lf 3539313) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 8707709976289488486564) (lf 119858310889516) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12175256455500754599946) (lf 126457259802696) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15906726061) (lf 1103489673596534846) (lf 15906726061) (lf 15906726061))) (node (node (lf 99516071190661) (lf 105558753935367) (lf 99516071190661) (lf 99516071190661)) (node (lf 12282388627) (lf 123157382692916) (lf 12282388627) (lf 12282388627)) (node (lf 981902380672499858) (lf 8855464095949909688410) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121147495) (lf 828755799320117260) (lf 8121147495) (lf 8121147495))) (node (node (lf 14966579355) (lf 8486313005409049673752) (lf 14966579355) (lf 14966579355)) (node (lf 9224227824150620029082) (lf 126456051843126) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6376087627) (lf 1130522262853320712) (lf 6376087627) (lf 6376087627)) (node (lf 3178765) (lf 7969885246033140170794) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1089541) (lf 3211591) (lf 1089541) (lf 1089541)) (node (lf 11879620745) (lf 98967589650476) (lf 11879620745) (lf 11879620745)) (node (lf 13490495621) (lf 117660629778496) (lf 13490495621) (lf 13490495621)) (node (lf 16040911015) (lf 138001058676774) (lf 16040911015) (lf 16040911015))) (node (node (lf 81605370723245044590002182) (lf 774702701744422923) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702699) (lf 819754093865517108) (lf 11879702699) (lf 11879702699)) (node (lf 15906463885) (lf 14630469716) (lf 15906463885) (lf 15906463885)) (node (lf 13503516619794991923246) (lf 1103512763743715396) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 18143619751945) (lf 136348770959444) (lf 18143619751945) (lf 18143619751945)) (node (lf 9002857884217955877012) (lf 7896071254737473241142) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804653084887) (lf 8634112177562782056544) (lf 135804653084887) (lf 135804653084887)) (node (lf 206716307161176) (lf 828753601236353050) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 2886000675) (lf 8412553050711841521688) (lf 2886000675) (lf 2886000675)) (node (lf 35738356244527) (lf 8486403096093294919738) (lf 35738356244527) (lf 35738356244527)) (node (lf 1826911) (lf 1103489670241091596) (lf 1826911) (lf 1826911)) (node (lf 3162395) (lf 972881985465417790) (lf 3162395) (lf 3162395)))) (node (node (node (lf 11074117765) (lf 3539285) (lf 11074117765) (lf 11074117765)) (node (lf 90068884532267569981440010) (lf 8486340038001930223660) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 127008023109831) (lf 8634112159970596012096) (lf 127008023109831) (lf 127008023109831)) (node (lf 2040039) (lf 1103490771766001706) (lf 2040039) (lf 2040039))) (node (node (lf 2214731785) (lf 1080958477897957420) (lf 2214731785) (lf 2214731785)) (node (lf 62126769446929) (lf 8265006135112823734324) (lf 62126769446929) (lf 62126769446929)) (node (lf 1958095) (lf 1080992560946430036) (lf 1958095) (lf 1958095)) (node (lf 17248952559) (lf 1130534362850115672) (lf 17248952559) (lf 17248952559))) (node (node (lf 50031738740763) (lf 1053967664244621323) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416639157) (lf 1008906378532257846) (lf 12416639157) (lf 12416639157)) (node (lf 53332287348809) (lf 136354743648356) (lf 53332287348809) (lf 53332287348809)) (node (lf 2007229) (lf 8781397866791225835556) (lf 2007229) (lf 2007229))) (node (node (lf 29140078338053) (lf 900803493995544600) (lf 29140078338053) (lf 29140078338053)) (node (lf 864796144299327662) (lf 8855401027962940342330) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1008928926708973726) (lf 1103490770289606676) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3227943) (lf 8191327250706466537534) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10268778629) (lf 3424615) (lf 10268778629) (lf 10268778629)) (node (lf 1417261) (lf 1053936877918912556) (lf 1417261) (lf 1417261)) (node (lf 14564270279) (lf 8265105225299742343240) (lf 14564270279) (lf 14564270279)) (node (lf 1630361895557480490) (lf 1130525564072607792) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1466515) (lf 1116992772475125814) (lf 1466515) (lf 1466515)) (node (lf 132504104607889) (lf 1080962874132299828) (lf 132504104607889) (lf 132504104607889)) (node (lf 1974417) (lf 125358687682646) (lf 1974417) (lf 1974417)) (node (lf 2007219) (lf 8781559980984648679432) (lf 2007219) (lf 2007219))) (node (node (lf 12684845197) (lf 6715389545532692463640) (lf 12684845197) (lf 12684845197)) (node (lf 16711688377) (lf 8486484158687564480566) (lf 16711688377) (lf 16711688377)) (node (lf 103971162662587912732344344) (lf 1130494775062216712) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3285391) (lf 909828290939273254) (lf 3285391) (lf 3285391))) (node (node (lf 15369412773) (lf 8043744270026546003992) (lf 15369412773) (lf 15369412773)) (node (lf 869299194305118384) (lf 8855464078357723643962) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7181492323) (lf 1130534358689366042) (lf 7181492323) (lf 7181492323)) (lf 3244337)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875298467) (lf 8855473066865280729112) (lf 127005875298467) (lf 127005875298467)) (node (lf 8338874188302428700867) (lf 1026926274868314176) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369543845) (lf 1130507971080994852) (lf 15369543845) (lf 15369543845))) (node (node (lf 11611021453) (lf 3252619) (lf 11611021453) (lf 11611021453)) (node (lf 8707709976289488437388) (lf 8855446056262632734764) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698537163) (lf 981902372551442516) (lf 14698537163) (lf 14698537163)) (node (lf 1941733) (lf 1130514569895690302) (lf 1941733) (lf 1941733))) (node (node (lf 14429659283) (lf 1008911878976176192) (lf 14429659283) (lf 14429659283)) (node (lf 1482805) (lf 128654940913716) (lf 1482805) (lf 1482805)) (node (lf 5973385237) (lf 8855473103149164445786) (lf 5973385237) (lf 5973385237)) (node (lf 7986798647) (lf 972878683977744396) (lf 7986798647) (lf 7986798647))) (node (node (lf 35736342749209) (lf 819738700702728216) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953559227) (lf 136351656640566) (lf 12953559227) (lf 12953559227)) (node (lf 6107521051) (lf 1130534357481406472) (lf 6107521051) (lf 6107521051)) (node (lf 3293453) (lf 891813893100847152) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630585349) (lf 3457353) (lf 4630585349) (lf 4630585349)) (node (lf 1351817) (lf 7896026213243641315372) (lf 1351817) (lf 1351817)) (node (lf 47833655337027) (lf 8855419045659984740416) (lf 47833655337027) (lf 47833655337027)) (node (lf 131407143526567) (lf 1103490771497566246) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1695889) (lf 1053925882802143243) (lf 1695889) (lf 1695889)) (node (lf 11745452199) (lf 8412535051706494795828) (lf 11745452199) (lf 11745452199)) (node (lf 15906414733) (lf 1080987063388209236) (lf 15906414733) (lf 15906414733)) (node (lf 1080995317913796814) (lf 1103500669249847366) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1261056276323049492) (lf 14362435670) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 1396180759832092722) (lf 8855301946572114755638) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 16577667287) (lf 128657893703776) (lf 16577667287) (lf 16577667287)) (node (lf 16711884985) (lf 7969876230037792391194) (lf 16711884985) (lf 16711884985))) (node (node (lf 12013838499) (lf 102264782405656) (lf 12013838499) (lf 12013838499)) (node (lf 34638576148511) (lf 963872580610719802) (lf 34638576148511) (lf 34638576148511)) (node (lf 12913153249393756454942) (lf 1103500665357533196) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3293467) (lf 909835988728627270) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13221798021) (lf 3178841) (lf 13221798021) (lf 13221798021)) (node (lf 102815948431523) (lf 864785692092792876) (lf 102815948431523) (lf 102815948431523)) (node (lf 1035945575865450695) (lf 128655746220096) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 2040037) (lf 1130522265135022122) (lf 2040037) (lf 2040037))) (node (node (lf 11879456909) (lf 98961684070411) (lf 11879456909) (lf 11879456909)) (node (lf 11879702701) (lf 900818887158333492) (lf 11879702701) (lf 11879702701)) (node (lf 14966972615) (lf 16107044948) (lf 14966972615) (lf 14966972615)) (node (lf 2105585) (lf 8781388844198808289288) (lf 2105585) (lf 2105585))) (node (node (lf 10404369013426501148682) (lf 15301959780) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 106115288719513) (lf 1080963973643927606) (lf 106115288719513) (lf 106115288719513)) (node (lf 48934106505241) (lf 9150666053121420951658) (lf 48934106505241) (lf 48934106505241)) (node (lf 17249018081) (lf 1071957877390688292) (lf 17249018081) (lf 17249018081))) (node (node (lf 10773132750418740527108) (lf 8486403077401597247512) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 860289795624386718) (lf 8634058113476532584506) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1843297) (lf 1130493676758532122) (lf 1843297) (lf 1843297)) (node (lf 3162411) (lf 7969903275824812474438) (lf 3162411) (lf 3162411)))) (node (node (node (lf 900803498022609028) (lf 3441003) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 26941055082509) (lf 8043744281021662281772) (lf 26941055082509) (lf 26941055082509)) (node (lf 13490512009) (lf 9150548940839411433544) (lf 13490512009) (lf 13490512009)) (node (lf 131407411962059) (lf 138001461477438) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1220629) (lf 963872580610506763) (lf 1220629) (lf 1220629)) (node (lf 3959857203) (lf 8265105214304626065460) (lf 3959857203) (lf 3959857203)) (node (lf 1728595) (lf 8855491115348650704982) (lf 1728595) (lf 1728595)) (node (lf 2023603) (lf 6124985642184786214924) (lf 2023603) (lf 2023603))) (node (node (lf 12617728140) (lf 7895981166252251250712) (lf 12617728140) (lf 12617728140)) (node (lf 1531963) (lf 119858981978166) (lf 1531963) (lf 1531963)) (node (lf 119311441666201) (lf 1130500272620437512) (lf 119311441666201) (lf 119311441666201)) (node (lf 3350935) (lf 7969849215037097885734) (lf 3350935) (lf 3350935))) (node (node (lf 125905692565637) (lf 8634040080386325397528) (lf 125905692565637) (lf 125905692565637)) (node (lf 1153027620231119024) (lf 8855473085556978401338) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15772459235) (lf 138000118136864) (lf 15772459235) (lf 15772459235)) (lf 3391797)))) (node (node (node (node (lf 1597573) (lf 3473729) (lf 1597573) (lf 1597573)) (node (lf 11208532105) (lf 128653061865496) (lf 11208532105) (lf 11208532105)) (node (lf 55531042054213) (lf 1116998268757901376) (lf 55531042054213) (lf 55531042054213)) (node (lf 13208400242012121219142) (lf 1130514568150859812) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1417357) (lf 3449251) (lf 1417357) (lf 1417357)) (node (lf 4228259887) (lf 8855464070661142249516) (lf 4228259887) (lf 4228259887)) (node (lf 15772377291) (lf 1053959967663112276) (lf 15772377291) (lf 15772377291)) (node (lf 62129856929895) (lf 1103512763341062206) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14429905043) (lf 13422362635) (lf 14429905043) (lf 14429905043)) (node (lf 1387137825643986964) (lf 7896044233139708969014) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1761367) (lf 9150639022727563657306) (lf 1761367) (lf 1761367)) (node (lf 16712130743) (lf 7969885229540465754124) (lf 16712130743) (lf 16712130743))) (node (node (lf 10625756950164884619280) (lf 8633895965198249279512) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12953559221) (lf 8265006138411358617658) (lf 12953559221) (lf 12953559221)) (node (lf 1126021967331868874) (lf 137998104789004) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3260687) (lf 8781505959779352690736) (lf 3260687) (lf 3260687)))) (node (node (node (lf 2483200005) (lf 3244363) (lf 2483200005) (lf 2483200005)) (node (lf 1515657) (lf 8633895976193365557292) (lf 1515657) (lf 1515657)) (node (lf 98530627489893313900199942) (lf 8486511185782886891584) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143297191) (lf 1130522264866586662) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1433759) (lf 810742500255236140) (lf 1433759) (lf 1433759)) (node (lf 16040452263) (lf 837768492375031860) (lf 16040452263) (lf 16040452263)) (node (lf 6375989323) (lf 1053967664244621396) (lf 6375989323) (lf 6375989323)) (node (lf 1080995317645164718) (lf 1130534361642156102) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 14563877013) (lf 1053962166686400523) (lf 14563877013) (lf 14563877013)) (node (lf 12819308727) (lf 8412616117599299239990) (lf 12819308727) (lf 12819308727)) (node (lf 16577716439) (lf 8634112179761805312100) (lf 16577716439) (lf 16577716439)) (node (lf 2056379) (lf 101166210138144) (lf 2056379) (lf 2056379))) (node (node (lf 15235080355) (lf 8043645190834743672856) (lf 15235080355) (lf 15235080355)) (node (lf 106115691405495) (lf 1035930175722389562) (lf 106115691405495) (lf 106115691405495)) (node (lf 123710025195727) (lf 1103472078591655956) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244321) (lf 1071967774337515594) (lf 3244321) (lf 3244321)))) (node (node (node (lf 581639) (lf 3318163) (lf 581639) (lf 581639)) (node (lf 129204361715875) (lf 7896107278036934131756) (lf 129204361715875) (lf 129204361715875)) (node (lf 40136939708425) (lf 981894675970031688) (lf 40136939708425) (lf 40136939708425)) (node (lf 2040009) (lf 138001058758704) (lf 2040009) (lf 2040009))) (node (node (lf 1204243) (lf 12080021515) (lf 1204243) (lf 1204243)) (node (lf 16174686383) (lf 8855337974269622157364) (lf 16174686383) (lf 16174686383)) (node (lf 1843407) (lf 8412724221582542372950) (lf 1843407) (lf 1843407)) (node (lf 811091) (lf 972878683709308936) (lf 811091) (lf 811091))) (node (node (lf 14698143899) (lf 1080992560946429963) (lf 14698143899) (lf 14698143899)) (node (lf 136901614297241) (lf 8265105215404137693238) (lf 136901614297241) (lf 136901614297241)) (node (lf 53332287332377) (lf 1103458883646619656) (lf 53332287332377) (lf 53332287332377)) (node (lf 17248821441) (lf 7453376408669798318116) (lf 17248821441) (lf 17248821441))) (node (node (lf 15369281699) (lf 963853888913047576) (lf 15369281699) (lf 15369281699)) (node (lf 175926223028256) (lf 8412724206189379584058) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101321433) (lf 134702523695130) (lf 15101321433) (lf 15101321433)) (lf 3326251))) (node (node (node (lf 352267) (lf 3260783) (lf 352267) (lf 352267)) (node (lf 1351106279510409228) (lf 8855401020266358947884) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14564270277) (lf 119860189937736) (lf 14564270277) (lf 14564270277)) (node (lf 9224444023324234498250) (lf 134703731900490) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 46732801122309) (lf 1053944574500093963) (lf 46732801122309) (lf 46732801122309)) (node (lf 3691405331) (lf 8855419039062914973748) (lf 3691405331) (lf 3691405331)) (node (lf 5839151171) (lf 136353804124246) (lf 5839151171) (lf 5839151171)) (node (lf 1859795) (lf 7010429357724455305228) (lf 1859795) (lf 1859795))) (node (node (lf 2214846491) (lf 8855211858086892765208) (lf 2214846491) (lf 2214846491)) (node (lf 1414162721943142426) (lf 8855446061760190873654) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 136904298930329) (lf 1130507969201946632) (lf 136904298930329) (lf 136904298930329)) (node (lf 3547567) (lf 8781541983078813581350) (lf 3547567) (lf 3547567))) (node (node (lf 56628540137507) (lf 8412697165899917639704) (lf 56628540137507) (lf 56628540137507)) (node (lf 5033730115) (lf 131953878499386) (lf 5033730115) (lf 5033730115)) (node (lf 15504007363) (lf 138001460477984) (lf 15504007363) (lf 15504007363)) (lf 3522869))))) (node (node (node (node (node (lf 548869) (lf 3359035) (lf 548869) (lf 548869)) (node (lf 10847144912193109417990) (lf 8855446045267516456984) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14161584323) (lf 8486403099391829803072) (lf 14161584323) (lf 14161584323)) (node (lf 1876069) (lf 138002265882656) (lf 1876069) (lf 1876069))) (node (node (lf 1663115) (lf 3441009) (lf 1663115) (lf 1663115)) (node (lf 103915460059277) (lf 8634058105779951190060) (lf 103915460059277) (lf 103915460059277)) (node (lf 1663051) (lf 8634103157169387765832) (lf 1663051) (lf 1663051)) (node (lf 16175177963) (lf 138003608961118) (lf 16175177963) (lf 16175177963))) (node (node (lf 12147925139) (lf 12483387450) (lf 12147925139) (lf 12147925139)) (node (lf 12148170899) (lf 8634085131775761973300) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 123159932829786) (lf 14430134419) (lf 14430134419)) (node (lf 2007269) (lf 8191020978444014092300) (lf 2007269) (lf 2007269))) (node (node (lf 6375858207) (lf 810731501447970840) (lf 6375858207) (lf 6375858207)) (node (lf 105015911211163) (lf 8855464076158700388406) (lf 105015911211163) (lf 105015911211163)) (node (lf 9150593986187843141784) (lf 1103492968507588616) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3260681) (lf 1071957877793341482) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597587) (lf 3227973) (lf 1597587) (lf 1597587)) (node (lf 12416508041) (lf 810742496564248620) (lf 12416508041) (lf 12416508041)) (node (lf 13490495683) (lf 8634040102376557953088) (lf 13490495683) (lf 13490495683)) (node (lf 15504007335) (lf 1103478676869480486) (lf 15504007335) (lf 15504007335))) (node (node (lf 385031) (lf 3219847) (lf 385031) (lf 385031)) (node (lf 4228243495) (lf 128654404042796) (lf 4228243495) (lf 4228243495)) (node (lf 1941707) (lf 1053962166686400596) (lf 1941707) (lf 1941707)) (node (lf 61030076833839) (lf 1130522266879852612) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 117659959279768) (lf 131948912214023) (lf 117659959279768) (lf 117659959279768)) (node (lf 9002857885867424759972) (lf 102266795671606) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441748167) (lf 8634103170363527299168) (lf 119311441748167) (lf 119311441748167)) (node (lf 2039929) (lf 1071957876316946452) (lf 2039929) (lf 2039929))) (node (node (lf 2617548835) (lf 7896044216647034552344) (lf 2617548835) (lf 2617548835)) (node (lf 1548461) (lf 7896107285733515526202) (lf 1548461) (lf 1548461)) (node (lf 794715) (lf 1130500272888872972) (lf 794715) (lf 794715)) (node (lf 3227925) (lf 8781623053369664536624) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11074084997) (lf 3277139) (lf 11074084997) (lf 11074084997)) (node (lf 58827831894059) (lf 837764094328520748) (lf 58827831894059) (lf 58827831894059)) (node (lf 118210990497987) (lf 8634103152771341254720) (lf 118210990497987) (lf 118210990497987)) (node (lf 1892581) (lf 138001058709546) (lf 1892581) (lf 1892581))) (node (node (lf 1140957193) (lf 1035922481624170540) (lf 1140957193) (lf 1140957193)) (node (lf 35737416605713) (lf 864790090139303988) (lf 35737416605713) (lf 35737416605713)) (node (lf 1695947) (lf 1080990361923141716) (lf 1695947) (lf 1695947)) (node (lf 24696987696) (lf 1103503968992739416) (lf 24696987696) (lf 24696987696))) (node (node (lf 119309428007061) (lf 14630871130) (lf 119309428007061) (lf 119309428007061)) (node (lf 16577454263) (lf 109963377180726) (lf 16577454263) (lf 16577454263)) (node (lf 48934106603593) (lf 9150639028225121796196) (lf 48934106603593) (lf 48934106603593)) (node (lf 2105581) (lf 909835981346619424) (lf 2105581) (lf 2105581))) (node (node (lf 29140078338083) (lf 8855301930079440338968) (lf 29140078338083) (lf 29140078338083)) (node (lf 105015911309487) (lf 8412679170193105797178) (lf 105015911309487) (lf 105015911309487)) (node (lf 122610245099679) (lf 1130500273425743892) (lf 122610245099679) (lf 122610245099679)) (node (lf 3309861) (lf 7453376422963449479230) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9740205138888510980100) (lf 3457381) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8633913991695816810634) (lf 1008900880974118956) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 13490512069) (lf 1117002666804412488) (lf 13490512069) (lf 13490512069)) (node (lf 1630363545429098570) (lf 1130514568956166192) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 12013707411) (lf 100064886947894) (lf 12013707411) (lf 12013707411)) (node (lf 132503030833297) (lf 1026919677798547508) (lf 132503030833297) (lf 132503030833297)) (node (lf 1646737) (lf 8486529212276024311894) (lf 1646737) (lf 1646737)) (node (lf 2056437) (lf 8781505937789120135176) (lf 2056437) (lf 2056437))) (node (node (lf 8043618172539877081226) (lf 16107044875) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16711622837) (lf 117659958689846) (lf 16711622837) (lf 16711622837)) (node (lf 53332287234073) (lf 137997836353544) (lf 53332287234073) (lf 53332287234073)) (node (lf 3227907) (lf 855785095410728998) (lf 3227907) (lf 3227907))) (node (node (lf 11611185285) (lf 1080947480969510936) (lf 11611185285) (lf 11611185285)) (node (lf 141300197744817) (lf 123157785346106) (lf 141300197744817) (lf 141300197744817)) (node (lf 6913040483) (lf 1130514567479771162) (lf 6913040483) (lf 6913040483)) (lf 3522861)))) (node (node (node (node (lf 286739) (lf 3211583) (lf 286739) (lf 286739)) (node (lf 12282355879) (lf 8634103130781108699160) (lf 12282355879) (lf 12282355879)) (node (lf 15235342531) (lf 963875879145603136) (lf 15235342531) (lf 15235342531)) (node (lf 1603336999258325028) (lf 1130494776941264932) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 9887652990688889487364) (lf 3359091) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8707655931444491223180) (lf 8412724198492798189612) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12175328513094792527882) (lf 128656283091016) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175177957) (lf 1130511271360757822) (lf 16175177957) (lf 16175177957))) (node (node (lf 12147925125) (lf 105558753935371) (lf 12147925125) (lf 12147925125)) (node (lf 12550824099) (lf 8855464075059188760628) (lf 12550824099) (lf 12550824099)) (node (lf 5704933445) (lf 9150612001129799385178) (lf 5704933445) (lf 5704933445)) (node (lf 8121147479) (lf 855785093665898508) (lf 8121147479) (lf 8121147479))) (node (node (lf 1564831) (lf 8855247886883911794712) (lf 1564831) (lf 1564831)) (node (lf 9224227824150619963546) (lf 8855491097756464660534) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6376087579) (lf 1103503963624030216) (lf 6376087579) (lf 6376087579)) (node (lf 3195149) (lf 7969903260431649685546) (lf 3195149) (lf 3195149)))) (node (node (node (lf 872488965) (lf 3227975) (lf 872488965) (lf 872488965)) (node (lf 1450149) (lf 6863008545114027376684) (lf 1450149) (lf 1450149)) (node (lf 15369543813) (lf 8265123235300205346880) (lf 15369543813) (lf 15369543813)) (node (lf 16577781959) (lf 1130507971215212582) (lf 16577781959) (lf 16577781959))) (node (node (lf 1187979) (lf 837753097467133963) (lf 1187979) (lf 1187979)) (node (lf 11879702695) (lf 7896026217641687826484) (lf 11879702695) (lf 11879702695)) (node (lf 1941701) (lf 1026943867054456916) (lf 1941701) (lf 1941701)) (node (lf 132507192090799) (lf 1130534361507938372) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 48930482233365) (lf 688139) (lf 48930482233365) (lf 48930482233365)) (node (lf 9002857885867424645268) (lf 8265006136212335362102) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14967054551) (lf 126458870415456) (lf 14967054551) (lf 14967054551)) (node (lf 25233924184) (lf 828755800259641370) (lf 25233924184) (lf 25233924184))) (node (node (lf 3422871587) (lf 8486340027006813945880) (lf 3422871587) (lf 3422871587)) (node (lf 35738356244511) (lf 8633977048683239768122) (lf 35738356244511) (lf 35738356244511)) (node (lf 53332690034775) (lf 1103490769752735756) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195163) (lf 1071961177267748926) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13221601413) (lf 3359063) (lf 13221601413) (lf 13221601413)) (node (lf 96218878664867) (lf 8633913990591875072044) (lf 96218878664867) (lf 96218878664867)) (node (lf 963883583378350274) (lf 126456722931776) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1892553) (lf 1130512369530224682) (lf 1892553) (lf 1892553))) (node (node (lf 3288473609) (lf 1116987274916986924) (lf 3288473609) (lf 3288473609)) (node (lf 11215908654132681342992) (lf 8486367063997741006900) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 13893198023) (lf 1117021358502264916) (lf 13893198023) (lf 13893198023)) (node (lf 141303419363505) (lf 1130534363252768862) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 50031738707987) (lf 1080989262411497483) (lf 50031738707987) (lf 50031738707987)) (node (lf 101717107974297) (lf 1026920777310175286) (lf 101717107974297) (lf 101717107974297)) (node (lf 66526963769431) (lf 128658296356966) (lf 66526963769431) (lf 66526963769431)) (node (lf 1941693) (lf 855785095276511268) (lf 1941693) (lf 1941693))) (node (node (lf 55528894341157) (lf 7896107267041817853976) (lf 55528894341157) (lf 55528894341157)) (node (lf 864796144299327646) (lf 117660227125306) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1008928926708908190) (lf 1130525562193559572) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3260711) (lf 8781623061066245931070) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13490004101) (lf 3457383) (lf 13490004101) (lf 13490004101)) (node (lf 26941055131685) (lf 1080958476085788716) (lf 26941055131685) (lf 26941055131685)) (node (lf 1646791) (lf 8412679177889687191624) (lf 1646791) (lf 1646791)) (node (lf 131407546245347) (lf 1103512762401538096) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1728659) (lf 864793387331960839) (lf 1728659) (lf 1728659)) (node (lf 8855301943827497320592) (lf 1116991671688134708) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16175079625) (lf 8634112172065223917654) (lf 16175079625) (lf 16175079625)) (node (lf 2056439) (lf 5682263784414951669772) (lf 2056439) (lf 2056439))) (node (node (lf 12684796045) (lf 6862963498122637312024) (lf 12684796045) (lf 12684796045)) (node (lf 136902151184537) (lf 8634058111277509328950) (lf 136902151184537) (lf 136902151184537)) (node (lf 136904298930391) (lf 1103475376321282056) (lf 136904298930391) (lf 136904298930391)) (node (lf 3293443) (lf 972878685722574886) (lf 3293443) (lf 3293443))) (node (node (lf 15369281669) (lf 8265105198911463276568) (lf 15369281669) (lf 15369281669)) (node (lf 9445602264933595545776) (lf 9150611983537613340730) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7181459523) (lf 134701180551200) (lf 7181459523) (lf 7181459523)) (lf 3260721)))) (node (node (node (node (lf 1138821) (lf 3375425) (lf 1138821) (lf 1138821)) (node (lf 1035927981531652258) (lf 9150620972045170425880) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1613893) (lf 1035933474257272896) (lf 1613893) (lf 1613893)) (node (lf 9003074083391570215076) (lf 1103489671851704356) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 11610988677) (lf 3375481) (lf 11610988677) (lf 11610988677)) (node (lf 1433647) (lf 9150593961442522431532) (lf 1433647) (lf 1433647)) (node (lf 15772278987) (lf 1008923970718318676) (lf 15772278987) (lf 15772278987)) (node (lf 15906676909) (lf 1103500668712976446) (lf 15906676909) (lf 15906676909))) (node (node (lf 12282224793) (lf 1026926274868150283) (lf 12282224793) (lf 12282224793)) (node (lf 29140480991253) (lf 131953475846196) (lf 29140480991253) (lf 29140480991253)) (node (lf 48933972254741) (lf 9150621008329054142554) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986667575) (lf 1071957875780075532) (lf 7986667575) (lf 7986667575))) (node (node (lf 35736342700049) (lf 7896026202248525037592) (lf 35736342700049) (lf 35736342700049)) (node (lf 12685107381) (lf 7379562422871689527354) (lf 12685107381) (lf 12685107381)) (node (lf 52232909840411) (lf 1103463281961631756) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162383) (lf 972878686393663536) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1409392645) (lf 3490121) (lf 1409392645) (lf 1409392645)) (node (lf 12416589961) (lf 8043600165833586163756) (lf 12416589961) (lf 12416589961)) (node (lf 56630151028807) (lf 9150566950839874437184) (lf 56630151028807) (lf 56630151028807)) (node (lf 127008828350631) (lf 1130512369261789222) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1302667) (lf 1080947480969019403) (lf 1302667) (lf 1302667)) (node (lf 12819226795) (lf 8855256909476329340980) (lf 12819226795) (lf 12819226795)) (node (lf 129755929673868) (lf 1117015860944044116) (lf 129755929673868) (lf 129755929673868)) (node (lf 1080995317913796782) (lf 1130522267014070342) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1261056275853246472) (lf 1026940568519524363) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 1396180759362289702) (lf 105565330604086) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 14967038163) (lf 9150666047623862812768) (lf 14967038163) (lf 14967038163)) (node (lf 9445854497302812229816) (lf 7453376403172240179226) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 15235063971) (lf 7379562404179991855128) (lf 15235063971) (lf 15235063971)) (node (lf 96111964126363120197550110) (lf 981886979388637242) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 12913153249393488019486) (lf 1130525561656688652) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3326235) (lf 972886383511928902) (lf 3326235) (lf 3326235)))) (node (node (node (lf 7231862348606289805445) (lf 3277145) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 129204227498147) (lf 8633941012189639344172) (lf 129204227498147) (lf 129204227498147)) (node (lf 1035945575865442498) (lf 131954281152576) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1876169) (lf 1130525563669954602) (lf 1876169) (lf 1876169))) (node (node (lf 1187981) (lf 981883680853491723) (lf 1187981) (lf 1187981)) (node (lf 106114751783085) (lf 7896107282434980642868) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040714439) (lf 16643981396) (lf 16040714439) (lf 16040714439)) (node (lf 1974449) (lf 828753600028393480) (lf 1974449) (lf 1974449))) (node (node (lf 85232590957989897410068490) (lf 1053968763756265479) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 136902151184567) (lf 1116992771199762486) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526426882073) (lf 131957099724906) (lf 66526426882073) (lf 66526426882073)) (node (lf 17249018049) (lf 7969849213937586257956) (lf 17249018049) (lf 17249018049))) (node (node (lf 10773348923200854310916) (lf 8633977029991542095896) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1581121) (lf 8855419042361449857082) (lf 1581121) (lf 1581121)) (node (lf 6510338081) (lf 1130494776270176282) (lf 6510338081) (lf 6510338081)) (node (lf 3195179) (lf 8191327255104513048646) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1138699) (lf 3457387) (lf 1138699) (lf 1138699)) (node (lf 1351106279510458404) (lf 8265105209906579554348) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14564270277) (lf 117661166649416) (lf 14564270277) (lf 14564270277)) (node (lf 131407411962027) (lf 134703329247300) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 29138736029715) (lf 981886979388424203) (lf 29138736029715) (lf 29138736029715)) (node (lf 3557187619) (lf 8412679166894570913844) (lf 3557187619) (lf 3557187619)) (node (lf 5839167571) (lf 128657222615126) (lf 5839167571) (lf 5839167571)) (node (lf 2056419) (lf 6272559594774731063308) (lf 2056419) (lf 2056419))) (node (node (lf 103364428988556) (lf 8264916047727113371672) (lf 103364428988556) (lf 103364428988556)) (node (lf 34638576050203) (lf 8412724203990356328502) (lf 34638576050203) (lf 34638576050203)) (node (lf 136903762043033) (lf 134702523547656) (lf 136903762043033) (lf 136903762043033)) (node (lf 3449251) (lf 8781505954281794551846) (lf 3449251) (lf 3449251))) (node (node (lf 125906229436549) (lf 8855401009271242670104) (lf 125906229436549) (lf 125906229436549)) (node (lf 1153027620096901296) (lf 126456320278586) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15369789635) (lf 138000520839200) (lf 15369789635) (lf 15369789635)) (lf 3424565)))) (node (node (node (node (lf 1204363) (lf 3522881) (lf 1204363) (lf 1204363)) (node (lf 1368229) (lf 131951596797976) (lf 1368229) (lf 1368229)) (node (lf 55531042021381) (lf 12885590080) (lf 55531042021381) (lf 55531042021381)) (node (lf 13208400242012121219110) (lf 1103500666968145956) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 253969) (lf 3473785) (lf 253969) (lf 253969)) (node (lf 7449485359) (lf 9150611975841031946284) (lf 7449485359) (lf 7449485359)) (node (lf 129207314800843) (lf 1080981565829988436) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856929871) (lf 1130534361105285182) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14429905055) (lf 117653516222475) (lf 14429905055) (lf 14429905055)) (node (lf 169328347742228) (lf 8264979114614571089974) (lf 169328347742228) (lf 169328347742228)) (node (lf 52232775721031) (lf 128657491050586) (lf 52232775721031) (lf 52232775721031)) (node (lf 16577781975) (lf 7969903243938975268876) (lf 16577781975) (lf 16577781975))) (node (node (lf 10625756967207516225552) (lf 8855256894083166552088) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12953559213) (lf 8633941019886220738618) (lf 12953559213) (lf 12953559213)) (node (lf 1126021967331868826) (lf 1103472078054785036) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3293455) (lf 7453376415266868084784) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4630683653) (lf 3260747) (lf 4630683653) (lf 4630683653)) (node (lf 828759099600830600) (lf 8855256905078282829868) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 98531217785703672605851654) (lf 8855446067257749012544) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805189808295) (lf 1130525563401519142) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1695903) (lf 837764092583575563) (lf 1695903) (lf 1695903)) (node (lf 16040583343) (lf 7896044232040197341236) (lf 16040583343) (lf 16040583343)) (node (lf 7449731147) (lf 1080989262411497556) (lf 7449731147) (lf 7449731147)) (node (lf 1076488969238724782) (lf 1103500669518282826) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 12416393353) (lf 1053962168901124186) (lf 12416393353) (lf 12416393353)) (node (lf 12416639143) (lf 8486403093894271664182) (lf 12416639143) (lf 12416639143)) (node (lf 16577650887) (lf 8855473108646722584676) (lf 16577650887) (lf 16577650887)) (node (lf 2105595) (lf 891809487940616224) (lf 2105595) (lf 2105595))) (node (node (lf 12013887651) (lf 8265006119719660945432) (lf 12013887651) (lf 12013887651)) (node (lf 106115691405487) (lf 1053944574500307002) (lf 106115691405487) (lf 106115691405487)) (node (lf 123710025195679) (lf 1103473178103300116) (lf 123710025195679) (lf 123710025195679)) (node (lf 3277089) (lf 999917876880851032) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1122313) (lf 3514795) (lf 1122313) (lf 1122313)) (node (lf 129205167055019) (lf 8633977040986658373676) (lf 129205167055019) (lf 129205167055019)) (node (lf 48933166964745) (lf 1008916274136907848) (lf 48933166964745) (lf 48933166964745)) (node (lf 1117024664420122824) (lf 1130507971886301232) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 1812111379) (lf 12080734260) (lf 1812111379) (lf 1812111379)) (node (lf 12953460909) (lf 109963242962996) (lf 12953460909) (lf 12953460909)) (node (lf 1974479) (lf 8634085150467459645526) (lf 1974479) (lf 1974479)) (node (lf 811059) (lf 1071957875511640072) (lf 811059) (lf 811059))) (node (node (lf 12550627475) (lf 1080992562758418538) (lf 12550627475) (lf 12550627475)) (node (lf 12953526453) (lf 8412679167994082541622) (lf 12953526453) (lf 12953526453)) (node (lf 66526426865737) (lf 1103463281693196296) (lf 66526426865737) (lf 66526426865737)) (node (lf 1157561459784024256) (lf 7969885242734605287460) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 99517413499043) (lf 1008889885857841176) (lf 99517413499043) (lf 99517413499043)) (node (lf 1441187619047604256) (lf 8486511182484352008250) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 17248821471) (lf 138001058578458) (lf 17248821471) (lf 17248821471)) (lf 3375405))) (node (node (node (lf 614411) (lf 3285391) (lf 614411) (lf 614411)) (node (lf 97318390292645) (lf 9150548925446248644652) (lf 97318390292645) (lf 97318390292645)) (node (lf 1777865) (lf 8634085142770878251080) (lf 1777865) (lf 1777865)) (node (lf 9224444023324234498218) (lf 138002266783818) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 10182981044251920580612) (lf 1080966172666970123) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 3959840787) (lf 9150566944242804670516) (lf 3959840787) (lf 3959840787)) (node (lf 5839151123) (lf 8412724223781565628506) (lf 5839151123) (lf 5839151123)) (node (lf 1859763) (lf 7231790286609372577804) (lf 1859763) (lf 1859763))) (node (node (lf 4228128799) (lf 9150359763266782461976) (lf 4228128799) (lf 4228128799)) (node (lf 105016045559979) (lf 9150593966940080570422) (lf 105016045559979) (lf 105016045559979)) (node (lf 1117015867454570696) (lf 1103489669972656136) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3383707) (lf 8781559997477323096102) (lf 3383707) (lf 3383707))) (node (node (lf 56628540203047) (lf 8634058094784834912280) (lf 56628540203047) (lf 56628540203047)) (node (lf 5570601027) (lf 136351925076026) (lf 5570601027) (lf 5570601027)) (node (lf 15504007331) (lf 134703328296992) (lf 15504007331) (lf 15504007331)) (lf 3359031))))))
set_option maxRecDepth 524288 in
private def p36850 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35d4839c0cd1bed41c611e8e5ca0bb063c8388081213238a412390b320e6390c85c80c1035a0aa402d873b0e7242c46ed905d0406186c73290211cce199485d8e6d0b2e347a85dc73b217d417685b82a900b61f343b4879b20ba02b285cd0991c52091c83890731c8606b404090b3216e0aa402d873d0e761ce437b86ef07a20f541a983310512080406190b10f9a376c3b4879b015a061473684d509a219047328e670c3619945f9814d1a2541ce3a1873f0e7a0adc83950b38e7a1ce403d807d1bb6390c81b82b7004a09aa838c247216e426471482a900b61cf48488da720e201e472190b3217242f485d80ad07aa02e482ecdf702fa41746ed50bf8a76174a85ec1ad00f20aa402d873b0e721e643cd87650ed21f5c3e682030c3639948108e670cca092c1398e110466397285cd0b91b4d42ce84c8e29212241c472181ad1b4e091c85b82a900b60cc410087cd0ed21e6c85990bb80f205ec85d50b39c5242448388e43035a0aa402d833104021f343b4879b1b4e01e485b90b3217702b485cc0c91bed42de39d8739097e130c85ace6720423992859d0b11bb605f46fb50b181064172857d0211d7542b66f290211bcd42ae04582cf21531e3c853c8a70fd5429604390a3898e030a850c8950f351fc63b887f0a13f001c21f509d80f601f46ec509985761d0c39f873d031e0f441ea833b07ed422e41d848ea0ef018c82bc0ad20ae1e023d9c2291c8d1db643f87b285131d0c39f873d01624142123c7430e821cf439c824720ee0204144876d0576422c14681b904d5422e3b68e8b20cb1cf41f2833b07991db683282470eda39c40c782b10e7a0b7c1e8476d8512388c72081a720ee0204123826d0e861d0439e873905860a3415b826b004a37446f6807b0eda10dc0688e0c8edb0adc83b8081211612e482980c303263b3a21bc29b00b61cf4056905b0f360f5c3b483cd0f9a0cc41004289831e0a221e7c76d0f910a267068289213a3652144d077048e0a1472c9099057639040d682891ce20a6403e873d079e0f341eb8436a13b08c4745509b914a1f2284cd077048e0a2484bc7430e7e1cf4839c3d520e60f4284ac8a70f5d41de123909105621cf483b9093831e0f4283bc24720ee42463a187410e7a1ce41488295010a0adc846508b848e1d0c3a0873d0e7202bc05880b307a20b948458291211f0a54846c1b304d5422e04a8246a11322944155087815a42163d79083914e1e62123c2471d1542063dc819ca0ff1f2445287b8a0fb0f5415883f6848f091c83dc18f20eb1cf419e83d49ba3062c81b4247848e41c472c807d0e7a02f414b82bb0562390473881ad04de388c19e83cd07ae383421b82311b2910de21b812b025a3744831c0e3024110de068906300b6066c3dc87bd0ec21da43cb87c90f0a02b4101806b00c6186421b80351d7a4004757476d914a1e02123d06520e2396403e873d0e7223445298aa7048e063c83d83d720ea03043b6507b8e7a0f3c1e650799156223a83ad07520ef0f94745507587ae41c472c873d14a61ce4553824711a2419403e8e7120ea064c7678e0d20a6034482d50758e7a1d0c39f83d520e70d4c1fb50718e7a1ce4833c08520cd41be040808302e941b62548db88edb0ac43b68e70a0d71dc43e84873915221ca834c7d1015a1dc43cf505d8e7a1cec82e5067856e099a832ce0d20c705ec39e873b02fa37b4830c08320b9417e0d68200a0bb03ac0b3476d8eda383282dc2cf20b302b43f49057914a1e5a3b6c73b01a20b3c3f487ef0ec21db43cb87bf015a414c76785cf0baa067a82ac22f07ed414e39d8739098212f4444cebd20423b123bcc779111141461fb83d0a09f07b480f50378e7a1cec402c08302cd0f3e19e8e8a879b0f3c05e83cc8efb1df440241bda06e201a0ddc1bb037a1c0a826c3a120591dee3bd88a0a0971c343945033a066201a824c2f5208f1cb4822c31b208722643fac8a90fe940f6384903c8eef226c3bb881b07b5410616183daa07f0e943a845218e2610e4290503d86020ca281dc71d0e0a1d5c1ab8736902f06dc015477f8efe205a1b4c39b02160da281cc77f102e0f723ffc8ab0ffd0da6382830306d20ca281bc8ab0fe540d6179831a9127224c37147ab8ef61eaa819c8ab112d213e455884ea0631cf41c6838f061e09923fbc89d0fed40be0e082b904c940b60498174a0571bdc3748ff2a0530adc1315027859a065c1f05025856a0992811c38d203602140d982b704c9408604384cf0816128a80fc70906be0e74193501d914a1fa21c8c73d07320e4280dc73d0721406626a81910a76172a80bc451202b18943178702a0270e5c1818326a02302ec01541b7836a06dc381500f899e113a806c48100e9402e26c80c2a01303a42865007899613ca802c7390e7a2fea801c5df0ea136466c485971b21400626485cd88ce100c22845c98b9a02fc2e44ffb89923fea7ffc0d91ffb11ec03a4ffb88e213ca0f1c1f703c600aa7fcc6990df21bac7fbc3a70ea13fd637c86eb1fe70e843a84ff18572099a7f7c1b904c53fb6395860d1fd72264431c8a910c513c6029817881e703a4079817289c3138427880c29fd31c3c2ab872c99c33fa465a854919c13fa62a7855b193d3f9e388872c9fcb1b6c18c4fe385921b1a7f0c2f907560de27efc1b9056a085a7eec2c904ed) (ReplayFast.packedGroup 6 0x1ce439e89652162376442081a504d12106136873b0e721cf46ec808504d2099c01481b30372030414b82ad0572128c6ea8dd71bb637b46f3827500b6080403f84bf1b361f4442e8841091e0ff42588de2a21b42c4887910ca22308941a4510f8466377a886cdd504de376c11c8ddea1630624858510b857e0ac4165505183161d0c39f873d05860b2c15f907520a1442639c82bf099a43e23d2c7a5114e1e0a883cdd90cca379a6c8cd911ac543f687e82c305960afc3a1873f0e7a063c82851058c561afa881c73921f1440626680c2a0f3130425e9078a1ff03946e850fda1ee0afc39c907521f702fc87cc6bf0c921aea87ac18f21e943de16182caa1eb0cf409050f3914a1f52878c73b0e7239448108e4ea1df21ec876c02f011943ae056895720bd43a644a87cca1c31ef4850c8950f091d8602d8760a1231cec39c84bf098641e671c90211c6d41764558806811f01e413a808ea0b302fc1ea487b8e761ce4810887aa08b1ce462a4775a0861caa3b4c23d1acd1d8601880628d53411439542cba132428416544379c72186c75942cb8596063c858824720ba0a7c84c909d0ed21dd421b8e390ec21aa434e84a9094a3684719827100760b44854808e9b63229c3c74765a0b20b42354d0990d5241723b0c0cb09523682354c739095242446d08271154d10de1239099031e42c416587750f161da484e905d0e761ce421b90210d5209bc70e82331cfd10de123861b035a016c82e829f0e7a3acc83c843704961f543eb87610eca1fa43e5905f06620f341eb82cf019621ea21bc2470c36417439e873b0d4a12a48488db1151a294c065814d086d41e6123861b20ba09c443dc4a91b611e2e39d87391bae379c30d90211bc91dd63b4818f21624274165861920ba426412384bf0cca41e46eb805b0c36379443d826f1baa08d46b180cf08de1324800845108aa378c1fc8533006a37a424784611086019c3ba878a90f7063c85881ad00b60a7c39e873904961f543eb87610eca1fa43e5905f06620f341eb82cf019e2a9c43d8d62a0f3091c3b486650b2a1cec39c8d1e8ee31b8c83c88608ed3063c858909d0596091c82e829f21321cf439d87391c4a376402d861b1c9e408487390e91ca2395c25f81850b2e02b43cb87990f361d843b287690fd220ec3e6877104020cc41e683d705a61a7468f47718e721cec30d8e4f2042394425f90d48597063c858824720ba0a7c84c873b0e721dc481090e7059642847128e571bb2394426290e0a1d303446fa50e1831e439c72b8597030a01fc02d90b121c202b406280cf1ae211c486f50e180fe016c3cc879b0eca1da441d87cd04064356009848ca1431cf439c8085056e099c86a887b831e1d0c3a0873f0e7a08d411e828d056e4142165c18f0ee2439c858824720ba0a7c84c82cb0d5219948458dd710f638fa845c07d00b606b4861824b0f9624ee45387d690f7091c84c905d0ee2063c16586a90cca12fc120807d053e1d0c3a0873b0e7206142cb893b150e0a34119823510f602b43cd87691c5a1f34861487b819e35e2354c07d031e439c39c873b204242c46f38e391d8606140d684c521d50b2e03e90e70e721cec81090b1053e09bc13886a905920b2c43d8de71c723b0c0c2805b218613148344957a1421f3243dc73b0e7212fc332887b12ae016c874893a92af12fc332887b00fa1d0c39f873b0e72255c3b487cd2186375c707859704660fdc61949578f3602b40c281811ba521ee03e8db71c7e016c86184b10f963aac3b283fd21151aa687390b1053e438425f86650d5221ec3b487cd12ae38fc4adc05b2185255e39d873912b619244ab90ed1a25256e39d873912b6346c876d0c321d3165c6eb50e180fa1ce439d9021053e38e402d90c30f9a1da43cd90e0a1cf135485d50e18e721cec81090b11bce0a7c26490bb1d8613140c290e901591dc684c86f70dde19043b890e70e7243841218d4ea1cf43b404e90e6a1db426437786f70c822a8a875c43721d3034470350e7831e42c486cc74302e91dc684c90c9031e42c4123905d053e1dc486a8e4f1ae2130c06790d91b4600bc6d18dd9213a37d4872c17d015a0234871c797114a1e3286cc771213243546b88e4f21b211742588e4aa1ab1cf439c8085056e099c86a90908ee31dc40c790b101b2437a870c73d17ed437e3a190dd00ea04e40b950dd8e86010c02281768ee3063c858874302ea116484c86ef0dee19040c790b120ba091c24190d5213a4364254829f21821dc486dc0d1019e359a860c4bf09863aca3b8d0c90e7a1cec39c87711c6e379475990c30cca1f345f98d130ed2053486b4771a1b6430c3e8909f0ee2362441890c0a1b71cf439d87391bae38e4332840117e6344c21f814d106602b43ba87a0a13f1f243e887610ee21e04418909ea1b3426486a90c9048e417414f8e251c9e35c426180cf09523944200843f105620c43b087710f021f4403380050405435e3cd80aca1ab02040c7873d0e720adc13383d5050a0cf411f50d3815a1e5c3cd87610ed21e04417909fa13e019a868c0ad087e1e6c867c895105d43361428266a1971f4442e8830a193016c02e8e36a18f080c862c1a504d5430e0d68202a183100421f50bd899642dc02d873b0952399c85cc5d32176147473290b38c3610042225071890601d282ed05d20e2)) (q (ReplayFast.packedGroup 6 0x1ec0bd805920a602b43cc88a70f5e0ddc0a881550006165c76290e520d936868cb818f032242c439d87391b4238fc74d8deb1c66395c1bb901d097e130c8578ec2a03b38cc72b81ad216237ac03d817b017e02dc02c873b0e7202b43cc879b114e22543eb882f049a1994761902109463aec1fc84050c3645ac7554e33a16237ac03d817b017e02f405b80590e761ce439e826b005206940d984a31c423b0c01984bf20d202b430c861b0f2e3aec45290ee9b43465c0c7817b00b21d0c39d873f098a43141f98da122b601ec056879b112a20bc719901d1be638bc71c918d1c5142361ec8c38a03b462439f8743031e0fcc05e80b70e761ce439e81a5034e4074135908d1bea39448c6c3d90b2e30e28c4c4c502f6016403d80ad0f3a21fc42d879b112a1f3439f8743031e0fcc83482010c360cc48c99189231a381c2cb9186a3271864262817b017e02f405b87390e7a3a547498e490b2e09ac01484570a3a16e28c4d18d07b246248c3518d80f6131439d8c39231a46262cb8e66a2b71cfc3a1818f07e61314858817b017a02dc39c873d1bae37846e98ddb1bb20f64135891b034a46326d0c73f0e86063c86283f3098a42c40bd807d1b42375c6f08dd31bb606b41ec918ca18b13148cb90b102f602fc05b80590e761ce486288411bae456c84e8dd9220e02b4332902109461e6c3c58de507f2101444a8de3105e45aa8add0b102f602fc05e80b700b21ce439e826b229e00a40d28d9b00f200bc05690690f2e186430d88a51bca43be3c09188a18b13148cb817b017a02dc02c87390e7a01ec05687970f361e74452889510fe1e0441787cd10b6368471990ef1be6381c6fa915b0b2e09ac8bd85b9004a4314095851d06620492877c4c5232e05ec02c807b015a1e6c44a882f1b4238cc3ce887f10b61e5c452878d017a02dc39c873d21de464c2cb8e5104ce453c13691791b65464e0bd80bf016216d42ea85d92326393c72a846d23331b5c2795193a16202f43a1914f02e943be262919702f6016403d80ad0f3622544178da11c661e7443f885b0dee1bbc219864121de38e42cb85d70b6943be262817b00b201ec056879b112a1f3405e80b70e721cf430d90c70e7639442cb8d189c6702fc05e80b700b21cec39c873d090e128c01483f9080a09ac7258e25233243c26d0c4c5232e05ec02c807b015a1e6c44a87cd0f32229c41d87af0f2e22943c6818f017e02dc39d87392326128c20284a91b4246748774da180f638cc6d080350119467602c919b8c36430a8ccc61b22d5464e03d84c502f6466474a85970cca464a8ccc73b0e7a0ddc2c78bdaa32b1cec39c873d232a37f28cbc18f032242c405e873b0e721cf406680cf018e374c6fe8e0b1c1a37dc6ce914f095237d48cace0706ee19942cb8bd4a0d341a41015193892600440a951618e761ce425f84c322c1457e8af80aca32302fc39c80bd2255463e3328e48a31b0aa402c80cf015a1e5c3cd88a5112a1fa43e682d304061a74822518b8d360b2a8c4c45108b2019a448c8a911221b8a8c3c73b0e7a458c1d58bdaa30b1cec61c517b80b245ea8c1c377076d460685087eca03b02f405b87390e7a06940d6901ca2ff03348bec05900d545ee0198062a2f300bc04551778c321afa8bace592286388a8b9c05920ed45c615182991cbd18f631e86bea0f31cec39c9078a2df13148b49052a2db0f64169516b88ba10fa8b4c0bf017a1ce48b3c62d0d7d431605e80b70e721cf482f8201218a37d28b2c4c520a5255e4ab8206a2c71cec5ba51619c0e4084702515f8f3a457643f8812a2b737d48a18df0a2b30ac44b25083802a02b484187628fb721743ed508d8e721cf47088e43010a423281cc33d2071370e6e18e551cae038c8ab5155a2aa37b28a1c1b32285455e0c8852f024545561bb8e58904f22544135153855a38928a8c0e321e920ce40a8832a29f020439c873d0502099a8a6c2b32255452e42e87b4a1c7438c05651498f3202b2842c377015a42140a851479c860ddc72f5145810a44ba8a1c7390e7a021413f8268a28343840cd513fa1421e4289ec377049144ee15883d0a27301f4124513781ca05e289ac2ad04d544be39c873d225d20264548808a2671f6c42e8794a263226c40d512f83720ad4135512d90fe1e72895c6d10d751dee3bd884aa0731cf41f283cc900f40e4403489b913a226a894c79f0159449e8588dde909322a4424512385ea0c6a420d0b11081448611e8d7ca12708a473a5051843639d280ec26b1c91401689090048fab1f5480e82ce9083210482887430e7e0fcc8495111813a0a52849cdd320a221046ed8de10e720f6462a50519082414487e8dda90832104888910b0e721cf455382df2125444680286fb0dde42c46f0912305be448411c9110a24b08e41a451238e722a9a890c73922420eac62a51218e722e4288fcb6f0b522d4a3bfc3db0efe201a420c841200941d68218318a0a3442c0c5905120ea3972420d0b11bbe2104885907a9083210488ed0b11bc1446e17a8318a23339d410d82211c2a09bc72f511790f63a5288ace95097e3a7a889c0830e721cf4889510d8e7a442c4b2c18b07a9210613687430e7e1ce439e83a9221a210419883ab12ca31548588dd904d2099c01280bd055a0fbc1b58120a22709a41338025017a40da420d10d04da) (q (ReplayFast.packedGroup 6 0x1ce426c858f1d570af48b3458f8f0a163c8828eab2313439c8bbd14d1b42393a8a6c4bb1c29441614e82a71c513aae3c284d9030601ec02c8739015a1e6c44a882f0f9a3aac8738e4f21820ae48bb50c78e720ae488250c180b21ce439e8e371c9e021415c90c69d571cec3c284d90ba614742e780590e7238542008445087a186422f86bf057239562ee8e549c2b3684728458f89b2091639c914c84131cec39c82450b1e46248108ebb1c2a3aac1048e9b234a3b3c86082a5098601ec02c81ad233b186c83442099d5601ec0c182089d57031c8ce42099d9e0a9439c873b20423aec2618059015a1e5c452878d041239b425491a11b6d082639c873b20423aac7678ebb09860a9402c80ad0f2e22943c0879b112a20bc3e682251d9e0a9475d84c30f0a016471f81ad0c36082421f84430662001c28e8065214704ac0934e15848a163c76787390e7646248108ebb0986021c03d8e57225e38fc154861b2146469c74d81831c29428e2c78e572312033c85182ad1cd9385675587390e76408470a8eba9d571ce439d90211d7611742528eaaa353186c5f9514f855a453a860ce3f218242628d3c07b0f0a016439c873d010a44bc15b8e3f04d60f5415481a5066208043e8885d0f3e02b48d2c17d1c1546861389178a31b021c26390ef81b6030a74fc2471d3d434e02c8ebd21a63aba851c0870f0a031485148138baa16da1dcc79d10fe204c76282a5030a0ddc1dc90ef1cce0f6470350ef8992089476286f70dde1cf4320843717ed387602c87390e7a0214897826b1c7200a40d281b30552387405680330f2e41a4452861921de10da122c07b0f0a016439d8739048a163c8c480872042134c8ad84a31d76395c2028eab006a11742548db7018e0bb414b82b3057a39b471f8271035a092403390a10fb10bb6269873905da1aea8c4c58f0b2a3b0a83dc0cf018e369a832c7430e821ce439e808504ce09ac06181b3233d414621e80650a3a04ac091478fa1c6022a176c08723450a262669102848b09141448e9b057e41ec74342898f0a1d0c3a087390e7a0ddc72b80850572099c13581b3099a4682122c73d20ca09148c682bf0f0a0f4483d85970e72462404384d301861aec1768288848b41942cb814f029a01ec02c873b0e7213048d284cd2212414474a80c7005e021c25183f9011a1e443c78895114e1d9c3cc8015048a02b28c4ce95057e46228d2c7850e7213346d08e511c92021c15f86bb234713b40615189a0f639fa832c5970f0a1d0c3a087390e7a0ddc8329189010a0ae4133826b0366456c75984c923431aec06186d1233f035c14a515b8e7a021439c82b904d600a439d84d30945439630c9068a0cb0ddc260807b00b21ce42668da11bea4654066802f21ca0a5c14e90650d7536862668739057243e23c2c739017a02fc8588785019e031c6d08ddb1b3612a4895915aa33b12a46db50519d3636ac2cb9050a32b395c6d18597215f12a472850658da2390a6d0c785019e03346d08df7215e41946fd50af8f0a03340638d9d095236848a28df5215e38348ca81911c15465e8108e952327199424847a18f4202b2444c73b0e7222228c6c73b0e723a4c74d90210b2e3a528c4d0f10b2e395a8b7c0ad0f2e22943c080668f0b36841128784a2b736848a290b1223321048838deca22f199424950d3806a117403350c1a0ca3a1a31ec7390c79122e15183770022004c0ab848b04991e163c28da10452397270ac05921a537c61bb8ba28f0b42c46d08785213245146fe8df51ba60ddc3c28da1228a1d0c3a0873d1bf6086c6f8828d04de294a521d0211d851ece2ca8bd48f0b368484c878507b2424a3c2c7851b4202fc39c80bd0d76426439f874307e638543d99145218a42c484e817b00b21cec3a0873d222e43046f68e5922aa290c5cd8b9f0522416c24484a91d8943068588da1228a42740bd80592181445e8588da1228a42740bd80591d3e430682d90458e721a7c62a47b385924114164873d174636848a282430f65385639f87431b421e1484c83f31c2a315c8a283d92232392270acda1228a02fc39c80bd0f0a1aec84c90c50e7e1d0c1f990b118ae45ac1ec8e9f1c2a12fc26191169c2b42c46d09145213a05ec02c87648f0b36848a287430e7e1d0470a909907e643143c2821f0519370e8608ebd09763b123c2cda1228a1e14095812d026646246e1916f04de456a8c4c1911d351e163608da1228a1e148ad516f87b229628b5c08902e91e1602c803300c61e1444a87ed05a245b41378e48a2d31e5c056515b9b420644710821b1d0d41462548e9494870f641bb8a429c2b36848b786c1216236848a2909d02f6016484c90c5015a38543cb88a50fd245b482850c5a2e20a747244e15815a1d943cb88a50fd245b4724826f1c2942be8b48da0a15b1cec39c84bd098242b26d0c0bf0e7202f487c8da0a0db1cec39c84bd09823a54829d0211d25407617182669b43063c6d08e339c660aa41558e2e9c6739041538e9e9b43465c0c78191216205ec05f80bd016e01643a1873b0e7e1ce439e8da11c8237b47068e9f1d9e414c03d80ad0f2e1e6c45288950f021f043e68e331cb209ac1338029034a06cc13684a31c463b14019917b0b2e41a4100806703ae04cc30c833108b2181c7458ecd230e1cd48c2865f05d60fca719d0b11bda) (ReplayFast.packedGroup 6 0x1ee439d85cf0baa17748738e051d6e3876099819c886f1cec3c285d30a3a173c02c91c30bba46ac21b43b984121e1439d873d0772387406d8bdb128e030c1bb91529c3b060c03d80590772091471980ad0f3a21fc42d8799114e20ec3cb88a50f02082439d873d203a10cc8ba91b70e721cec8108433030601ec3c291d9233243c41568e1ca3b3395c8dcc0db23a546660c182090b6a17548ec91b908b246628dcc20900f646e28ecc14b0e86475e06a8174a2eb060c03d8059015a1e64453883b0fae1ebc104917523ae222280ec2090f0a1cec37b86ef0c82393c6dc8799114e1ebc0c1820900f646ec8ba43b9899a38cc1dc84c920390ee60c1807b00b202b43ce887f10b6082439d86f70dde10cc32083b91c7b38fc2dc8d190a3e10e471e847f18f90ee6104873b1b72060c03d8059015a1e64453883b0fae1ebc1048ecf22ea131c1dc91d78916123274cc73b0dee1bbc2198e98a3ab229c41d51d3810a0ab406151b9a37212328ddc37702a9393e39d86f70dde1ce439e8ebd0c8234645ed8d1f0d3a0ddc6918e4f055a46ea8e8c059015a1e5c452878100ce001483451bb8e721cf4042826705cf0b9c0615193a32639228dbc37717b5407606080bb04121cec37b86ef0e721cf475e864117b6347c68c83770d3a393c80e8d22886f10cc21e844307f210048e684371d89462e74f8e998c8236e630d8d189b3b060c104807b002210040ab83771c2908263c282091b723a6406280cd019e031c6fe8df71b3a0ac404090ed8996030a74cd0ed1d32462c74c87852376052c3a182b101b6030c8dac08102e943b68dd8db91d3e091474c8e9f212f0afc3c290969d333a6410487851b7242668738e929d33082439d87852376174c28e85cf1b7201ec02c90ed236a471474f90990986397c74c8dfd053e117c0be8133015a1e5c3cd88a5112a1e044178065000e10f28dad0ed237636e4104807b00b246dc74f84c31c1e46d441788950f3602b40be82cb1bf946de8dd91c9236e12ec6dc814b0e86440c15f91cf9caa3a528e4c739052e43e28dbc2090e761e148dd85cf1b721ce48db845f1d3246fe15f90f89d33177474c51b784121cec3c291bb0ba6147403d8059237e02b43cb879b114a22543c0882f236e10f28dfcdb902fa440c15f8dfca1db0894876516b868a0f52876d1bb1b72082403d878500b2091474f84c32392383c41788950f3602b40be90ed1c0e37f4158918ca1db36e48dd82451d3e130c03d8785239201641048e0f105e22543cd80ad029a05f441588a50f1a121c8b590ed1d65383e26184330e761e142e9851d0b9e016470783f90802473421b91bf0885473639d87392397021c25151c9852e0a941548e25010a43ba707c4c30e761e142e9851d0b9e016421e844508be186c70751b5853e0aa47144db984121e146dc80cd236a471e8738e04a36b36e406680c71b3a02040678df71d660ddc0628785237646d4254916aa36b0abc061516b88661bdc37787390e7a09143208e071c1a37cc33291a89d6737d48a78d9c90f745ac43d4db99cb236e2753c45f08ba3a9a6dcc2090f0a46d41448db91d6518f615e863c9b7308246dc91b505120ddc25f84890f0a12e48e382452199471e3c290e707521d0c39f87390e7a399470283f3237b0f645cf42898e761e1425c85cf0baa060c02c84330976370c8df85dd0512381c76082b30266399c1ec806b21c206828dac2090f0a46f48da51c58e723aaa8e1c7852199470602c90e4a37b36e4151807b03060164056879b112a20bc3cc88a706ee08243c2873b0b2a46ec2e985cf0a3a46fc8de843ca37f117c2ee8ec0a37b1ebc03d801102a146ee2658208a37301648dbc00700cd46be30c91ad8d961ad28d5c45f1d9936e66dc8e5982961d0c72ac4a902e936e610487850b1e39646dc82ab0306082403d878500b202b43cd8895105e46ac8a28e51235a451420084cb0f0a016439d85d30b9e147421e845f1ca946ae6dc82090f0a46ac8d791b58b2a3ace8738eb2a3631e148738e369c3702143cd88950f9a1e5c45287e90f020aac3c280590e721cf473291b104da09a401281a50366080470d833122f646ce0958120a3630aac16783d91c0946be155807b03060164056879b112a1f344178797114a1e043c28433235e38e421b8203040e004c0028331088a018c851c51d214546be03d8059015a1e6c44a882f0f0a1cec20091af1b8203042e985cf0a3a10f422f8e0f8bba38f26e0c0850f32229c3b18797114a1f043c0807b00b21ce439e826704d609b400d8025034a06cc7078033002a018c0ea80df02560c540888dc0a35f10040428059015a1e6c44a882f0f0a1cec39c873d0c36111428e85d3018209ac0d29068a33b01648ce51ab855601ec0c18059015a1e6c44a882f0f0a394471291ab235b439c72751ab8f0a016439d84010c36111428e912f8996174a6dcc2090b1e1e147628db91cb3439c6e14db99cb2021489783a91c66060c03d878500b202b43cb879b114a22543c0882f1b7243368738ebc9b731e1439d84011b72117c7668e23899617742e74db9810a1e1402c873b0e721cf421e80670a3a00bc01985d31b72388c06090cca2eb1e6c44a87cd0f2e22943c08e59010a44bc72083a91c661e1402c87390e7a45d415681a722f609ac100812b004a469e19881208b1f)))) (q (q (ReplayFast.packedGroup 6 0x1f4442e87b502a90a2649f858f0006052c3a184bb239e000c26084bb048e08241bb8ba91cb20a225d4c2410e861cec3a0873d1d8612a41488db704e2292a49fc24700061e1449f8e65216a12f48738e6c9487461c8c2493f8006091c25d8e591ccd163e001824704121d0c39d873f0e72163c355893f098612fc43d83f322c240844448e94927f1d0c39f8e9f07e63834444c3d9230920ee1ac83488d5742dc738458f800616e472486ab21e2121c25e858f1cad1aae72c914c8b7312e48ad90c722ed0ee672182b920c9000e12380030596000c123909680070ee4123820900f6016439d87391b42000c8a290c5015a1e6445387af107616e4444893f17523684355493f911216e46d0807b00b20ee41238003228a43140568799114e20ec3cb88a50f1a082449f8e9f1cf63a5425491a11b5524fe4448da100f601641dc8247000645148628dfc9113000c8a28e4700064514724824704121d0c39f833f0f3f461c1f991848b7316e400146ab80f646ea2dcc2bd0e7213348b340039b42082403d80590e761ce40018e33015a1e643cd88a7112a20ec3e68a430b7224fc7498e2f1d3e408474a90c3222e18641fe90011d1d16e65218da100f601640018e33015a1e64453883b04121cec39c85b91d2638bc8108e950d56400474783fd09191aae0568799114e20ec30c90d520d116e65218da100f601640018e33015a1e7c42e88810f3a21fc42d824704121e144448e411c6e38948d884c91c7e41942dc85b5016614742ea86aa9113290c6d0807b00b2000c71980ad0772091c104873b0e721cf471e80851c1e385406086191112386c68f869d1a461d9432d826d08a200a4134488980f601640568797114a1e044448ebd213240040338eaf08b2118422a85331d9938f61dc824704121d0c39d873f07e642346fa4e15810a02b43cb88a50fd21ce439e895720d20cc40d2918704d209b41674e0f810a0ee439c873d1c29290e6d0807b00b2000c71980ad0f3622543e68799114e1ebc5218e0f06ee38bc8cd8e9e9c1f08246e0c07b02a9290e10480030dde1bdc21986411b4201ec02c8e33015a1e7443f885b0f362254417873b148639047128dc11c1e38f26e0c0c1098e37042008e389487000c6d08e330dde1bdc219864104121cec6dc8209086601ec02c80ad0f32229c41d8797114a1e0486984a514863b1270ac26b1cfe099a001cda1048e01ec39c84cd000645c470a8e2f035a47048d64e1580f601646fec0ad0f32229c3d782092375000e6d08003099a37f474990c71c9137f66d08003099a0ee403d8059053a02b43cd88950f9a3adc8788e250d9601ec02c80ad0f32229c41d84cd04121ce435a90d5238136860c1817d1bf9000e001824722e2082403d8059015a1e6445387af1b4246ec7174da18f3622543e684cd00b21ce46ced1af2185000e1dc820900f601642668da1239239240c180ad00061e6422e88a71c961ebc41d84a51b3a123470a4e7f834a09b482943b9848e0ee416591090773091c03d80591cbe060c7558e71055602b43ce879f10fe217442d88811cfe39942648e5f1ce20aac0c182090f0a407473683b90b72390c28e85b520ca175405986ab9d321b04355846f0c32115274cc4c908de13ca73fc2471d56082474c91451cfd3aae39c84cd1d56091c72f818300f6016488280ad0f32229c3d782471cbe060c104807b1b42451c0aa50b58e761ce485a509980f601640568799114e20ec10480070919414e03d8059015a1e6c44a87cd0412416c1008331230d40763c290ba9d9f42fc7494eb78e720ae486386bf0c32430274cc4330dde1bdc320873b1c5236e4738400380f60164056879b112a1f343cc88a70f5e1e5c45287e90f02082439c8e251c92474403386190006001435a815704021b041d582d29cff1cec39e914717b50ee649c8e5e848f091c15787850e7a45ac1dc4e7b8802445a5d4ce93232e3a7a521c40109190ee61dc8247228a391c73a893f841224e639d873d236d0ee611082478f0a0ee449c84b9048a0ac41239165097e46346e190e71d8524e61dc82b10f0a082439d8739148624e406d918d048a030c71c8247010a24fc3328e2492730ee41048a43048a091c39e82b10f0a0f441f2873b0e7224e473d902101b639fc0618085127e1994723493994860ee4158878504121cec37b86ef0866091412386410c3624e48774a439752132c5214ba987721cf4158878507a20f945d484c91cf5393e3c282b10e7a0f441f28dfa975313341dc82470e7a0ac43c283d107ca38b43c283b905621cf41ea833100f60164154861b12af255c0564a43830a469221bc2a120bd0ee6104873b0e720ee421b84b9048a44545219052886f0ee41048785086e3a6c26582451486426221bc3b901b6082403d878500b21cec39c8185086e09147198e9f015a1e64453883b14863a4c8108e951752030c156919297531cec39c8085231e24fa521ce9f1d3238ba21bc3b91c5e082439d86f70dde1324266918b1d250ee61048785077212e421b82451486439c43dc14b0e8621ec6e14a438e7612e43c285cf0412052c39e84330986370c8c684a50bba138c1568ea722aa2ea221bc4b90e761ce421b91651d9e130c25f8a431c9d10de25c824487730ee4265818300f601643c282451c6602b43cd8895105e10dc7078797114a) (ReplayFast.packedGroup 6 0x8c4743458d85ba39b2251c0890e7e1d0c1f98e431bea465444442ed80061cec39e8d711aea359c6c8837705d90b762cb8249847a05463a186fb0dde1cfc1a483ef148501ae06f8150805b1ce439e806b016e02f40bd802d1bc2379c6eb807f00b60a9c8c891191bda450c8a78267097e37546cd826d00721e3c0648dd2805b09240164289838600aa124c06b032208ec06ac0030e86364449c8d71229e05d2016c003005901ae0358085055a03540aac0db0992030a06ac06b010a0ab40aa823b01aa091606d90ec81ab1bbc37b864100061cec6b68d951b0a36446dc406b80d6055406a911882cf0b6c06140d58476000c39d86f70dde1ce439e8d6d1afa36246ca83770cca2f546c890e70c8246a46c2406b800635c411b8e46805b08ec6be400f8492003c0d681571c72165c71f4003800600b403582ca813f21fc3d4406b805a425c001c02d00061e1439e82b107a20f94893402d800600b488e406189b24712016c0d5000600b4030914502ce01ac04f817f2162374a04fc7390e764084001828900061e1402c90b11bb642746f680cf098602b43cb879b114a22543c0882f098e473401383f9080a378c01a845d20a101ae26991c480c31ce439d802d2042000c3c2805900d6027c054806109a2174c8e6851d07f21014858852f1bc637947538035048a019a035c7390e7600b481080030512035401690b1220a01ac243800300b237b46ed8dd70f16130c06784c7239a10146f1845d23a2427c005820280d71ce439d902100061e1402c84d322b647340138405206e378c6ed8de51bae376401a845d019e019c3c088a50f923672016c06b09460b7403580d51c6642c400187851bda163c6ed8de71bca375c03f84bf005a439c030402d819e016405687970f361e74452889510fe1e043e6885b019e000c01680e31b761d840968dd2805b021400180590b1a45ec0318dd5005a00d40d9802b0806378a2c6c0030f0a439c6f580590256048409183310a3a14cc10085b71bd200142b3806685bb01ac16e84a3a28a42c42c7443387b2066a1efce671c86199473842dd80d6035471990b10866370c0018ded1bce375c16e817f1ba50b7630d807f0006376c067805920d2069c8878dd480d713348e2806b099a0354858910500061e1439d8de71bca375c85f80031bca431c6ec81ad108201fc6ed80cf00b21cec39c873d00c237ac85691c10d6a1b043b282430b1a2f6a035d0b1099a000c6f391c5080212ec06a80031bb6033c3c2873b05ba174c035852f1bd101ae39d87850ba61474001805908be10f441588a50f0201ac0998dd285bb000c6eb9103057237640d684bb00fe0a7406780590e7201848d7906882cf45c48628e4281ab000c88e81550f0a0b740b39145055e03541ef416785ba000c3c2873b0e721cf43cf863d010e40842518de5004e059a3dac2e101851e7e0aa8e3305ba000c3c280590e761ce439e879f0ba614743da8487010e128c014802707f240dc6f68dd70f16130c222883110ba1f4489a800300b2430c6ec47b585ba1cec3c2879f0ba614740aa8e33216210cc6e1800300b237b46eb8de70b1e186c2009143088a375441881a710ba1f44101479f8dde055437b84330c8238cc16e80030f0a016439d873900c218f424380870946009c1fc8405206e378c6f6878b08ba130c21f8959105e22543cd80ad018e12a46cd463d82aa0b7485887852372163a06ac7430e761cf406a458f8006446216ec22505b90f7e00188410f0a37b48c6910685bb000c26582dd216213246f242dd81821e148c6800300c2055471990b10972030405d800310821ce439e8ded1bae379c883807f229e09ac6cd81a5018e467206ac08302ce039406a80c2851342c46f240d581aa05e2122c43d041342243c04155899a0912030c187216237aa001c003019a033c6fb80610006033472740618006033c0668df7044a05543c282090006033c0638061019a031439d8739051236ac74f808109523a54332858f0992030c16a82dd05b62a1c68d8c3307be207c410888d1fc5163e7178e9f0e761bdc37787390c823a4c30d8d1287732234410881f07c10a26104893902a9091e20e8cac82ab000c06790730006031c0668eb280c3000c06782090f0a1d0c39d873f0e7a133412283b91cbe0ddc0308e6502aa290c1f7836b024e26a4090853301c639ac0988dc680c313341228003019e1e1483d873d0e7608241dc8e5f06ee12a473380a3013e01ec02c87430e7e10040aa8a4307de0dac09389a90242147403080dd087a055c84a882c82ab1e1426682450006033c1dc8e5f06ee0824062907b0102030c15e8e29013e02840aa4003848e0a24165800305121ce425c91be8513082439d873d0b1e46dc14442ed87b22e6a144c00305121cec39c91151d3e4084261887a8513163c00184b90f0a0a2431e82bd05da1e7c74984bb1d291e7e39c84b90d761e14104873b0e7a0ddc47c91a28513000c25c87850e760a243cf906d1d9e3a6a3cfc289127e163c12382090f0a1d0c39d873f0e7a0ddc3cf83f317360f648e3479f8f3e1cf439d82090b1e0ddc1448003048e1e143a1873f1d761ed452183ef06d6049c4d481210a66038c76481311b9d1ed61bb82090f6a38fa3cfc58f06ee08240019079048e1d0c39f879f04121ed605480ab02ab01ec02c833120be)) (q (ReplayFast.packedGroup 6 0x20843fe47e790421f9a423c85f109520de42f8836908b222c43b4843911621ba41ac88b106920be44588668dc722ac371482b915621c2412c85d11011f1e42e87c68a0321fc280481590fe216a408c87f10ad1efe43f87be8ee7229c3b94763914e1d8a3f2c8a710491f0e45387c28dc7223c3714501908e14023b9c8450a0100563b980148edf1dbc00a476b8ed600523b3c76700291d8e3b180148d57033402c86aa876f0ddc0c182a3076d1f5e02c817d019e04b401886aa886f016c21b406b82fa01aa3eac085205d1f4604290248f9b021481447c981b23fea195c70906550cb6384832c8cff1ce433f426b810a09aa131c08504c50996042826484cf021413347b3810a3fba134c08504d10e3639e838c8b3f1cec2cf46838e721a0a2d0c73b0b41168e39d85a28b3b1cec2ce46178e0e185a340c7390d011a1639c86848cfb1ce433e43298e120ca2197c709065d0c9e38483268e6f1c1439b43938e7a0e4a1c7c73d071d0e2e39e838a8b4b1cec2d242ed890e0bb23d7c13b22a11eb638490128f53102c807479f800636323cec0031b111e6e0018d748f33000c6b84797800635f23c5c4b30ea11e1615f91008ed31f5412547658d2a1d423b0c0e302211aae8a0806280d701ec035463d8c0200aa2dcc75f0ea116de3fc85b591161f922d8c3a30d320a322c7c29d01a20f64167458da14e1f5a251c5b122be0eea245c5cf0ba2140c2d143f5854e016c0c1918307ea417a244d14b0fa10fd63e6889510210fb61fa874907d90f7e40a884285db08ec16ec0612072003a163c8a50f590b0603c80cb04ea00e404540d5810606341224061800635e2007d0b10006003c0308d63044e377a030c0612126003a030c73f0e8603541f9800f228a1cf40308e671c0e39441ec8df08447100c2184061801e035439f874307e608ac8a280031aea0bb4030848881ab003c00182c7001e000c16080d5001e088c8a280030e761ce439e8d951ae219941bb87b281ab003c157873901aa136489540d5801e000c06a82c7844635f2160c2231b110356007822301a90a260428ff0801f003c6ef8003047a358a142c0491ffd003e00781519cea02b60019120805b1354320400f851200b4882800f015a38e47338e0700b60f64068828503223b0a056c00f03221cfc3a1802d07e60a2400182c11aea38a46fb86ab1cda016c0a8400f8e7e1d0c01683f3051244140c1807b00061cec0078d891c72399c7628e0700b60f6406882c7050a3b0c86c83df0b9e0b743df887f0f3a1fbc056904522d90f7e25c84a2850b000c6c48e07030601ec3a19165015a1e5c45287b921ba05d40cf819b01a61764095900d1d81003e0168289001e0a1416090d907be37ec001876887bf44140c1807b00061cec1ec80d107be39046b690910996173c16e87bf10fe1e7405690e721910f7e06883d9030601ec39d805b07be12fc0568797114a1ee424584a305ba173a251c05b010a1ce439e80c104ce09b482d448b830601ec068805b097e02b43cd8895105e000c39d84cb0ba6147487390b31b090f7e02d80d107b2060c03d80030e76365426585cf05ba1efc43f879d015a12ec86642dd8baa034c02181a102561632160c73f0e8600b41f982c107be0b7470543df8e7e1d0c1f9859511110b06001873b1ace364484642858e7e1d0c1f99105000635d47148df70d5639c402d81511cda0b0414290e71cca186c85e90cb04050a1604287390e7a06940d38269050a3842101c05b04050b0602d818300f61cec6d380c9015a1e6c44a882f0582030485c42c1810a1d0c3a087390e7a423c1334151a20a060c03d873b0b2e054461c813f140206640cb85b5015a44b442d400f8e7e1d0c01683f305120b041ef800f0912436404080d321d9122600187390e7a36546b88d670cca0ddc8de400f805a1cfc3a183f305da003c24443df8e761ce439e83df228e1eca144c02d0e720a2415c90fb0e821d0c39c808505721cf4133826b03660a5413682410b7244140c1807b0946122c0018d6d1ace436c02d83d920b5128e0018d750917034c8804289851202fc39c80bd21f1122616e8e3e851300b414482c79ca20ddc73387430e7e1cf41f98e0707b22e8a144c4cd005a44140c1807b0e861cec39f87390e7a0fcc1448e251c5237cc1bb83d901a223bc5cf8b9b0912165c0568e3f0f2e173c45285d50f72067a144c73f0e8600b41f984cd220a060c03d873b0e821cf402d800f0b9e174c2ee851d21b2035c2518377035a163c2db82890c7a38243b0848b0eca0b1c6fd8a5304620a323b2c4cd0e721cf425884e909c6380435a8b9708b618ac70247618976471a245c05b030601ec05687990f36229c44a90e70f5e1f5c417848b1c0918f602d84cd0e721cf41ec80d1173e122427490e50d6916de2ee80030e7a359c6c683d90962138c6c08b9721ce116c6c2458f805a003c266873b0b9e436406b80031aea010c72e813f0b1b138c03a448b891610f422c90de89471cec26685cf0baa44147218df507b2034425142898086020437d86f70df20544521811d0236439c7ff841504620a22251c18300f6067c3df887f0f3a462405642498f3a02b2007c05b0e7e1d0c01683f3220a060c03d87390e7a0bb486c84a306ee163412485971c160f640688b9f091202b43cc88a70f5e1f5c007826f1c42) (q (ReplayFast.packedGroup 6 0x157c47484e311c13d3e04280831e663e141bb8fac91db007c05b8121123244f44838129017241bc3a78749074e0e841d283cb11d924660408083027605c2476c0870102005c042913f11da246446783ab1f023c3c121827312c236047a751438e9205d28a0c081010605c289fc71b0e6d44f60408083027a05c284bc39f212d15de38d85770eae1cda89ac1bf03821c0a898c7030382406a896c61b088544ae84691caa24f01fc25e8838a2430a9c0c390d6a23b069c0ea511989ae115288bc1b304c5011e0238074a1db43b466751159a4616a466a510fa212335a690c5a91a4144262d48d24a20f16a463d51058c22440e7f5872aa1f7140c76750f98bd2183a878c0551bd143be86680c30106406a876c5a91a39439e7498668a1cb1b1486fc779113d437675d8fe6802b0f7c00a50db8b2e123286cc665091d43563b68793011942a601c90a8a1a744fc0454d9b807e366a866c085056e030a864d021218f1a2c33f50c5819e018a861c5170ad91e96230851700ca1e9407f40f181e22012860c7630f0542fe03187831b62219285ec055005542ee2fe87210e0542e605a80b30d75163614c82cf0b1a44e285bc6950c2d092e14c81a904de092a854c27505a3022c85482d0a16b062407581288a5714ac26a8454a103133c84050b386020e9419450b18e3a0d4439b50ad877a0c241c550ab813a05e2853c2b107a9427e70283f6a13b179c30650998afa178a84bc2df07ed424e0858328a1230794193508f8eae1d42846c5030b3d422e15b83d28da71c143a986d2a10b1a1c3a850818816114283dc84b10e941e63a98750a0e71ff418c506d8dfe185a834c3710e6d419624e8e50a0bf0c0c80d505b80f201f475b505383e60cb2828c303065941161b0832ea07302740b18176a05f1d643a8502980e60522812c39d0ea10cae180832aa0470e74194501d82c6404e24e85a2a01f202c3fb9122a01709641c84fff8bea19f27fdc3a51fe31d741f84fef893a1672767c1630b3d3b363ad82eb07ed3b2615b83d09d8b1c1c3b24ec38eb61d42760c4170c1519ae2fc85f700550b9e03f807d0cd50b6616c82e69d7b0e643a84ebba2620f7275bc2c904f13ace3f3827a9d5f096433f4eab84b20e2a753c2f506f93a6e15c8e998366099274ac07f00fa3a3a749c89b10e93a3e2f4866c92cb0adc1c389649063016c41890cf20d6435c00582029d0f01fc25f883887770ddc1dd4e7f9b6220b273dc43f1ceb08240334e718bf619f2736c03508ba10fc735c20900c9399e2e28e658a06167272fc699096d397605a80b31b2217ec35d4deb811637ac0ce4e59831204ec09046ab87b205fc3554e5786b204a2728c5030b761672727c121025214bc0a44e4b8806371e29d8dc69bab1a246ea4e438a6611b40928e431b7118f604e81748c73180c31e46338c6618e43814e498d1637f2723c2b105dd390e19c83411c83103c20687029c7f01f415190849c7b0e941934e3984723c4a71bc4c908a10ede8ae83b69c67050c8ab4e2f834e45ec1e782009c530c041934e2586ea0f52710c4d508ad386e2998db89c2b063c06143e987d21d42708c19102411b3e15982ef0d221b3c3a84e0f8d161a0a703c3d107a60e6c7034e0d8bce183a705c0c7005e018a704c58b02ad381e184901a9c0b0ac40c982449c03064c6ef48ef8352092c47781d69bfb1af435d8dfb8bf61a0a6fbc3fb087937d607181288f0b063c3c24df3833a37c60468deb9b621eea6f4c93f0861378e26c8d909bc30d1c1a187029bbf0afc8054ddb89aa14ec22a4dd58bea1a0a6e9c7a70f21373e30a8c329b8f135422742c7858e054a3cac0d1006e1e526e1c89d00c536ee17a83788f2b09c43ca4db98992113a6dbc3190fea20641ed4dab8daa1b4e36987509b4f168c2e94da1816602c41e84d9d820e076c0154d9b8a2e03fa6cac8392101364615f86bc9b1b14bc0934d8981fe361604f876a9b031a0c2fa860303f135f6067827110c935e60db81f89aeb1c2438283729ae31b8c3f94d6d8d1a0a326b3c18f20c50a3e01b808a85170a3c3a7828a9ac70afc1e84c33880611a42184bd58d161d425d4c02501da0ca40fc4b9b86ea0f5c1e54a43a142018a4d4c17d00621aaa3b4c271053201f444080050ed1255e34682908f2b092c3ed8795011524fe20484070e0524e60c2883891f30afc1e948ef8f8a1f62455c29b1153032c01c82751101222e4458122914f0c94452c051022122763c18db101192256299889388e61152447c0cb053600e40d3827504021f2c446cdb10115222e39183489113432c21f476985321da2440c07921551e3e03c878e90ff016c834487b80b6255a43bc05d213d21c603e913c90df0a748b6486d80fe39ea433c73d2045219603c917890bf0a84845485d80063642033c05900cd018e02c806280d30164034406580b20192100c05b0401092e03e824a82a701ec0a9415780f6055a220c05d088110fe02e843e811701e4045448f80fe123a21ec05d0879111602e844488870174221420580b60812103c05b040d123603f848c892301fc248408d80f20232126c07d0499124e03f849290b722744494857913a21b2429c89d10a5200e44e88029097227443247e191521f823b3c8950ecd1f1644a87c48f4f22543d34839914a45a2410c8a51071207e410881e8ffb) (ReplayFast.packedGroup 6 0x1502946d0750e5d4a2e44286c2a5131fdc18f52278aba489a943c54f0aca316a8efd1df11314a1601583112507141c381507b8bd241ec8c24fd79a4a354c6498cfd087216bc7eb4cff8b5233fa83cc70520f14a063728750a4ff0b9414a527da3a60fca847c705211d06f675381bd223541ee83d866ca4f702741d3816302e949e634e8ccaa4ef10e430e52758366185a939c2df052949c63fe831aa3d747ac7f3525f885e07d430b524585e6216c43a4c758ab2156c2a28c74a44f15642a289cea417153c4ee51af85c20a528cec2b90d75466e3888ab8a2b71cf48ce4ebb8ad23aea6f5c0c91bd5393e0c88e4e9b3b07ac6ce4e438286390a71fc1831c7d2ea60718ba89103032c440507189a641c2890c05b224138760668e1c87770a8c1dd479585321e523b4c0cb0ed14516387924481a70204069512d8d1a489a88ec05b2415424e0c2919aa07300cc88e4e59898644b26f6c39b207126a609689a890e30a8c438486f81a221ba436c4bb10d9379e1d290929bcb03ac8d748f9832623e26ecc0eb1cb1219606388649baf01ec39c873b00fe379c8108de500fa37648a28dd722b637b437b86ef24bd495618192549fff1a247ff5165874645928aac75522a90d3e085834e8aef0dbc2bb47d58cee1f523d9c2b50f6549be324865b08a149b693288faa4d7186c43b526982c61682933c1630b3e1c0480d526580f601f4753526389b2498615c80c2a4bf186c3208958a4bb073c13d4eb39d2a073c7598878a4b70c241a4525991ae16a446a525790f21f9c13c5255872e0e2a929c019004e10c2928c6c721be1cba927c0cf10ed493609680310d55492e1818397071949261fd8440a48f049c6fa81488b1f09bc2c74e7b89a60ae433c86b890ef39ec43b52458a92490e27b8524a4831c4c3878d52a47f1c8c3908452a47b323434e8c8ea17f406c13f88669bbf00bc85f40d381a6377a91dc1410902468a91cc1a7054e080291bc5ff005548d62018db8a4670f541e98395203548c631591a0a0e319e489547d181b241c20dcc1b90fa142fe06390bea45f0cf44b2522d81d643d2915c68b0c02126c33e51f3874e1d648f950c580624312914c30102211ade0c783d28d6b1ad406086b6a44f096414652258f861f2a911c54b0aa2155c65b4ffd80923ff28c6c70d0bce46343955221a3c61caa8d2c61b2349487e3a48178a43b06046f9521b8b3e472a90cc7770e5d485e2f08750a42b0a7c41c4dc3818e370a3e2c6530ebd023e13a81a7053622a404783d70f221f14874911d04020c541988372a0a30e6c828521385920f82908c39b02e5483e2598178a41b03d40bc4a4394861ef2905c07d035a1d8a904c037019202326e9c7a70f6120de01b80c91ba5118e394883708c5481e2f0878aa40b1e040315203913e1cba1f5c33110f50fa61f583e8a403069c10051ff84863f823bdc77b0e5d47f63ac85e2a3f71d742f151f9835a21fa8fbc1cf063e47d68a3861092b70a844ad47eb8f861faa8f9c6930ea147c638891ef8eea40d28f6c16306120e328f5c8990fea40d28f4c4b102f1479e3238430a3cb1ca48f1c6e3112d20de41b88a0a3c31d6c8c551df8fea0c7a7c1cf8304e23e528eed18d0e5d476e24e867ca36f069c8db51d9880212328e7c5e70c15454e8a9872ea393073c3084dd3811a374c07f4e7b8026001473d51c789ee148273fce7f0119471634b87509b6f0bcc6db4e6d87f639b28e1cd7106314706839909ca37f1f9421050d5a1aa054a855c3a7215546f61cd816302e546ee3fa831aa0db41b419351b9887a001c03251b7853621fa43bc877040546c61cc838ca35f06248d6c5330282048a8d5c3fb08b610f28d4c1a7234b0aa410151a38086034c03a51a189ae11428cec39b0ea1466e2cb8156a33314148cbc4130e05465624a8e669d77066475d872ea3270d4c1f8519190561fca856c3952159463e091801f0185463644c88630c15462e39e83950ea146263918702a30f1c741ad8736a30b10748c1c5e90c150d3e1a790b2a2f345e4417860d0db21b7c3959043063945e63fc889f063a1b6c3955177893a12da8bac7230a8145c634e85ed0ccd45b61d38699013a0a426fdc087010a37ea8b5ced71ed211747b551699ec63db43328f72a2cf17a43069073a0e621aa8b2c081010a1a5c0f98292a2c30794145515f873a0c9a4a5c087010616824a3c9470b5e252a8aec401210545562b7913ea29f021c0428dd50102008c00b868b229d1a1634186850d0e1af28a9c8990fea448a8a8c56301f6411a8a7c4b709c610c28a6c7111fd9452e3069147905e1fe28a1c081010605da89ec3a120dd40fe05d80b7010e020c47685d10b4140963fb911a9f03090c3344f4f8e2e0cd2426c7fd10993c3e311870292230e8c488491984860df43348845908a203248ac5e90c1924460f282928efb1c4419a872d0efa228a483c709204923b6043808311cf140c2d14801920e007c05b81210102020c89e891911da239c48891431001244605b80b90102020c1e5890b874205d2400c80111d30e841f848e78102020c470c74f02e92006043800f100222f6384903e900320041d3906e90033d3c47088011222156c2af891509c6242a400c71105f20204042808307563e0478783351002200c0b887f5103603d41ed831b04e222f2470c8e70ab6))))) (q (q (q (ReplayFast.packedGroup 6 0x41e650489d90ab227a2079c0f320f20e6c0b19357a6924d5626585d0a6a7335c9a8c5ab1a754d3e6168c0d0a42313a9a4c0b7264141e634a907924d1134626885d09faf02bc05d84f295c7169c571450d8bda1a7496f40f381e61f147eb850d26914d36041838e9953169c654450d885e10a4286533ba68e4cea286c39b0a1a42d41c753499fae4d229a5d33507154d261cd923ea64b070c12d80c298eb4d2463a933d13d2488c650523fa16a05ca7ebc7070d2a1f148f080f3085610a495e83bd215a056c0af81b9264a48fc943835307da0b0c7eb5287a69231d49438cd6a6934d2464b8cb70aa6317a7ebd2bd02b6057c85681b9264a1c84385934b0b5617242bf8fd70e52227c2d387790d8e32a29a5d2bd02b6057c85681b9264a1c2c9a587291a754d2e44f877925da1b1c65a53499a7615242af8c6c8f8b1f1498f53478106008498240f38cae03ca9a2c2f3244149d6388870d171903ce9a280f3263e1d7c34a839b0e0e1cf493a8027003a17dc08886170c8e08cc1179347264e1c943818173070a0fb2993d32725794d1e013802907361c04982932782b6048a93ac6952552020404c933b1beb17e40ee861681e74c7c3af857f0d2a03cc2fb8617046608bc11a83ed02920ef4286c3c11be903ce98f875f073603cc34a92a924ea0264040933b264e191c39240f381e614329a2c39b0e0e1cf46d55329816e4ca29a1c5ed0d3a19a29a0c7110e1e2aba93ac35524e90e3e1c6838f010a4cd299fc083010a0e3a99ec5690a9e15944e7533b87364cd4015933982be4c1299bd3370aae15ac636533793a6154c4f75335861e0c4401553338e221c3c5964d559aaa0b245525331859228d2954d2a9096d4cbe25b80d709e54cb616483daa6570ab41325329831a4c82993c7070e7a0c3c2fc8702a5931c849645325877a496c1aa8122a4eb42b41de9275055a0fb2991c4d7089d4c8605e819320614c7e383869522b54c3638e830907360e2c1c681b902b6057c986481b87361f8c40d83db07520e2c0bc8241011209e2944d2890fc54c762da881d07b54c6e07a8172a2f3073c882851922f14c6669a85ab19a14c5e98b8ca78b56169c65353179a0232ca98ac711172136de16481cf1b6d410e821831ea20b073c88291c926271b6c83953118fc22262987c6931d794c3692d835d02454c2e54592c316e517fe39085ff0e054c260dc838a842b1bf43798214a60f2c042d38b0ca60b406c1c682b704c9085610a8640a6071bfc1c553019fd61ca297fc71f0e054bf696590f8a5f703448db5275a4ea0992977c395018609941e0838a96972d2c2d38b4c8eef1ddc39547f789d24bbc3fb92f7a5ee32b297cd10323054a7694e8c10a5ef169c65c52f5994a169c6574c378b5230da979c5a91a1549d62fc92749a0316a42d58d00a5df13a497752f180aa10c28f2c2f323c94aee10992ba9a0b16ac2d48d04a5df1fdc976c5a925d716ac68352e98b522c02973c71b0e051fde34887f6a5cb0c2485683bd0e3a0d5c0dc8348a5c70f2486652e18e3a0d5c1a452df8872154c396889f1086187296ec1cf0bce452e8a592c0a5b7073c96cc5e70e1a3fb2922c2f30e2a1b8a3fbd27b20f21fdc3a992be8fef1fdc66884870fee2bc424a80870736058c87d92670b3e090427a8701071a0adc81680c30792330c66b8ca316b217a4747870f248941061d49040a5af22643fa83190dbe3fb2966c2eb07dd4b2e8a3831e8fef194c3fb50798736058c2cf86fd0e02219c699c617095605d23fbd2cd0fed2c1e2d58c408fef2c1c39e87f7073641e466fc5ab1a651fde583849524f61cf42438cdf0736058c93390790b3e09043808e8f071a21d43fb902d219a0f2458c85ab16fe4b0c54b4cdf8e7a0e6c83c85ab1a512c1e24a927b160e4b2c9668d490736058c87d92670b3e1c041c6902d219a0f2496b85490ab6337a96bc5ab15262dec96ac1cf256b4ad47f352d3839e41d617990750e594b462d58c3aa5972c1c93d92cb259b1d6495fc73d257d4b2e24a8087090e4b2c1cd816324ce167c12087011d1e0e3443a85ab056e1fdc8168173018603d41e4831f0636073c1798a38a597058c87d92670b3e1c0466e839b071a0adc81680c3079205cc07a85ab23d62dda583c73d25960e6c0b1859f0dd61d443ac85ab160d4b2e24a873d090e4b2c96692d10eb24afe1cd8163257d4b462d58ab321f6499c57a82410a924b3e7478e931fcd4b3639e839b02c6167c37587510eb216ac58152cb86120e6c0b19267071a0adc1e490efa05a43ba964c21310754b1e0e785e705e641cc30752c58e1a1caa961c1cf25830bcc18c52678736499a8cbc411232d33762a4855b19b94afe2cf86eb0ea14af61ca8309077a0e3295dc72124b50c768a3831ca5730b0c14652b78826181295ac2f320e93af639e8ebca567131c27952b18e321902957d12306360bcc59052ad8e3e1902939c39f24e54aae39788990fea448c18d82f31645477e8ef872ca087410c39752a9898e472a953c0bf07a543761d590dca54b0094013826b0182472a949c0bd017e4a4a951c14b1d4d4a86013801d02214a7e0128804a53b169c609529b89ce030a94cc2c324a14a5e38287550ea14a56282802a910720ac44152218bda1c34910529384d600a48e552918ae21502640c55b0abe3202947c6fd0de2) (ReplayFast.packedGroup 6 0x4b3e51b85a9146529960b183690e02168c53288ed279641d496785690ab6216c4f552cf86124b3c989c5ab14e54b3e0e785ab256a2d6283ac36906064efa532d2cf06d21c049d493cb0bd20c2483a93490b4e299227cc4f914e541d62d393df27c241d2967c3690e024ea41818ae2a59b4c4c30652378e3e1c0c8ebc5fd246d0da69db83690b734ce41cd816327b20e3495e83c102510da6967937906d24f2c9668315259e0e6c0b185c510ce0e3480d937b0b720f1c0dc931b250e0d64039823f0cb6475a672c54919c94c6e54c8ce5039e1c3c98d53e78bfe00aa9f2c163071917162e287f6a7c7299c2b18976a79f1c449e752cda59a162c9dbd2cf26f14b36967839b161a341c0b18867071a0cb43d78326a407480c3065075839e41d49db4a7586a6470a532ca65146e29d427b91e4a3871d6c96650ef839e17a48e145c58736058c87d838d0b8e17141e390eea7c3153c2ad8c94a693153c2ad8a62a6374c6c8ef47f78736058c9f090fa8b730da41cd873d02c64ea484586eb269216840ba87f7095a16e2839d07321f135c60e782f31ae14f661cd934702c6219c982901b03724f629f0c5c721154f7e387871116b54f760ed81eb00554b3e2d592ce89f32a3427c8a2d23ca29029edcb750e224c847f652cfa59e4dfa9e7d3832643071480f52cf99a217a496793cb07364d1c0b192bd2036219c9828b5903724f649d48ca309ea153c8f2901f15e14b3e9bf93cb0b560e6c0b1901b260a07040dc8241071a219c9a38c1f14e633449678b5907924f3c57881cf275a335481684df26494b3e668839b02c6406c12093470662422c99090fb0b42328c243854f259d4f661cd8163203607041c683c121f617148269324a7af0dac76653d5889a19029e9c85b27014f2e9e583691a754c9e18187c526720e6c99353cb8b564f2a9e8c50521754f3e1a687aca64f0ef41a5925b0e464c9a9e6c39b02c6219c80f53cb86d2335a694cd290b5633029e4c6db22cd4eb69d68fdca78f20843c653c18b522a1a901c82f24054ece2f4914ca6af4d5c39751e58e22479297ec5130a2a4bf29d5c1cf0e1e3fb29c1c72926af3fac48a49ef8ac615244f753098d22456a8ebd1d705dd0da61b4935701e634aa1b4d35706d234d2681d3831a05496e184930924b54e0e2d48cb4a3870bcc8e153398736009499c4a83950616a45334369a6ae0da49bccd070b5232e29bac1cf05e613ec6b8c7171ae24b02958c71705e635c243cc09902f10da61b490fb07361c1428181630e3644c418883030b8a171c39e848b27020e6c382850302c61c6c89888ed10b7058c1cd849927564cd21b4c1630bd24d5c1cd836925ca4e0c9e093a909ea1bf4380904d268e0e3480d83c1077e09040dc80c3092a49a426c84d5256248449d98b8119ca2c3442d887486d30da40b1935707361cf49d486fd0e021b4c9a3838d20364c14433824103720adc816887926ea4c9424a926909b2135410a921127662a646978875039e212c84e5211a6f234e243cc16307364ea4380901b04824d1c1b49357264205d42d08089090e3a3c43c87e724ba2a621b4d35724220da45864d0b9a1616a465e53c58b5632f29e1c2f301f60c6a9e0c39b0e7a1b4a42dc2f30e2e216a9dfc5ab15e14ef63ab839b060641561b19055064d4eee164936ea773105c30753b78b562d2a9dac5a70b5629929abd35726fd4ece2f48668a513073c944827aa75b4eb448a535782c61c141cd93570e3623b428185a3093244c499a9397813205d2898c73d22624c129abc16307364d5c1cd816327521c04908836920360904079817501124c649cb81630b42121c2d58e8f10f21f9c578925d14e54e5e2d58cc2a4230e6c0b193a90e024c1400d88670a164e5c90853b18e021bcc3a393a506ba1cda9d7c1cf239209ec9d6c7e710d54eae084809902ed4e960b1839b27494ea60b1839b0b463b3c24a93490ba14e9e0b1839b06064e969a3908b264216849d1c4ad02e94e8668685a9197d31e663c85a918c132962d58ca4995316ac654539f85e64e760e7916687730ee4363539b85923f8c40e83daa5171a749454ae38b562b8a9bdc39b26f64c12652c5a719494a6e26d929aa733390422b539786ce1eb29c1c30306c64e0a9c0c17302ea154602581108a9b153462d8551139931b69c08c6d0a96274a286c70f0a194e5605a85d0a727329c65953918ace319a40ec77910394e3e28281e2a71b14142238414a7170c0c827c3651bcd1f161b08de681e719540798303209e1f129c4c5050e054e1e0b4832c8f8b19543e2538581ea0ca29c1c867064d4e062a3856113dd15362a6856713b94dfe2d385ab1959422e80d908b07194df616486c4a6f7006c0129210a6f31a746975377855a0e2a9bac3d320614dce0a58172a6e30dac0a4536f83320f829b6c2c90eed4dae21486169907320c83c53678ab6157c2b189d2a1cf439c3954b698b5216ac5b451e38e1a17b48f1904a81e7195c3e29367209a1c1c34a91e101e64bb48ca84f2a6d31a5400e8099085e4aa29b3c16325d94bde9748af09a0b341466b52eda5da4bda641c55d0ac2320a9b2ccb90aca31a29b1ccb90ad227aa9b0c22f07d94d7e5bf855916894d762ad855f19091dee3bd851aa6b74d6c6095211822248429adc56518014d665a6855f167530be2d585a9185d)) (q (ReplayFast.packedGroup 6 0x13ee0798d55062213ec2bb85b915b203cc2bb92e9039e4bf22dcc5c119a113ee079875507361cf494b8d550622150c27d85b90cba275c84c8c5321f24ec42e245b989f619742dc82f1273a2b7c2a38af88b7313ec32e80f30eaa0e6c39e92970e0a16e4969815b21f216a463e85470ac227b227dccd109f60bc49ce8af089f7197466880f30eaa0e6c39e92970e0a16e4969815b195a2bc487c85e921f6328c27d85551ae226524ebd31513ea151c4eb4d558622464c8fa8d55257d47d6181854323ea413c4ec525781e60e6c39e8163274a05d480184a924d147d607984dd0e120e6c39e92970eaa4e9c2dc85e302b6174a4ecd1f524ae276298dd31b12ea151c4b8531b8ac2152c52e53158ac2152c63952578ac2152c63b51f5994227a42aa8c6693b327642a389f8a327138c0794a7f94e229fc2a5897ea30f47d418c4e119c221502766c45d026d33663888b928da709043694afb82c6168a558c2751bbd1e2e0798755230d1b4e243866c8ccf02cc05883d28b730e6c39e878a88a7100c229456f8bd2199a27cc6d301e50c461888b7309f203cc188875d0ade0e6c39e8ab126f216e438086ed0ea2171457d45b9a6f216e457d4ab189f20c4418185b9109528de93a872889f31cf407983110eba0e6c51b86ed0ea20c2418187010bd215bc2e28ab119b213e251bc311146e16e42b78b73156241cc2dc8b73156233662d48b7525aa2c02558c5e9156213e25b9c0f30eba2bae1cd83bd23252ac65ac92d515e129961af8ecc946f28dc1888a650add2a1e2d48b7494cb29942d493270bd24f6a532d327279e2d6251bd3cd062315bc5438303061228dc1888a65156216a49ba4ab18b522baa51bcb73150e0c2418182f10ade336451b85a9156128de9ce85a90bd228dc38891e50a1e4be2558c5e915621c447f392f91132143c4484cd986222a1a5b9ca870ade0c0c98d4a8796e615bc66c8cd12672495c5434cd996e64c5492b9073262a16a42b78b7324ae4ce42f48cd916014c565b9933914e64c542b74afb8b5229965328afaa6f32bac9baca6d25aa2d4a99cc0f326531d643849308a63b16a4691531b94e64c562f48cd915e14bbe2d48d1aa2f316a45444afd8b522bf2543c5a915f645e45434cd9839e480a5b9c56f16e64bbc2d48c3919b2348a986d3dd064d33662d48cd915194bbe5398c1f19aa336616492508f171e2c0ba4b738ade0e6c0b1838d20360adc12080f316e616fc9348175090e0224397889910e63a3c55387e104f2355c1648c548da71d64984456f8ade1b4c66c52bf99ae03cc2bb910899b303cc66c90758aee443a2e2c39b0b89336618483031632335c18889250bd23562188c30306221c041cd81630b46021c9e949258b52336427b892495ff2bfc2d48aee9037005c08891428da703cc3698577109603cc2bb830305e2197457992e90b52206a579caf122ce073c53946d38da6334483a8ad98b52347a3b8c5a915f51b4e079830906060bc495f86d30b521dc4271881b951a073c40d8c7c8ee3138c2f48af315622b6427b87170ee2461295fc3090606170453952778d3a49da87dc5e918b64dd459c507581e61b4e1cd873d252e1c042e2c1632746168a2e0caf1273e2d622bbc5bb21f515be369856f0aee335c9ec91088aef335c2d485c51a4915be99c839b268e03cc39e92970eaa15bc95f93bd0aee41d42f1815b0b8213ac25981790222006c97783bf24fb49f41c552bf81e645541ad92bea5cb4d1c1c6930520360cec0e09324a57f03cc3aa856f0e7a0e6c8aa92970bc6314c2598dd9211541ce2d48a8c9bb337640bc4d5581e60d9c8aa481b883a41ca369c6d31035314e1cd93289037206c2dc910e954b138c2c2481b9036333c62985a91a3a495c6aa8aa50736058c1c6901b075209040ba8089263a09e292bc69101e61d64877481b81e6335c40d87590d224424877c39b02c64afc1c6901b205a16f42df90cc90372aac62c8d5b05924424079839b02c60e3480d8241056e2dcc2df926902ea121c04492571d1d1b4e07986d325ca16e440d884a994f0d8c1f8484b9a3e16a4668481b89c60e6c40d85a914e6328c5ac84fb0e2e43bc6538af090372dd463e8cdb151a32b438b841d230a13dc43490ef108e2c0428d836327091b4e40d85a919a216a4079839b0e7a1b4c9a38c1f14e6328c66a84fb10962d64986930b878e0f2418e484b87361c5c8778af1109624544318d35910a3f8a425c1c51a69206e079839b0e7a4a5c96986d319b6347c5468cad1872348c27b82c909c631f420e918510d2212c423851b01ea206a969c39b02c64e941c683c725630f245b950f98eaa426426e85d2a0eb03cc1cd873d252e415625981749a6b0d9c1934ca78eaa0e6c82a4b7387364d1c0798163205a030c24a85bd24d12dbe3b8909c924b2dcc958930a863b13ac26e80c281e70c740798d2b0b560c740798cc286d3153c64c431d924a34d4492937916de329c9e5892506d20c241789075039e4ecc5a685130a2a0c7283ac3690e02058c2d193a911da329c9e5892510b64f8a653cb6f279624941b483091532073c95a8b8096df24941b48303161929965b792d5150d249653283690e024f2c83a85690ab627944928ca702c6216c2d1507586d20c249e58a65262a41d42d58b5325a629b218ec1cf063a43e2532ca6526fd) (q (ReplayFast.packedGroup 6 0x17d433f5401819e019a9ffc70f20910eb61d683da83ff07fc30f53fd82c64fee1cd838ca7f3073c84e50e185ea0dea0cdc0cd0336438403253f7838a427286fd0df0e554f8e17a86e2a1834304033433385f20eac1994eab87323aaa757c68d1d5d0eee0c183ba9cbf027472f50ed874a43b2532c39d14c9497e34c925e81a7064c069512d873244b28bbc68b22ed42663aa9098851f0324147535d872e4d721aec71d0eaa0d749f1408f818e023a444c61b111246929fac7cf0f0e018c0028202a7e704f49ad53b1a76203ca9f8c2e505ae030a9f7c3a7252d4fb61d083f2a7d7161474053e9808a01d2848c3a321214f8e2be87369fef1a647fb527f812249fa9f0c0bd017e1aea9efc67f0f661902455cf971ea63c544558f6ea7b7020404384b6a69b020c04385a2a4af41e492b4e078736020c04280b70172381c9a653d9a16a05c29e9cc4f0bda31529e7c5f903ba4f3610681c2a79742543c1463b8c761c0a733c59d0b46399c0c680c2988331a42d48c7c96772cec62053c982f205d407288a4a783014c08853bd82c2040c0bb53b7861a201299bd33718b14e26015815f071d4c562828414a4831c8c9c449c9a48227220fbc1f726293e062f68f80a74b0e940bc8175020e4e929d9c301217509de12182768b8b17142a4855f180542362dd908ca323464433450fda1fa1e6a9d8c73d073640ba9d5c26f07b54ea62b893a78b76178a941c71f25054e96041802aa747020c042901aa53f4a7c131539f9f0a3e5c1388f14a5a7021c969539183260e329c7c73b20f246229c2c79b21fa003a9bfc8e726aa16829bdc3ab15712bbe0b08aeea6f30ab413351898a0646229bac2ad056619fa9b2c2ad04c54d7e0c48122a6bb0c0c194535b831203ac09053598316201287fc3030f8937460ba81790106374407290ff00a6003c969c40500552eae9698bab0abe2ee2969c55b25a526ae4d5855b1349473615b826a9ba300a4012873b100a374405f91cd001d4d1e1a4818f02452cee9ac856516754c9e38393270e0e495c9c75315874a4c5299ec3a50dfe1bc46f383290a820644083812089a313442d1533982d2052235fc2bf0d7d496e92d8aaaa66f2ffc1d58b9491170d3c180888aa64f0c048c4531b82ba167a5a2c2f915852cee59c8b3b0ab62d1298ac1e323ea4c2e0838328960f2c1c60e4bfb87562fea97ec5ab19094ba64158668a5cb2e8c1218c54a5c74cf499b52d38aca2e9295fc0ef0e0549f67cb8f5304de3e1292dcd5904862ffa92bc7232505489e083802aa3eb0c14183802aa0f30c2c83c411986721c0a08ac115023220128c9c5350a521c0a83cc30d0055320e0b4848a93a7274c4e6856918bd274e2b1855b13a51e2e6419079272232da3b8c7710f1544263918507061a1c0a6eccdd9220b4d749b250fb978a446c57850f99dba377c78a50ed82160cba839c701069131069af8b56981741cc6058c1d0ab23102839d35b0abe156c6024dd99926335c2ac8d3a974f157c5d34d559f5a3e5c1ec8f44992b0eac4da454da44e15325b9c15d0b452c2e07380e90e052bfe17a82f3163d2bce072817495df142c2cf49ff8abe2bc24e4c70d19e526ee57785ab161524963468259074e02740f482928f17272460e4771992a152464a8563137513ee27d8b73062213ec07985430eba178c62984dd09d644f41cd877107e249f4376915b096637640ba4771877e0c7227dc4fb21de1e2c579831109f61e2c87c8cd1124a43bc6aa8770924b33442b190ef069e16a44ff478b89f61e2c18890f9124a29cc8779072924b43bc4928aff25d23556289910498d716a461c4affa1de0d3c57f4925924a17a457881cf27923fb2492c72307360c249a380f3069a35523c5c31109f643bc0798c6b0f1643b4271892498d70c4427d8c6b21de43e487d8a730a922a0287dd0fb0b52152466d50fb8bd22bc49d58ca2a1f313ec3c58cd7221243be18490b181e60e6c0b1902d20360e3426e92e298d70d3c6358d719ae215242b189faa0eb155c4f34d7193d6155c6514c95981e155c4dc478b8622150c3c584fa98d7150c0798c6b192a335a6aad30b24b5325664a80f318d6442264ac30901e60e6c0b1924b205a219c26e83c925ca0c9a4e4cc2b0a962722635c755216113ee27d8c6b0b812bce9e08a6c8b8341cc53944fb95e613ec1888c6b1096464c2e0855f15be4e7c5a34c6b81e60e6c39e816302ea12cc2548afb24d2318e375900298bb144c97c4aff8ac616a4500497195fe157c2b1897095ff296c2b5897295e70c0c27d83112326413c4fac9f50abe158c4ed49f598d227b62b589ea939f27b44e789dd8abe15ac4ee49cf93da31a42b189ce93db15242a98c689037007c40d497593da15242b1897493db298c2ab897293af298c2a98a5a924b24942af854918e524966318553193917166008553181d16e62dc855f0a9231aa2dccc950aa6317227dcd5509f603cc83a80f307361cf42dc85c50e8e1d1480192570e023b3a2e2c5b907361cf42e287010dda2bec25387508b8b03cc96990ee8b7335642f48aff124a335a27dc4fb01e6355418885b914da17142bb93c08b8b13ec1888d550b7229b453d865d0a8e297a2dcc0f30b7215dc8398a2714660bcc57945b981e61d542dc865d14e64c6c84c8c5321f116e6079839b0e7a4a5c9d287010b89) (ReplayFast.packedGroup 6 0x1c1418b89df196e32bc097856b13a6193c658844d05864b1444c88a310c6207c1f08c1305be4fe44bb444d862e01a43828cb713be15ac4e9864f19621c1c65792c528c62264a1480f510c61c1c657874d0e9602748b68177052a09040a581c5037a24545dc825919650c5e034831713d601a407a812f026211348d18d64889b1d340bb844d06624d6a226c74d02ee113411e8d5d045208cc11c922d1ad635a46b98d7b19e248e2226cd771b5208ec11a822b1cb6384c4478e2a88870714888431780d227ac09783170886193c64d444380d21c1465087071932518c4ba92c51146207c22182c305be0f843b844438e0e32643828ca125b20714034946312ea1d343a59110862f150ca35865b0e0e1c143278cd51986332ca388cd725b2518c0e28a730e1a1d343a582d5051a090412990e719a106c60e791c080db08941f7406980d20dac3a6874500da08ec1fb406d8a8603d49b8406980d21e9403681b104461c1c2188405047a0fe4a3987050cbe08d4115823b0c32384c7158e5b1cf239f40d3829b0976080c8658444836301a411e87050f4a51cc034807100da06c4383865f046a08ac11d8e13062e39dc383874d0e961c2428b8c9915c2073c8888a62862f00f430c85430dd21bb43a58e7708b639e47158e5b089a112c3e4805b034e0a6c2e193db04061f2c8358db1058236a42548e7d1ca201fc1fe876f01ba037c0158ddd264a41820d8c069036208f473b41b180d21e94a39812b0e0e1c14384851718b6319c56a8c61259a072c3048317047a197c115823b0c3238ac08d8e5b16720a6c38882030e561f2c3e78899102222442b685a701c20ffc3b940698f4a1f4c411883328e604ac3838705088601a4230865f0c6218ac11982390c3238c47568e171cc246a41e790c480d304ac3e994730f4a2004034878710221e0484d84430992208c41987070e9a1c143a5865f0c6218ac11982390c3206c47188e270a2e3194600856d0592467a0d8c7070e0a38d410182070362069c70b851718ce45346304e3585520a6c73744438f4a1f4c411883328e6200409587070e0a51d403487812112426c32f8229046608e430c84431c6a38647319405834e483614d82028887492422184411c6202ac751c013040535863c18db1241120ce3a684b12419208e07a854302911f4e3d28ea3104635dc6bf8d6928e61c1c382865f0c3220042a18359045208e46b58d7300b60a6c0d382030f961f4c6d88833280a35841608d5c9ac313243a280d709e612a46c3807f07fa1d8c06f8d6128da42d28cfc5d514b6467c27954059afe360ca3a924890473a8c6b494730f4a1c1c382865f0c3235dc11482391ad635cc14d81a704061f2c3e98db110660b046ae804f104630cc6c14ea3846635da411c82308b612c46bf48238e0e49242208d7f07f210c2400c031006e00fc6bf84b11ab91e960398543025603d40a48359100251e4114823908b2035c2378479104600fc3d248239afe37fc7188e611d42033414d926b249a3ab43c28e8c8f4b145c4118d831c0601a406687830f4a1f9400884209047145c1fd84a908423a8c4118069211250346c34ea38f021e0c84487e5280a3a84a068ea2a80b145ca02842107fa3ac2a3cc74d241939fe73f940c8b871d142e185e2a8ef1d140c985e2a8eb51d47508e7708be08f46bf547588b6118473c823d1b0551ce274865b0e0a3762111c707044551c63a285e30b861382a37ccb10ad2278a502c55b0ac62812503c55b0ac6281aa36c53b0bc551ae07a874d22852006376874d27462002a34c56313e1519e17a824306f9439e2f6869d21cd4ae61d58fe107b6090495c53ad84864eb2a32c3a51c51518e0e792cca8c3033c8bd5257a4ae00aa9c8c49d24d11fae0c6939085ef0bdc18d41d5819e0a640d4803304de0b3c3f581d491530f6414e88a8a8bf00a4010801b07364d2a8c0d18122f5517639d8750a8b746142af9300a89b1364a264cf18f9636c41604a17869a38a22a5ccf1142e152c6645459854e081a839c6f320e549ae261926aa8af031c0335455857209aaa29c4c908a91dfe7f083ab0efd51463708524a89f06b4444c4c31111437e86f86c6a89b0afc35d544b8f7e1fba521d13504c5068e52181a2a3034604167446788ce48d2a24c401097610faa23c02f00c9511617c837aa88706440934345868a0cfc1f6458d835209bc2c647698cca1da2a20c3a70d1a4a5a9afc0eb26bd50fe0228110a87b049c09280b1003201d2267c4cf0816115aa1dc831087e50e60069437802621faa01c689280550d626286aca867016c19b5431a34608faa17c0e3024950b60c78126a5af03ec8dd52cda5ae1b6496652d7a5ae1caa9ebc3a127ad50ae8fa802b020a0ca24bbd42912ee156c4b94a9794e22a5c2ae897ea85315a42b18a6694ff25d453f53b38e124ecaa13c5b302a6425442c54258e721a2c8475423878a0fb2a0dc39d283550861ce81ed2835507e250859ca83b0d541f6503d869640f2a0dc34b1c5150662cb8f2ca49f0a6c9275417987650562d58c1484a3097c12880f2a2df01648b754138062037c066815327960192a08c4c12355503e04282b50185503625d84010879502e2338e4aa813037c0be8152a80f099c13181c10cf938762ec81811c391e9601887a4a80b0fec22d85170841467633c919ca807)))) (q (q (ReplayFast.packedGroup 6 0x142c2e940ab9dea0a8477b82a91e1219e47818661054e3bf405383871dde0dd405580dd0b2e424c3db83df0921029e77a829b1df2067c00f8297014a0a9c77e80c305423bdc01287cd05ca3b22052cef505423bdc1538efd05523c2414b8025033e36646cb80a507aa09ac1868677068e4afa052c2a91e12134c78184d71e02100426c8f0705423bdc14d8ef9054e3bf405580a7014a03740138019003e0dd499a838706fe3bbc2cb90930f621edc1ef84930cc242fc77981a70ece00cc11b4e259c4a424a895c4d30cea44aa10ac30b042a17fa838c2b322012256066813300c91fa62e68efe800f0194003843e846f08dc76842238982088c780419fa942067c0c78efc8447131425e8f0904463c0a0cfc19f2919088e2059230833f067c77880cd03123bbc03d81911e0e05ec05f80b107b222540d085d504461764279847f1e09088e3f68ef5054e016c0bd86c10d9621bc78482230fd122560cf8ef1019a0624777807b03223c1c3f68ef5054e016c0bd87bb0f721efc49d883927ea526c26086191e1241c4780419f9de203340c48eef00f6064478387ed1dea0a9c02d817b017e02c4095889528f23c2423f8efb0d9613cc39a85d5293e3c0426082490f7e08e477c83d9033d529e1178ef2a94b1b442795325a26a09aa704c26b23960dd4704507181561fb477a80bf0b5a12f4781840b099e0624777912b20e2198477b81ad2649528e06794a0a40b481477e5249a4923bfaa50d26f1da1225644a94799e0a04cc77848959de23bec44a8ea384523bd244ac0bf0256526c77d8735293e3c04066817b00b2063c77e82ab03123bbc03d90d721d2433c44a8ea30a3a161422c847d28f210fa751cea30889527e239949d8a66161244ac6190c362254780549b898a06447835499844e3b42a47c0cf291d525e14f948e8443088477d549589ae115aa49c18f025152460199482a91f089477c4227844e3beaa46cef9291708e477d548981da4afa5cdc29904de46045cd9138a90f116406280d908da3bc47688f05026645f2a42c1930cf2369aa41cefb04363bca118c2311de552060bf829d107151fe3658e7a9e1f01f415190d68147028c72bc1431df5028e08d8113022e028c06c8e568147046c08b812b06623c146cc8d971e1e3b440a4833f06820ce477a80a31e0239041e7c46f1b71028e05180ab0972117c25d84c31e063c2404380c305723bdc0d68201079e45f2a3ecefb067e3bd285ec93f217951ee0c88122a8f30fec77f4237846e3beaa27c33f1df548be0a08284a40b0cec77d51f980b61e8443f83df0026124a8dcc07d23f139ae0bd81811e0e132c2ee852f0ba10006103887b213600049024e5d8c36130c86790e9087e004c8d2485f84de217a72cc4a51dfd08c61188efa8fdb08a477d47d9831e0f9409381210a5e0064782845f0fa23b421f2cefb079704fc0a18ed108be3c121c2cef102f605f40c0817f1dde3c1c77e935b216a04ac09f81430a3a14ec7688f051e02117c1c290cf214246e21c2d22f1dee4d6c3ec87ed070a3bd415d821b04420dac7798ef9079606a4137837522710e1685a853b245e3bdc780935b027e3b440a18f0508be147409585370a7a020c6cc8d971cb23c2415f8e0111f20f541eb83e5070a3be438182d30d82397272cd44f1cb2001c7355475a34a3c02937c23d1df53c3e09f8efa9027147429d926f1e0e13cc2628187102518a63148f0ea6cf11a491849d3874e02440bc478b8f16274c9b3856b0aca277aa39c5630ad232baa38c69305c61f4aa36cc4f17ee0eac5c645319712312c1d58bf08a4f14c42938702a8d72964a14ca410756294a64ac9a1192a272a980cfe717112a5e1cc930092ef25dc54b53f98a7e1c0a992c3770499088e2628838809f013c11153018722062c1c552e9956628e40e78b769a5716ac69552c58b9e40fc061527181b24fa28cfcb59178a0eac60f4bcf979e2d9c1d58c2ca2bb006c0148430a29b014c3b04e579cae0522888c2c90efd432e7f390331fc1244604080851221417e2fd8e0e9f070e549d14ebd8d323af2104c02f0412515a3efc27704864ba43ef4dfd9bfa1a0271ac4bb22b9377634a8fd708564f6a664c3092745257e042808306120e424a1cf831e21241e3ad8906925b250c2d4892c90b3257c42c4685817602e404380850d09257e8ea848c92030214041839720bd2336466895f0486240265bc4e91bf932c60f290ec98b7460c97c886b0db649c24bac29323a60a52419d3012305208e24a85bd0b39200604280871ba91f4e1d181e505191e962ba90288eeb1c1c37486e50e0a197c11286408ee71c1c38282130cbd1dc6320865e835f069c0d783188c131c442e1c7752581159e36f83188887422442a43e182c64af2034c51500d10c5e104940c80d31c2457883e1062e01a4383874d0e0a1d2c2b389e113d215944e6864f13c6518c96c844312e5159e18b812f026215a46fc87050e0e33041f083170baa01a43a6874b047a08cc6b481cf22222a5a1f0c3170baa01a4383870505860f842e1812f0ace15a46338cc119a6193c6648609152e0b7c1dc8c1c8c13073c84e8863110a1b1a2e1c069062e0f8438289e913ce15944e6864f13c60b0c962889f089b1de436343e18e0e1c1417183e113c227a4a31897287c31c142b385690cb6319a18bc0690e0e) (q (ReplayFast.packedGroup 6 0x18643198f010c6e1224101413f800e04fc77c82ad055e3bdc77a82310f9608dc30c895a846f08c43e58007027e3be41578ef5055a3bdc0d69475000e0304013837e846303ac7778007027e3be41588efd055a3bdc1bb82af1dea06b405380c1014a0374013893b212a09340ab86610cca08462c591cb1e0504fe09f8ef524de3b4402c80eb1dde001c15d8efd056a3bdca5180dd0422189c71f413fa946029c00380c101d63bbc03d8027027e3c1c26282371da2092478082310c3211d42284231a94608c2124d4a30c3608c68db8230846f029c02d80eb1dde01ec05290d7219e44a4835819f046e3c0430d91a510f6004c0028331088a428c83b4237814e03ac777807b014a001c06080ef01da009c6cc8d970442116480b4221a3a245bc30c80350fd104fe013813f09863c0429d83ce827f528ca5080a700b603ac777807b014a435c00380c1004e067c09f8f010c36397443d845f06623bec78283cb1b1904fe29d8457089e186422c91d0814f03ac11b8eee800f3bc41108f0905b203ac777817d000e0d1c78182211e12007c0cf813f018603140538ef500b601ec05280dd004e009412491290eda20948dc86ad1dee19847044007800e3c0409f80270c320dfe2378450800f0d1c78182211e12007c0cf813f018603140038efd014e3bd402d80eb1dde01ec07780a5004e186c2618ef102fa44a41c2882524361984356434784423c2425f801f033e04fc06180c5000e3bf40538ef500b603ac777807b014a03741bf8f01068e047429d83d51e0e0dd40c2908721250d1e1bf8f0104423c2425f8487003e067c09f80c3018a001c77e80a71dea03ac77780ef014a037401384570c320d1c6d38f0686ff088478480a71dea186c29e4221803e067c09f80c306fe365c6cc819f01d603b407780071dfa18d41108f030c3218cc29e8f00844319d433c82210e0518d609f80071dfa03bc0768d991b2e18a435f453d803e067c09f80c3018a001c77e80a71dea03ac77780a501ba12ec1a38f07046e0e1603d887b28760cc43ec434780b601ec0c2887b04920cc43b68e2485cb19d490d4245867a3bea110c347246504fe110813f1dee12e405a80071dfa029c77a80eb1dde029400f84c90f0a132c7808f091e0e186c0c291b8844349bc76880cf291904fe25c80071dfa029409f8efb067a0e1209fc4c701d63bbc03d80a50972029c77a805b04921db406e80251e0604fc13583752126088209fcf03097201ec052805b0f420f7c330813f0b2e3c1c26a8f010802123a09fc4b90921001e0538ef500b603ac777807b01da029406e80250752060c003813f048a1db429e84b909ae136426987a11e023c1c78183df0b2e424c200837705ca124a29ec2450eda001c09f80eb1dde060c1d480a71dea01ec07780ed014a00940cf8d991b2e18d430c86331e0218dc77b82270a7a198433c8f071e0613042cb91f88c6f060c05280dd004e06b41bb91b912b6055c25d87cb0b163c0c49d91cb0cc2093229ec2270cee19e438185a30a7a174a31ac007003e067c1bf80c287d7525489593f886ff13b435e42d38a765252122c02701da03bc003878701d63bbc0c1807b014a029c77a805b027e092400f819f0972030c1f58f070fde1f3c1d48025048a3bc477c83d905a61b041bf8f0109763c0c35e861912b63bdc33c822686ff36646cb837e87d736646cb84c11e020dfe3199487234104fe00f819f018a4402003c0eb1dde060c1d480a71dea03b405280dd003e00940cf8f09000e031406184c90996131c7808f071e06186c2cb813f10fa20fca1a886d05cb19841138ef6827f132c78384c71e06165c3b68152800f3c240758eef0306029c77a805b00f602941bf862721ae433c003851d027e3c0430d9437088904fe013801f033e4a6c71b400781d63bbc03d80a50306029c77a805b0c4e44a44128027000e3c1c09f861b079e3c0209fc0a5286a198417240078c4e009c7108f011df6029c77a861b00b603ac777807b014a060c86b90a1219e0faca21812b027e0f2c0038ed087d7029c77a861b01d63bbc03d80a503060faa313c4c5098612fc7838f011e0614ec267437f9e12029c77a805b01d6009c00f819f0c320dfc38f82e50c4e12e426284c31e0e3c042e884e11b71189e33086191e123bbc0c1807b014a44a441286ac85cb03ac77781830752029c77a80ed014a0094172437f8c323c240758eef03060ea40538ef501de03b405280251b32365c38185fb05cb089c77b91b905b3009c00f819f098a130c7838f012536371a113c26b23620992053d44f01de03b40128d991b2e085c0538f010c6e18fc38140a781de03b4012821701d63bbc05282e5044e3b44a4780a7030a08862658f06814f365c6cc80a7044e3b4478484c300ba01ec11082d885cb526400f819f018603146cb8d9901de03b40128217014e3c24261805d01d63bbc03d80a5044208dc16cd49120ed08de0be8ef08443365c6cc819f0256049c38f86270e05029614b82371e12009405282210c5a085a110c0a504423be414e9204846f525c05240ab8d1639c2053c6350c75029614b801f004a067c77a82a905360a847848ef91dee029406180a704ca0b6485c40a79dea0a8477b82a71dfa029c1c38027003e006405282a91e1200940cf8d991b2e19dc0558f07046e14f49424237a90a) (ReplayFast.packedGroup 6 0x3b4477c80a31dea02943de800d8002001c780853b1e0e14cc7828ef924de3b4400280c51de204cc0c085d903423bec1eb83d91dfa0cf433340079df2028c77a829b0002147400387812112426c00684570406004c220400d800e1e0477c80a31dea0a6c000851d24de3b4422f8f0508ae14bc0068f06800f49bc7688005018a001c0cf813f024204ac1f2917c827f49bc7688ef901463bd4000851d000a031405780071b32365c391813f1e0e14dc2978f0508be0e14033917d1de600d431381b7217a3bfa09fc29b09820cec00280c5027d028e003819f0146513c09040a3800200140598d991b2e046c0518f010a7214fc0dd8631042d028e0958005018a49bc76880a30f0245eca4140a3800204ac77c851d000a03149378ed121123bec1e5821b281a3bcc781917b05b20692006c4c121120014062926f1da20164222800d067620e2000c007033e04a4a3e80011e02115c0d68ef9053649bc76880011e02001c0cf81290246028c00280c507ca21da0d6c007033e04a40d682451df906b60028007033e04a4091812b066203149378ed1035a3bd41538e2f294d06b6003819f289e04a2000c007033e048c72b8007033e04a409180a302560cc400280c5016a49bc7688d991b2e036c77881491df20cfc19e834106723bd477e9399053605fc30c8000829b153c2ad8c0e8153100c2274005856a02a478084c924de3b44a4687ed1dea528c0cf80050726433477b814d0c32400477f8035035a20f485090e900c614f421b41ad898a02a478084c9029a186422883f9079e3c0c784819f000a0e4c8668ef70cca088c247414d879e3c0c78480a91e0213240cf80050726433477b86650fda3bd40d68223291a0a6c003895b0f9624ec8ea824d06ea12442c5814d049100161e78f0300fe0014a4687ed1dea0a6ca5183cf1e0601fc9378ed1044602a478084c90442131430c9453068e1732002c223291a1fb477a829b24de3b44a518059000e067c43f887b000a0cc48d9907687270e4c77e44c5815211bc78043cf81523c0426280a91e0218642378f09079e3bf40548f010f525234a5187ed1dea0a6c29c840b099249bc7688d991b2e405c31393f5102a204a313c007033e04ac09083391df50f3e0548f01081613249378ed1291a1fb477a819f219a3bdc23783cf21021864252895b1dfe426c01a8781280211842e6c5331e0913162379080891318ac88c422381523c04003819f0912088c091448981523c04003819f014604a4111c53b04463c1a054c007033e131405484890a3a048c05181288a7b0cc4003819f236513163f68ef508ae49bc768948d05361314a51887708be3c147358ef0898b1fb477a8457291a0a6c9378ed12946001c0cf84890a3a04a409183310256000222bc61b08ad122626284bb09123c0a262d48d0fda3bd414d94a3027f04fc22b4489a4de3b44244845d1cb11226a4687ed1dea0a6c9378ed1294649ac22bc2b51e11103e3e3878887d70a7c86b433b83023bc20d2c21b1de61e243f8878121e6069477e833f06750e4e0bf8ef086773f7c77b858f1de10696059821b1de603140cf833b042e3f7c0d28b9b1ded0e16019837f818a019a052c29b2946001c0cf90a121d245f4052812b234d0d1e22f84611e02400477f42d38bea185a15ac4cd0d96522c77c94a31df63bc415a80b301b23b4402c82291dea0a6c1198ef306fe3c14099834705a645f435c87810f0e198487987bf04960e1477b8efd28fe378c78182371e0d0dfe06c8ed11de602cc77886cb099a001c0cf8d991b2e11fc39a837f07d60e4c78043eb8c56173491886b90cbe103c344861687270e4c30c86b90cbe17d408cc14302460484294853502310e4e0d3829b2946001c0cf820321361e048bd812b23660cf40918efd0a3a05fc053437f800e088c7198f0685a718ac7808619056a0364768948b1df2133477d82291dea0a6c77894a302660d1c8be93f5249e1e043df80a90446426c1bf8f07040e0f5c1ec833111f23bf215acefb1d46522c77c8efb1de2528c365819f00b60a6c11e82331da23bcc0d382b51e0a04cc717917b06621e043c390f321361efc1018393070a186477e8de317363c1c77b82371cf63c0a15ac29b1de2528c36584cd08fe13cc02d8007033e36646cb81430242048c16983390a523bdc31482b905690e1609983848727528c15f8efd070b05fc1ec837f8bb606821a3c46108be3bfc780862b0b990b6630c84a524910b4e03e8007033e455c0908f070662088c0c090ea857b100c9b342b58d72453c0614249900a3bba11bc181224d088e2608f0108de088a118c0db20e1084630c93f482af19e4a2a413f8c36029e418943908890296a0080050401001e05280dd004e36646cb80eb01da03bc777807b000e029c09f8f0905660afc15c82bd1df23bf477b8ef529460ddc02d823102ae3c041698f0707d63c0c84984bd210d055e003813f1e120af477a815705723bdc1598ef9057e3bf421b8efb066203ac7778377294603b41c982331de60a2c13794290b19055e003813f1e120af477a805b01d63bbc15f8efd05723bdc1bb81ad05663be4a5180a7018201ec05280dd004e1f2c874893b212a435c1268157097619841084231800e04fc78482bd1dea0ae477b81ad05663be4a5182bf1dfa03040758eef01de03b40528d991b2e))) (q (ReplayFast.packedGroup 6 0x4364a0f802aa26718e438141f183e244ca905c1db27ba180486d5205a426207640e937c8123024485c51f98d1a1d42899d2671d9e095486c4871807209cc0d4808b226621c28f6c10f244d47760718122a3b7522409151d98bda49da09ac557026942de20b90b69ff70d847fd51d183e60a528e2c75d07420fda8e1c0fb2091061e0c3877c920f1a4448351bb82963c028dcc69d26f946de1cd91eca367426c3c09400a36308cc82851a78466469611c9136a3430eac9d58fe0a33b1a4445e51898e1a46228c5c2e3226d462634e8d98a30f1cac8bec8990fea45ee2209034a2b70b0c89bc3a7013a1a6414a4147828e42aa895c1632115449e18193e4a23318cc37e8feea2171c0486c910784c2406a880c7030712290a879c21f0ee143ae33e86830572290a873c2b71ded439606083d494ef1a7c3614a67a69229dc2a48a669b3b009c8388d9d142d43463a2874d07ed34de3f38276990334dc6408cb4a12b441c6334c2b8b8a30ac2a38c1c9b8347540514b67816e24041e8480f8e1e2d9a1e7d24124ad0e4e1e783928777017426190d08307060c1dd8377101e42546e050db8e761c0c86cc50b0a1200aa208c41127652236446882c9fd33fa44ee50d5913e1de43614cf98e1a439a2a2cce11a6e33e42a28cd2a1a750249e58062a17f1a3430182570cfd42e61cc825912ad42ce3d99067069141d62a49074a1530214931493980f624e283bc0cf00b20a7c2619076a14702c405f84f2a13f0e541c54e93a0963a4c9a1509395f21524578455d99ae157469d4063806203340968062a10f01f414c90d6a10b036c2795071869a42ca835c41720d307a4124506184ae180c9e6407180e208fa829c49d015541163f78640a07b1a6c31950338c06070a36dc6db237540c675390330e51405e38882f90d513fa63598e709b9f01546e74f0988de48c2783c1d903ce00aa167c0d1059e512c0d04f05a6f62b0a781c80906f93c061d594449dff0bd48b34efd86b644fa151c2a705463d8a77dc2d505c24b1277cc29911dd3bde37a86ed0df61c049924ef581da524a5b3c71116cd3bce99f90309c6b05f471a4e259276389241ec17d10793bc61d0927e8e871cf43a14eef89764762636c0db18d904fe06d813e99630d946584ed18e725102764c0c7288d3b0e269919c9d47147ca084e078046381a4e4c72713913a660c490609cd70e6c9c44e678a06399a186c30d257d216e043885a9cbb1c3c96f4dd1819642a23a1c7431ba139663a493a6975300645d44e07802e381a4ecc73b2311273e4e789d88bff0c2c2ff44d78cfa1a0c26b92609caf014440b4e3581920672719c37122a9274e1c380b101664d6494f80e513a538be0c590cc87cf0f8c1f387508cf30ae433c8e9885a3032c16849e98eae27a2714c2c30d8d38261d58e089c4b3af40794e21a26e4d6243ec3a110f9382617c8f4e9b8f048c1ae81289b4f1d741d0909f07093666872872a9b2f03d49b94d8d86a60e12671d3c905291c6638c906899b71c1c8e24ca782964232650cd531ab61a746ac4c978d2a126421484b698db1334a5249df9cce127c06185c78b8e4c6a189c0ed062513be2c184ef0b092776341867d05721af22aac55313b915362a68c6d18be277c2aa8c9697cb014c2184b9b81c63842504d457018e434a502c261038527e61cd8163260927be7b183771ecd0d461a88e2893d30e741b183270dea1cda4adc301264d24ee345915a8f4b042c3d242d38d120b4a47cc2f91121159e0e788630fea159c30648e98a5e4d7a43ec2e907ed21ee5e288778b562f9a436cbc30b562f92422cd390b56335241fc12f1b3520f6096941290630bd48c348258eae0e7465340a3897e028a40ac3a5252d204e02992a108611fbe720844e8fdb043c08391d68fd3014c6f447df8eba462a221c4c10bb2147c21e84430ad91f661d58c0c8b6712f42ec85b28f1311743c447a1897a436a3c4ce7528191afe03f8e348d73016414d90768d5b090c9a140e981d24a52334c669108a0de231fc367212118ee18093b327cd18de33581f3049118d62df931a8c671a2c8ed46298052098c13482b92455189e30182108b9b00ec06490d48b6f0d94876453f8d1a09641cc82928a7b1a4481741f1821e07c229bc10f20a1131639c908489230e8c8fa832c88af0e748224451873a506c028903c888303d485542478e1e1c4466d8b75048e046c500424788a21c3468c864f0882344436c8c7d048e477209ac72f026a1eac45044518ac632b2222c55f1959110638686471a3110de1d181e5142d07c60f89050879f488c1e785630ad2325a1f5ca0528dd0f963a3874f07dd0f3e9118ce3244615746504393872628244f4854513f10f2e18493b687270e4c4f789de8727156c90543858eba23a21bad1c30cbd01b63ab806d25c10d1e06d900686770e8c183810720a50b662db8318856b1a74361424d8e7a442c1e842498d2e185a122c5e923c9088e17992d711323fa2110c1930ba1086e34682590d05084624e8e0e83771a742f687de835b0e8476141a581a20faa0cfc695252d04fe15986d105dd02961ce903c81470ff486c400d8d6a1af42698682800f02041cd80992711001624b80aa8003001406d8001000e3c042998f051df2028c77a829b24de3b4400280c5014a003477883470f7e04cc10840a5a4de) (q (ReplayFast.packedGroup 6 0x2da65418b691a02090c5e84b69a726090c5db85a717712d2e5b48b4aa643179437f93210c192a4e1648a92a95351447a7542ba30620bc44f8b590ac61cba587c36523ea50aa111c223161d039e0b191bd270200940739304a8cf2d4c5568a3328ce2c6aa53cb770b562d3aa52c0f72051528e1d0923ea0531ffc7a78337034e0a9c10187cb0ec617bc27e86e2a03f0d948144b9ba8f20d7c80f902303d62e6aa50ccd1178a307c8ff8a72a93f278c17989590e2227cc95a91eb0e5a00f444c88970ffe50cc64d80f71e9e0cdc0d382a704061f2c3b185ef09fa2242893d12707b5526e5be85ab16a950aea158025261952660bc839b1d31525e2dd947ca92b0d7c6d354918326429aa47c95d1d2a253aa46c1612119115e0f5810d08ad41d6076870293ef41d464f856313ed088e5c38cbf1422088c6755485a90a156c2b4899496bb52345ae8b4ca91b156c2a78b48a91715ec81454899566156c5564af58ab6152457a5487873e0b7c97e5255997e152467550d38e1e1c445b246bb899a1aea66ed24b24aa056c12880c29643446c9608b2096bb15245ae4abf8b2e434a3f5c165157e168438087ea957f05942d14a29962a2b2455f8a2923fe2aba5b5cb6b169d0da666e836898931c3462454859332158c5a654839986158c509547f9996158c50c4d2f9996156c697547396f2156c5a85445a3fe2f9a672d4451711280ea398a02835b1a3c38381ac997332e42d58ce4a5cb4b9452c5469a8de07ac0ed946896f72dec2d58b52a8fb171c57781208f4b0d943d24b9b81d22e6aa3cc701060e3842a3acb810ab62d62a37c3a51c7a0cbc08791f4a8d30e948f691f50651351639386912762194c3ec4c498e1e1c445b04bed83d244da54ecd45170e2a745f694411891515e0f685b6a8ab06342e84c3fa7c20f5254ac0f31a6230fc5be8a9528822f8aa27c4b10e863fcaa25c5530abe3262a23c3cd0a623eb2a22cc4b1a922a845f894418486432aa1ccab513362d3c07d92aea2a30bcc3888441208d2bee38882f322a1216e57d885b0fed4bfe1b287090e7a0c0c3d6935d03b607ac08291d725fd50de2b5855f13c12dae2d48b6aa76b038ca3d4a83a76a2a0a7f9c75d1fe550d686c859ca85307b450b4cb5978216a45eb4a07940e32d42b489e6a3a307bc0ee802a99031a5c8e845658aca3202817c3a5205d507e8f69070a2131c1c39c85f5221132e665c854f194505360a68c210a92304a4adcedd1e4a04b47a241e383c617dc4ad44ed89da137c06153f9a7f251a464c49f393e6326c2ab89e293e7158c2a489f29407280c2ad89e0a80f34bc2d58cca960b2c142d58ae8a72b30f42d58c1694eb0e541de8a748b8f140c2e3530ba80e1a02657c0b127290da61b48cae98df0f1c1e480c2867b0c0419e930b02453186637854918c12f462d485ab17a1504e60f85ab18852c0e26487ee95cf2b9c58154118326030a584caed0b562c229ffcc1b0b5630fa9fcc5570a9227829fac3a9236d2b9e2d58ae6a5770ef41a992baa7cb029407193e4a7cf0c349a353e5a7ba506a9efc35f26ba0c0c80f81db03d61c2439e87ed25ff03a497f53a98a0a48da9ccc36b1b4d4bf61b593b6a24f0ea48934ded9bda4b546448b470e224bf456f82f328c6298496686a9038a0b7c8968c8f25f2146463452fda5aa1c246448ded18d216ac642875d1d7946ee0f291369bdb2d1c96a8c89273222643fa8c6923762b7ca3190350b52298407a8ded18f946ee6348e0707360c0c2d48c7d02c6449c0f887f7211646ec0c993910621456e0e2915a83e3058c1cd8303224e07c40c9908aa5ab1f64649519d890e39423eccb470fb22ecc6448c69233a4bf293bc3a70c7946763ac919d15be1c448e189db0b5231f493b93a918ed49de2a493ff25aa49da8e1c563238546763ac85a918fa1cec8ce53cb8eba4fb23ecc7d919254ede3ae83f68fb31f645d98c89168e2b7c38882f90d52518c93bc0f5215629823ecc7d9192546ee1d29277139d1f6662087d90a8646ec9db878b02160d8422b8235029146ee3ec8bb32376310293bc10b02e546ee5a38c69181a37642a4939918ee2264846880923751f665d98c410fb232241d287090e762d1c63487110e5222642d58c850eba2f5493b8c8e8fb32ecc3ec8c91168e303417c8fe71132228c404881f06f20f6c12082c3059245b453053b78a86369c8fd83610b76273a9d9c4a902f1369e89e8da723f54eae74c8172a74f07948d253998e561c445a352bf8d621acc06147d9a57e2ca495f87d9172d4afe5d983ab168d39c695f8e7098e744d41344a5d9c123f8452e824318e54e262ca8e8ea1bb066486e4015802a12329bdc2431d1d1ed616a87b4a6e70bd49ce5367839e20c2441c2430d3a4d0c441937ca6af4d5c58a524f874e493a9a4d35b02e5411637e870120894c9e0c584b311c14c0e0c5817282cf0ba40b352e1838a462a75ecebd127613ea95fc7a90c81131638483a509894a7e0e2891496df179c3898b6ea52b0f6c93fc241058645b293bc5e9106649be28788f8a4cf071493952638bf64f7a930c3a1284934de69b8914a4af07142db524f8d320274149524984863f7269bcd3710d548ce8098fef093a1a1c1c3868109da3802918c2592606086a913d227070e404a245c4d90915489e345849d04221a042fd8de2a447) (ReplayFast.packedGroup 6 0x7ee2f68cf90d3a4624120861f05860a2c0fd94309ff72e1c5c18b8517362d7a6f6c7271bd93bd648093de8fb31c9c3ec4d9d8e762f5267ac3a51b390b9637e82e487330e6491843838706439a1abc3431de901b61ab806c99c31cf49424cd980b24302047c02f011d1afe02e86be8d73033c35c463b8e1218ea0d1c0cd034506160c2942693e71bf499e49df8a06277a3c4c0350f1116ce0c085b288270344a4042e588260b922a5c9f30a953146067918085530aa49354637a2ca18da608d33f26952e6e38991d883ef07dca374a9d84f6191c8a88a9c971f306496b89c4953b1cbc44c887310c62c544988b1094ef46845f54a578e5e225c3ff9463152a295a51ec72f13e322644398863126317a48c1891510ff105c173c1c50da503de5c294631479002e30c800b038e0bcc451881f112e1ffc44f877911321f8407b82e714261a8601e87ff05e650cca5242e7a0b6253a07bc9f1126233ac53b902726fa484c350819510fe0cda005c97914f200f444b87ff05e650cc44c887301ee40a419b800b05ce46a491281d68da7493c3698e5e952b0c4451e8a7b1c12293a20cc4190bd6182a4d3cb15134e410c8f581c5170a2e3c1888a89a53244da4d3d2ab16291d663ac930e8acb50bc09283072045155e2ab85490ac6269a2abc9a50aae2ed213dc27b03ca15944fbd1a50f5924ae34c8095235d1e9616190de8acb09ec0f291a50aab079484883050aa9115e14a845705251556927913708af0b54135427b8c8e192413d432b885a015e04c805684f70cac1a7832b125609ec87f8ffa84f70cac49594a3065624ac2aa85b7038a042c1ce80f3227a115c587802706ca1c9c3d28ded04f61c9c2b2492b8656155449590d313ee1ca444c886310124e2c54e83a5021616dc0e28173122a052c5c78bf91e0231424fbd25519aa434c2a4851325f233d24a4c0f319c22a52495c32b0aaa1c9c97f8cd90c9e37b466a855f261a2a72195c5550e4e27dc390830104260d341a4818f06560e74a0d83c3067a2ea4327929f0b1244ec49585ab12910cae4fb83010e420d341098349031e3044327832a93ef15543938a89173627da69cc22f23892e6e66a85ab1a725254327858493ef27dc5cd83111a952e6e66c89f717261ca444b87ff1735393e2f492f90a1e1b8a5cdcc5719f638245fe4a898e4e2a241af913d27be2e6c1c290a723892e6e89e835f0e3e51a4014864f089616245cd4a898aaa1c9c54480f30c9e15dc6f68e4f06224e82544ccd922ea33542d492e3292e2a22986d45b1aad4b8e2b1851314364be45085175940e2a5268dc04120512f5e0798a95952a16ac60d8b55199a29bca208bc09513346c61a8b7117ae51045444e4f8abe15ac4f345558aaa0d3c7274b6781722d9a695cd2b18ee15246344e4f8aaa193c727513ba836076c22880a501d211441808721069a084c1a493e523ae112c8ba944d25590cae1808721069a084c1a4818f049a1c2408e93d1065624041cb930c86570c04390834d04260d240c7824d227636841e8832b01721652727c3010e420d341098349031e1c24727839d283611441e1833d175248dc976929fa27a0c7291bc73b11da140c91b4e4f86021c841a682130692063c1268e4f12020e5c3d685950679393e1808721069a084c1a4818f049a44ec6d083d101720cac608859586021c2408e93d127b90cae1a6832b27d208fa2aac64f0e4e37b42ca8e4f0aa94676085923e9c9f203c9c58e4f073a34ac3948899113e218c3bc919d1c524bf28cecbb92632413e94f85b69c9f203c6958ce51c9e2d64a2d8b909a57154c2af8ca28aab16543278d2b209e1c9c6f685550b0a5254988504f8e4e37b42c28555292a413a695c5950c9e1c9c6f692e301e6413c1ce835f17724c644079383038a50bc1974bb99a56330a2cac64f0e4e37b45dc8595295a50ac97f8ce52692393c8ce8b90a95b157c9a4542ba5fe3fea9a4d2ff178a33445398b590486444460f8ffb873a4bf47fd90a7831e429a2cacbb90c9e1c9c6f6859512024f7c4f69311a6220c445c453118622449e38887291146207c8938aa08b2b27b4827835f0b2a2d645c88b89233b2c9c52085a904862dd48ce907a8b2b1c44394889910c620244398ca70b2a33442d491c5070a347c2e390a68b2b46145e28a7305f2090c747837d090e16547288cac994f330c5508bf11a9216a412182f91a22329c1be504f99ca393c5ac8b9113421074a154e4f8e221ca444c88a31c9e207c5538bfb18a9393e4048863230a52824f6c55f13d92ee63278bb906ca4bfc88283a5209e042c2db8307228607149ee827b84f6126473282351c9d2ee638f864f0e4e16245dc835f227a51a4014844b17352ee607983a50c9e1c9c2c4878b0e3e37b48378bb90a064c441829479089647b443c91f4a6231cec1d2906f0e121c0c3f6934898230e9419e4bd383d6014c1974bb996d22d2c54187110e5222644518863101221cc40f8bd3262e46146088b99134a4eec5dc4bd3a82e432c5e952ff92024bfa13dcb6902f22d2c54180890e2209ec988872897a72f742d38bd2a9574c341cb83d0a947042ca515127874a330c62585a90592449c6885393901e1ca49c4c89f1a031de47f14bfb85922fec1ed4c1185f247fc121837d271230425e8cb4d132a2cac9dd8a32976f29545238e0914c5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c44122864703d207ec17ed49f15d10bee39385852182279a122c727002a0dcc7f3889910e6218c4988100826f00540cb86530e4e0dcc0808fe7112e1ffc44c887310121c4417384fb176e47fca318abc82031c9c2c290c113c1005632d82fb032e091413d810105fa195c6248729113e1de40d58015026d06ae5b28b61237228d209bcb87147646e45c1401598921ca42d4889f0ef2210c44c8873112e11649c185e910663a5420d841f0622393c0d58519026e00549c98b8a802b10ec8dc88eb164a090c17f80150cd904de39488a3103e25b451f8a2f204e0bfc66c813685fb091432d827b18921ca444c88730202079432b924f05ce09045c39343170504de45087ab026d0bee0cb824504f604045a88c490e52227c3bc865b16aa46e47ef8a32848b04040cb872f11322124439865b048a265c5578b4916ca03ec2d486db208e477c8248b5b0dbe1b8417881c5163a146c9fe841707521b4c9988776848b1c3c080824513060bec32b899a85f71cbc44c887305ce518c4b642458cae0914387865b032e040417d82fd170e28ec19bc2c921bd0bf627d82fd14464e4c55b42fda386518c51742fb8e5e226443985ab05ce138c5bb42e7a70617a443f8832848b1c3c0808aad03fa195c5a741fd8e5e226443993830bd220cca3181c5082e1b4c5194101820227ec0cb8fe7113e1de408081fd04f6196c09a86571fce227c3bc824519d6339c7ef8c70848b3f9c44f8779113221cc40488970e224e0c2f48833038a105c369831114fa393c17c8bc92372292209acc9f193646e467c9189026a298a0ffc2f91c9d07f60808fe711321fd438881fd278607fc32b8af683ff21cc40493830bd220cc0e284170da60c4451441fd82023f9c44c88730fea2b8496081fd0cae32620fec1c50e2217a44199463082e1b4c5314101832e3f9c44f8779048a09ec080865b030e13dc32b8fe7113221cc38881fd141a4e0c2f4883311f2105c4d782e709f507f61d28fe7113e1de444c87110bda488447c82f103fa28444d691b919f246244bc8241058607948b09387072107f62f68fe7113e1de444c88730e224e0c419841705ce0c444d991b912dd061e4f189e7237233e48c48973026b090416185b08203196c080824508b2195c0cb8fe7112e213c8a284f70ffe382413d88990e2204d44ac81fd03fe2fa40c382fd05f60cdc07a91b126b90cde27b8fe711421eac44c88490e22146c09b8035214d061e3888fe7112e213c29184c10ffe227c3bc88991e9e224419b8187076217bc2f8888928760b3436241ff89ee3f9c44c87110bd220cc20f88910a320bf417d90a683fb21cc5fa8d3f270617a4419887f062104d638881971fce227c421889910e607fc4db948f1a961c447f38897109e13dc2919145098222843d58833083e146409a4101832e091413d84590cb6195c7f3889f0ef2225c3ff8e09076604040fe43b387460e5c5238bc123722ef20fecfe7112e1ffc70488990e2207f44ac8bbd19760c0c9c185e9106607144488041065a0bf417d80f5214d07f63888fe7112e213c2918525098222843d5889f108607fc4db9221125232fc178938310660714020832d01ea04d2080c3151fce225c3ff87110dc213fca19810112b232ec9c18d1b106504064db8cbf0e223f9c44b87ff0dc20cdc0fe889f108610ec7a783b1286613f427f88a10f562264439938310663a5402081350ed6027c0804245876613dc32d861d0c9e195c30f8fe7113e1de415a898d048a283230fca15268a263a30ec72706e6065c23f8a9b285a08ec6aa43b38c9e065c7f3889f1086226443987f50e22196c35089e313ce261c2f681ff0d3a45c48c482f3258240d48f2861f0c3a0b340d3803d09fe1afc1d9877c8d433f9c3888cd5136e25643508ae8936f40bc7f34197a6661ca444c8863178e065c5958b29230a2cc43238b29165a4ccc394889f10862ccc5cd86531669065e39393330e5222645e3858510c6065c13d83730c8e37b486089b9230a27020cbd3330e5222645e3889f0ef2218c0cb8c03181e30948c28c230ca630a20cbd3330e522f1c44b884f032e26e44e189b7130b10e48a24197a6661ca444b8899178e065c393858511421eac427889f108621248608233130a300427b9145172e301c1d28ecd01ea0cb418381249d9b3b3428d4b97a6661ca444c85ed087223e45cb8c45a85e4142600cc1718362e6c60049858ca61ca444b884f1132218c60f9145130a301c8c28c44930b10e460641978e4e16141b990c11372270c4c284f7032d4306a1e8a9a978f193c5e34c29856a30a25e3c4e3178d40be44f8779056916c60f285b0978f196c9ca93330e52227c3bc82b527fd2a6ea17895a94f31c2481749f193e21ca253bca7923fe2f1a352ca771535065e2f69244826b04d409b8195032e45ba21dc5ed0d4a10ec30e41ff8bda1a9c0ff50a78e5222843d58897109e04d42928137032e0fec66c505b83f62d0a5e6cb5f28c628d25d8c87f23052b7620b86d294bb225c3ff889910122972522ca4523722ec2512ca2523722b7253eca7d23fe2f32638ca79237233aa56dd023062241440f68d3c93ab256456d89d50d4231c27efccf924fe4622350c8990fea225c96086a120692fa66738e0917d10a3614682951fbe50c2814d17b1629408e6778e0917e526264c78b9b1311) (ReplayFast.packedGroup 6 0x107e388872911321fd420f42b58876140417e87110bd20c442908fe71066226444f87790a4609ec28788f9056a2ff48dc8bf6856b293415a8a508a473f9c44c871110660e4418885e90a1e23e4561452188760c442f482fd0e221ca441988990a1e23e45d1450d85f22aea280c43b0a1a1404290932919c914860798ce48a030bf421d85008a1b10ec17e87110e5222643fa841f0a031c44394889910c64614188865b0fb110ee0cb843b04f614046a58fdf1a85140609b843a89f31c9c32f443b832e3f9c44c87f505fa107e58893c314250e467f388970e220e42093c3730cb6049a1c8c2f31c9d0bf666182fd1fce22644048390883729ac8ff8bbc85fb065c66142fb95ba460a0fed2c303f9091660a8a5525862b1a111c97923fe26b20fec0411d2a17a438882f3206a072c8f2943307fe03843b7876b0fb614042c885930ade3a3c78082a52271065e38889f0824f0b8c349828c802b44dc11c8244801700540058b90802b002c67b8197002a049c13d8c4900161ca444b884f19a207f450e84f703da312439488a10f56225c42787ff1132212470491450cae088c21c8ecd01ea2b6a111cc45175d07f613d8c4d228a10e432b8c08832f002c00a81270d2e1c9c32b8585143a430411c82fa824f005413d8c4900161ca4451881f112e1ffc44c8127032e07f417e82230e4e312439488991146207c17e8897109e1ffc8a2841b062234f421c8c8688374b5421c902285fb20246778a7b19d2179c90191a106222f2a111c00b002a09ec6248729112e1ffc093819703fa196c6a48c490e52225c3ff8e09113e1de454a83111fc62fe20fec729113231346138c470bce13dc47c8311173d065e65e8c19193a38241888bbe824f00540f28127249d00560058b15002a065c0fe8b53133a2d8c07d870f09ee447c82390490ef61a541788b23082e0e6c0b18df5260907f60058b15032e005439383730e220bcc3948899113e1fd45c7877903fa194c11193c314363f8c4bd42238e4e161486089e483fb195c00a41978016065c5c840f78f86075a00ac00b162a005407b8b150e221ca444c87f514ae06ae65e93c3141d00560058b15002a065c5a9899d01f6269a0cbc00b02031cbc44c87f5205100560058b150cb6192462487291132212400a8b53168226745b18b8501f613dc20e851a802b1c9c1b9865b0c921a4c171800b162a0bcc94681c5083d002e0cb80150016040413d8c490e52227c3bc822305fa194c0d581fc85fb088c17e8100883309043e94223820209ec6248729112e213c44f88431132218c0058727002a16141118137030e10648c28b5f170613dc29085ad23fa529a20ccc490e52225c427889f1086226443188e311ca2d245a78b5114664e0c2f484191cba10e40e881c90d4e188410087cb0ec613fc2924223989237b47fd945b03f904060058727002a065c1b9872f113e1de408086470ca607f411181ab8356106c21d872f113e210c5cd8b8c88771cbc44b884f130a2e2a20dcb3f146246e45a142238c8e312432986070e5e227c42181e90d2e088c5b281fb16c1088e397889f1086312411187270b0a3d4c136841b083f0e9c146441b8476089476e8f6f0066069c0eb87c12136081490085ed0d4e3972111d05b167d07f659c8b4916a214345aa4101832e1cbc44c886300160054080813503fa37b48c2822316be28ec387833683fb002c08081350e5e22643fa88630e4e00542c283731d02061c8c284f92871061e3ec8311167904d65568b4f28c628ca080c72f113221cc4318727002a16141b9800b1bda04048c28ab513362d7c07d92d70e1e477c79286df038a204c369410196922ab45a7870f03f9002e00a81971fce227c0808135001609ec0c381ed0836107c21d8cfb19e61de48dc8a8088773f9c44b884f113221244c2852308762fda291cfe7112e1ffc704443b89ee240429b905101ea041c28d866b216d107e3848fe7113e1de43938a5d083e1cf448083030a6e414407a81070cd61a5430b8725082e1c0c27a877a883f29145d6441b8016061c17ec2fd03da469217ec1ed048b1eb42aa4187801609ec09a8727002a197a005c727002a16140cb800b0c8e04d40808187048a0bf4393837316263f9c44f88432182262217ecfe711321fd41799035278614448f18a18848b3f9c44f877911321fd438889d50bda28948f285112069061ea1790aa80171c9c00a8197026a04047f388990fea1c4432f8ded28b6061c58892c1001640d20c3c135002a1c9c54e865e826b194c0c3813504f61c2408081971fce225c42787ff1132202438880150d2235149d8945b17d2261453b4187826e04d608087110e4e00542c283731d02194c09a869127624b54a2d9446826b1c9c00a858506e63a0474183a71b5504060cb8fe7112e1ffc44f87790e221c9c00a8585020209ec1228135030e430470482330472197c17e83b3188a2ef21d9c3b119a90bf634b82fb8fa6049e0928127216a50b40768025017a089a122c101048a09ec38481971fce225c42787ff1132202438880150d2235149d88bb723fe2ef45da8439233e52a2122c101026f07948c54101802a065c3938373026e0bec7f3889f0ef222644048711048a040432382fd076317b48dc869d14b64b7c531410182020e4618894a0848b00543938373026e0bec7f3889f1086)) (q (ReplayFast.packedGroup 6 0x40d401e90ab01e60bf45cc8dbb1d4e0ed406f80ff0b4e0b1e16387a28b27195c0a84591a8ae002a0a8c1510e220534394889910e6218c6098c21187613dc2f49183122a23e420b81c5173a1b4c18841518e220534005859102a250522c8d4170aaf1c44394889910e61fd417385ab0489149607a810b23d616ac56341518e522264431904e8017054450e800b0ac6054466843ff962a03d48f74151801605441ff89950abe264c271948487ff002c2b1815116b1088e62d8ab882a305441ff87110016149439588991012155c2c8822313d6157c4c091ff0b52195c4d1857713a1088e00583ff02a214942c885570e221cac44c880910c6164c28985a9230627f42bb82228b270ffc0a885250e221cac44c880912e627848ff84fb13491646388872b11322024393897701e647fc4d545578016155c2c893f88aaf002c29287110e56226440483ff0e4e29fc8ff85568a4b272c0a8c00b0ac615ac634865700160ffc2b181510a4a2f1427d8cc28aaf13ec2ab45918e4e195c4e745559372156c4df453d8e221cac44c87f5206a182444b87ff05e650cc07043ff801614f41ff89eb0cae157c4ed43ff8a7a0ffc509453d801615ac2b1853d0cae31a229ec00b0ac6330c1ffc7110a19038601e872b113221cc2f48e9525f2072c44880e107fe36146cd4537930e156c4c5450d8e562264439850c8a4b1c4439588970ffe0be4290c3ab066914362f492f910fe3fb215ac711230d0a36179850c82a3002c2b18c1e826f293c5fd8bf8824f112c080c5891c2100567149136801704045c881010016049c13d813702a2005451b8899113e21cc3bc8b59051a2e4c5938a410d5a2e32146c577056a4b3c2d48b71051a4df200ac12703ca005220fcb5526862d4215ac521165505460808127026e2d642d483a50e12458c29e4137824e09ec0808137083e0544397889f11461de440f82b50b5628e45be91b916f1107e0808127074a002c0f2833b9696027434c91951256171c4ba4137820204dc0798151067616ac5c0433b932a2d348cf8eba826f04dc093c1010016049c20f8ab916b22c9c19d89a0883f15dc5438b58851b2dc434e8b6c824f0404093828d01e61cbc451881f056a16ac4cc8b1f15660cee07d9152856b2f445aa428d8ca6002c08081270e5e226443182b50cb61fd409a8187230a0a3215ac1270202194c0fdc72f1132218ca538135122a06ae2d592e8824f1c9c1b981010e5e227c4218127035607a43238657172649d40fd8b8c835706ac00581010e5e22643fa8a3d051b2d3c55a899b01f64abc2bb8b6a835704040d5872f11320e9c136872706e60ad430381e90d2e191c32b828d0b120b0c7a9823b044a3b747b78033034e075c3e0909b040a48e43868776856b21cc4318931294d049e2748653074e049ca5341ab82022cda0a8cb2f0b562caa093c5e90e4e049c901410183560ad40a887110e52228c40f800b02020cec6688d57083e2fec553441f8aee2b6219dc7110e52228c40f80f3083e0cec50d8bf921ba34c220fc9e514da33349dd8cb286770cec1d585ab15260f6a19dca4f13624eec5f041018202079400583a703560ad40a887110e52228c40f889910120cec6688699226e4ae416190df083d10ee8e78d4e883f2fe42bb92ee867707941d387110e52228c40f889910121a6489b92b905860cec4d8936f17c10cee0f289f682030ad408041ab856a31520a8c65300160ad438887291132202419d81ab083e4c640a88cbd26522fac780814b211a4bca0a8c3a50e120c4429e83cd200a054220fc1ab04f60ad4626833b1832194c38887291132218c62383110bce473c9378b9e83570cec38882b50e52228c40f889910121fd458a82f30632107c21d92c3234206ac383868f276226c49e18bbe887725ec9e18a6c883f2c544e293c318310cee17191bb074e1c4415a872911321fd43938b152582049e0e28649024d0ad615a8711001610ec3948899113e202443987790676107c13d85250aaa14dc2d585a90ade16442bb8e51211a121c0a591711e022fda2c8ca8d237234622b7c0f3288a2a622aac00b056a10ec19d841f04f6149466a8bd70aaa2ff4a208aa88aab15dc98e452583da0e9438887291146207c44c88090d2e244495c852513ee3f7c5fb452599aa16a45fe81f11a45107e19d843b056a107c32387110e52227c3bc88990fea149429b8555162646e4516455585e640d49e185112442286229bca732372332a292cb17206a33549e185110c3d107e39383730e2210ec394889f108622643fa82b503d2191c32b917b0e222c5c0fd8b12867710ec15a800b083e09ec19d9413183e148462b8c4f25ca3a4a290c57718d50cee0f683a50e221ca444c88730e4e1a5c4888521183e0cec11c906d085207da19dc33b0d2e0e9464087d3012e090431b84ab0b52394461a93431861148634b89110cae07b41d2875f0b12148483681f7064e100c37a94788a430e9411e879f19b5107e21d82b50016107c32387110e52226443987f5183e14842bb8e51090e14948b88c4e8a4b271c56891c31741148e35a8fc0883f1c4439488990fea107c60f45218b522b2c9e189bc883f16ac20f8acc8a03191c60b443b8ca60ad220fd3c3137d0bf65cc824314a90ad621d850105fa1c4415a872911322024625841f1542352c8ff912717e1) (q (ReplayFast.packedGroup 6 0x1cac451881f0ca604dc8de884a821b1c4439588990fea4b04451881f10124684086428d851a1c440a8872b11322024070800b02160e940b9814b1e020b9c9c58bea85cf0544388872b11322024146800b02160e940b9814b1e02218c08280e109f609ec2db93f717e50a360a8810501c22c5414682f30e221aa407a91bd09f6342a146c6090e221cac451881f1132202435287110e56225c3ff82f328c61484527415181c23152086c7110e56228c40f88991012182417986a9007a0eac7f08ef907b504160708711001632c41ff90aa81c3002c146945702a20b9c0058571020a043438880e10e56226440487f507623964292854f211a05e40a580f51e0240d456143b187624c742d4841b15190ec666a841b14e50b9e08280e10e221cac44c8809076a0b9a146c15100160ec408583a527160a340bc84918a4a4eaa146c00b01c21c443958899020a0ec49c58809051a0ed62d5856e8763002c0a881050e22038439588971132202409583b1076a12446538e4f05e62d12248c0e1020a04341da85a9001605442a784fb150a106c68643b581c2043408287110e56226440484ff09f652821d8c7110e56226440480f3076a0b9e079828c820b0b9c1d3800b020a1c4439588990fea45ec04e815105ce1c1c34c83a7021a124439d85c7232a140c4768c9709ca523485583b10e3e13ac72b897489cb0e9c39d8cdb0e4e1d7a248c7110e5622643fa917b25ed0b9e0058cb10e221cac44c87f522f61434588410d8ca604320f9c08501020a4a086c4e5074a002c08584e901c204340f987110e56226440482e70a0216ac24845018e221cac44b889910c624540e2832d05e2393a272c00b01c204340f984e90e221cac44c880902560b9c1dac5ab076a12465ee91ff151d0ed63888c5d07690b9e08681f3051b1c443958899101252820f9c4e901e5043600587110e5622643fa84e922f614346588ae681c304342c880e0821b03840a8800b02160e9408681790a4a4e2c9d5410d80160384388872b1132218c8279416820b45940f9810d020a18dc2148b0e83e707cc34c832d051a1bfc9b5428d83e6459419684910dfe497a070c0e10e221cac44c8c1f0fea2b4c81a85150a22479432393d281c303845698a5928c6312a070c15101c202741d3817901ea1c4460f8c6b0aee0a343548ad281c31c9c27280e105ce30bc1d3873b0ebe336a173cc1b1fbe1402070c0e10e22307c625945b09c637b2070c00b0e2204ac395889910e603849688c5d05cd038656382f30e221cac44b87ff286622643fa8ac7182a304c35492c101c2155a2a7c50310b5139632984e48a7b30bc94e44e589ca1c4427480f30e560a3444b94171c9e307a272c6530e2213a43958899282e21cc39382e709ca302a292c4a91ca113f618187f682a3002c0a8810b074a48fa17ed2f5194a33fa0a8c2fd02a2424a1d9c3b30abe154c57043b395ae152456a4197974a154c5da41518e22054439588990fea40d417e819709fa45ec29284e30a2a0eca292c7270cae4a1a1d9c3b30836275a1d9cc9f0aa6319217ec1970e220544395889f0ef20bf432983b3162e3f8c51643b3832e0bf4329864707632c5c7ef8b1285fb065c303871102a21cac44c87f505e640d427e82fd01f214442d491e5244217bc2f886470e221cac44c87f5206a03d4304803d112e1ffc179943312b21dbc3e381d72882106c68a91bd17e90bf627e82fd09c6065c323871102a21cac44c87f522f6227c3bc83b30762106c53543b38e56227c3bc83b3198d106e388833685fb13f40cb815105fa106c079852488372c247ef864716090bf60cb84fd0e220544395889910121fd48bd80f312920bf4323841b0b562a44a208bde85fb1c4439588990fea40d444f8779112e17b48dc92450a220bf2292c3912882289c2d58a2a89fb194c0cb42fd948e1c4439582f3112e1ffc29041978016065c17e909286d32bd4570854f15c90bf6095853d03fb0da4271944b18c1065e0fe8b1103fa1c4439588991012225c0cb8311294207fe0ff8ac283fb002c38881510e5622643fa903501ea04ac0fe889f0ef21f8427e917b09fe16a428891e519ca0e6c8de81791a1a0bf454244ff8e221cac44f877914d23f8c65f44fd80161c440a8872b11321fd481a80f5025607f4179917b198616a4288922119ca46f43248d08876b07f4388872b113221cc44b82e709f60e4417c94411c9e289a1c8cabd0b562b020fec711270620cc020872b113221cc74a85e9112e1ffc40487f505e640d40e591e5072250cc0fe84fd09fe362217ec08926fa0b243318278848b21cc369415180160914a2b8151048a0bf438886570b8a1ca444c87f5076a149414685932442191c62745938a2213dc81a8ac88a4b46f463543b58e221ca444b884f11321fd407a903515922b144c28647159d0bf6607871109c6194c2e28729113e210c3238c00848b0544122871109c61714394889910c637b48c28c4a848b05440058711076a09141d28173029614948558c150b8a0c443948b9905fa226417c8f028a4b15ec80f42458016054427185c50e220ed4855872911321fd412243b58e2203d408591ef158d05460a681510b260ed46098c210e221ca46028897109e26143238c3c876b054400585ab029a1c4439488990a4a20243fa812b076a515c56343b5a582) (ReplayFast.packedGroup 6 0x3a6074810707820482074c1fb051a44f40ed91ed0202111c2d8835f01d227cc22384990c3d03a639d81eb227a076c07491ed06460e741af87090932239c2ce81690a5a0fdc49f8747096d0b7634e8d4283f7040432e8d0502020b7414681ed03ca44f40ed91ed088e0d7c4f98357038a07ec2f8841e85bb040416e85731a09188668785a919810b760808543051a079489e81db23da0d5c0f681fb146e226443182dd0de2150c20fc447083e187e2139314883f28dc44c8873090e107a16ec28d03b607ac89e80e90b620c8c0f68d67073a0d7c38483ef0e7e0b7438141fb851a07ac89e81db020e18e41ab85b103ca0d7c1f681fb0f9a364486344d189a2167a30ec5551f7d15762ae8a208be3280c96c83ea8bdf354484e8d4a8b8b280c84e83ea8b6308bc14643c182b60f0492545659a42334a2aacd3b1a4a16bc67e406f80de1f4220fc2fd16d23a3c98b428d86be0a34a0d8564851b0d7ca0d8101051a457a1abc64f02010c9e8bc8a6e851b1bd423f846f28f108b693a872a820308b4080839d06be107a116c35f04590a2e14582950d1a4c92116c101045a08d4a0d422d820208b411a90ec845b44f4a34801d004e2994080822d073a468c03a80b301620ba41fb83ed0e8e0d5c1ea817503ca03cc77a816313a618e4006410186be0404146838507860f1494f428d82020d7ca0d8327045e1cfc1ce828c864f241c08094211fae0c9a197c68b00190c9e0808451060208b41af80a5020e506c2aa811485bb4c8417e410186be08b41ce81011b4e47142b883270b620b72193c10106be0e143848ff3264e0d7c08091c5070a0ac494f410186be040437d87c5073a07dc2aa832683ef16242c84101a27a0d7c08081f7073a07b41ff4127804e1c7c0934101920e0e741af81010652043c083832f227a08b41b081158e12197c9d4946882030cbc89e835f045a0e741818101021643b42ab83f7243e14bc026817323ea045424c8e6482030c1c37a8701065e44f41af822d28d20d84080432f845e0bac1af8e3d073a08b489e90ed28de0cbc08385c51ace20922e2c6f50e020406080844b0cbd16de318823e8b6312a42c9d35b02e90cee39c873d27961e6c19d90f68b231e2c3cf44c5898a03ca293c6250a4d15de2fa868909ad15be39c85fb25064ea4015436392e20b9e538856112fd08b6173822d021649c2116c35f05ce0e74052832f065208b4183949307d90d5ea0d87ad07a90b9e1ab856f0eae0b9c1b185811a720d8c1c291c528361eb471e86fb102a4564259890a8adf0d5c2bf875d05ce16121abc35713d21556117836086af15bc532835f1b4e155430a84291bba51ba0e1c709020e043c19087ef06ae030413381c28adf15541af8695073a07b483645558aaa155e08593708aab299432f835f076215922a7cb570b562dfa292d0a3004e1264254880502e90b9e08582e68a4746a4101829b1f4d144e9af92bc8a1b18b411f43b184260ec2280c24319f1103e2079038801b003433f44ff8572098a272c67f0d02021c31c4361873a0d8c3ab83f685cf0d841ce82e707e112467a58f0b04e63d8a20fc23b276d0ffe34a842920d90ed6264908487630e74180872106920f1419e43579c8240443f7433b857e30fa173c35706510b1e91e8c90851b43f41f74223834e33c490641fb818241620d5c19321ca08820c3cca10a4504de52585a9148d04d668885a919850436410848c820b12640b0802a81c315542b485631825002e00580e11721002e08286470016038409a92750e56227c3bc8186801704143238137001604341d390ab0212040c83780e10ae207ec09a8105025606aa0fdc657020906ae335809d04da49d4395889910e641a4214802b03c2493c89b8241047208ec20f90f90abe2d1a086c10d0b220412086c10501c2002c0868135101e1cac44f877901c2061e59b8b931fc6290209ac6530209043604e90ab074e05d407a8103021241bc335880f0e5622643fa8b590b5204345578b5b2246058c58e410d8a9213dc835877a820b04dc070800b020a043409a8b6b1ca2042c1d293b2826b002c09b8105021a042c1d28179196213ec248410d81c22e240868105820a03845c441058016038409b8105030e04d42d48b7509f615c472c852502f2138c07a87d9083a088a0c3d0ab01ea2d64111841d09c62d1a082c13701c206ac082889910c6460c09a8513083a138c0c341ab901e1432086c00b021a17a492b8fec826f06ac00594570356038439381fb167604dc322865128e6526c7ef9189059228cc2d58a3883f706ac070800b0e5e22643fa828d01e60b1c17385ab03f50b9e556911b16350b1e07081ab00160a340798b4b0b161cbc44c88090fea04ac16385ab15662c7c57f91230a22191c9108b78858f28cc5958aad1636519c0e682f52246090c1bc80df058d0a365a58653074e02746ee8c97051a07d40f093bd00550a363298a89293507ee559911b163d06ae0709475001603840d594a70bd2495c90141ab81c20a340fd94a7291204d40d592cc83f70a3407081fa858f03fc1d782c6851b038414694a729122d741d392cd038a0cea146c72f113221cc43194a70bd22ec49014151838a4b3209bcb2f0ab62caa086c27b18910416395870f179a4d02070c00b051a515c146810501c22c540a88607021a0bcc38886a901ea)))) (q (q (ReplayFast.packedGroup 6 0x12cc470864127c220120e1c79706420c94384828d0c5e405429c81c28763158466b4127824e003c11983a5065a450c02b83b0824f041c087800f064203d4074836709ca1ce41d2808f06ca1c2411483c1079a049c2c283ff051a4cdc5e7919f09ee10221ffc62f1605049e1e680f50bf61ce438f92370e0613d429292ad0d360ffc99b812705190ffe4f683fe8a4b1ce42fd871f0a721c0a1ffc72f113e1de43618cd507fe4e82272cded19251026298919f0c3a0ffe20e877a87830e941af42e785ce1584669939b1839049e2f0841e811f003c11e800f06ce03a41b28239046608a438481270f1616243cf875f0e120f341d288bd083e002c99b8f751f363d5c772808f09663c62007c3a5001d042e301810a85974dd4177428d87820a3416543c19f863b8422f8fc4877f0644923432986c200aa182c02724350a36230845b1dc5045695984b6821718e41df808509c9003e00784e9001e138c146810b06061eb40ed800f03da4244384811513f2197c3aa8ebd02690456085800f0e1204543aa893a822b042c3d681ed051a197a085c10b28d20084292410b822a003c8aa810b004e142431a81288217042c007811522aa009c0924115851a045435a80e900160f341e04115801e1ce408a868b252d0456182828d001e045419487250e721c2449f91970cdd045600781150653453ca344115801e138c1828e3d03d60ca408380230e7207b408a4305851a1bfc3429469003a0c1414686ff0d0a51a400e800f07fe3b441d843ff851a1bfc342946907fe003c14684e30cbd0c160f283b0851b0c146f3828d212238f43238574860b0a348ce8304860f002c4b54305860e0494146c709051a1cf448083030f5a4d74a3481eb020e4ea2146c28d0652041c71e81eb03b6191c007915501d2193c11a830500461022182c3cd0e1215bc08a800b266e1e5a146c00f0e3e1c04146934d1ca216eca34840b252251f2146c305051a03a400791552456002c887428d8e021c7c007862b060a0a34a4b85bb25210a36146810b82164eaa146c01d00461c7c18386fb0e021c249ad812102ea02f49f0809d14860a32182c30528d2149600b840981024e92007c00f12020c0ca34909101e6102491544c582c6142425085a2895b030495344498a0a4b9a204c00f0812196448080e90c9a18b422484cd19b911266c882bf254d10260078303212203a438481270d921312093c75f1c49003e349800f024e03a432c922b00164d4a007c1272456003c20480e9079a3ebc20ac61f0b56484498c440981d2467c2d58636801f191c07481272456002c1e6864d0c9e4b5499b800f095a100c2258e5f250e15fc3148d29088e3f1420e8cce801f03a4093922b0016193499b875f079a1024202800f095e22f2204c64f0c9a17f400e80230052102498a841521b21552204c64f0a49049e07483cd024e12b4007906f28d2100c337840901d2002c20683cd0d6a1124225864d266e198a349d06f28d1198e33185548cff07b416944ad810e102ca34412781d20f34256800f024e102634886c91179049e25681270812193435a44098caa19bc5e984090cba10c2204c0290812109c30281e518da44da337c68b27b6397c2abd469096b18041b0c62906c1049e07483cd095a003c384875f083e22f400586b527c24cdc2ab84b5024e042c0bc4127895a41bca348175004e101c2138805024e198a2abc5571bce042c38086ff22861054a344557a0de51a42fe93150b06155a256c4ad0cb2021ca3480e90936002c24c8d04895b03a404394690936002c24c80270d6a4f84256864d01d20f3499b875f0cde22f2256c805095a2382337c6fb0f2e08d471e46638b3a19462d184d928a918de5f38c4307562e02316c0b3016a1af21dfc6b50c7219dc33780b9077d189615982ee8c3f335493c8cd08aab15fc94385c90aaa3f3230ed3370abe467a302c68b1c1e13fc33e45b1919e090c4814575975204922abc3931f5914b63aa8736888f3f2c7c486651f9d107e39c8bd487834cdc6508fae87630c0c8fa862905190e7605e80b105dd0d7e9ad8d6707190b2e772845d1f910a3637f836123e903a6074834f01d20404039855701d204042ba94a2843318041b041fb84c60032074c35f01d234e414640e9873a0d7c0748329060e02940fd818f024107ee1af9361051903a6080865b01d20a341af810703f60ef41e083ed0432222a110c5c90c3907ee08080e90cba0b2c1c9858306be0ec4083828d03ca076c20f87cd088e1ad429683d70102021c05d8221129608bc0fd8947126914b614680e90202107c1e283c32535111e0f281db0f9a0f0c0f5844703ca076c3e683c3065d107e1af93608597040414681db01d2107c1e1864f078a07b4302852d051a107c074810103b607ac083864f05960c8c2d84605851a107c08081db03d603a408383c30c9e0b2c0f287cd06461c2422385f18d0a0f3a2d8c39d0e1227641e79359236914b630280232535111e34583be85971ce435a822f0595107e0748723051a0c8c1af821f06910efe30084e520221af21b0c49b1c1d03a6080865b01d10d5e2b18a0a83574b64a3f40e9a27a03a41e0835f0b6204041f683bf253503a6074828d227a076c8f683570b620c8c0f5835f0e124bb439d90d907da0d840d58725232e16720fdcfa51fb23c847ed87691f21) (q (ReplayFast.packedGroup 6 0x16441e790bd2332390494784b709be047c64141bb83760e940078a17038a50a421b813501d20c349a880e9026a06ec1d2800f142e071421b9429061a076c18081990e120b9c19041bb801e0d341058199874a04d4074800f086e0d341a790712852285c0878107038a076c0cc81bb064a41bca348d0521b212642ce8b7326a90c963489071020e0e9450b834f06020d3453c821f0dde4d1a0ddcd5b18b206ec92d8d53213a21ac3f38fdd155506ee5f78d41153e06ec6a34321986e15942d48d1717b22a2c68e81bb859206ea186cbc3061a3072105c20b28c90c365388cc119a64eb46674307885e185a10ec60101e507de10e81f700e90a3610f934683db083410781fa826b04d421b800e826b04d40f6828c83ef36841a44135826a13a400781350d220c040938727069e38f432d81f70daa22f20fbc23503ed0b9e4ec92b71ca109ee364922a8417087c1054199833206aa105c1eb03b61ce418080e90e121c8c2f883490c0204745b393dc835718e4194407180e2030a0ccc0b7024504d60078301024e03a438481350e42084c13d8349031e1ce42fd8703061a0d3c9f393d10a7219043598b67295504d60078127026a082c6b8819906021c2471e81db05ce06ac501943709c631e20d5c00f026a082c18081271c7a07140d542e7838a276495b8e51140e0fac2e2886325164c620ccc135001e0c0409387090e72066448087ad03b607ac1058d710be21804a344199824e0662146c00f0602049c71e420b869e003a09ac00f0602049c074834f074a38f409a8721042609ec1a4818f067a1ce45b38594826b003c18081271c7a076c838810f020e0e94074870904162404a0f828d062227e409a428d8e4e18e420f849b0d161d7c26e89dc8417003c18081271c7a07141468199041604d2146c00f0602049c71e828d05ce0c1c8258d42860f22644398d431a962fc455086ad1a910b9e0078301024e38f40ed9071021e041c1a783070de61bc49a682e6860f0c04384920b016e23b4091428d838a0c1c146872927062264431909d1a9d0c1e0ed81c520e2043c08383010e120c1c38589c911da482a183c7291132218c30685e50d0a0b9e1b0941e8417082c146c6d92405082e39493831132218c84e8d130b5233120f8c4d913b906661d2906f0aad049e1a6800e815b16ac5ee408f97c616ac5e040579952340a007c0e9015a023c02b8127001e0d9c0cc9336815b003c047812701d20f3402b8691015a29e20ccc00b0e721a1c53c412781d2003c1b3808f024e002c99b805706ca07c469d8199048251c492d41f181d2003c1b3812700162c1a0cccbff14422e540cc88071fc1049e39c83a500ae1c246d5408f81d20e5c181800f06ca0c8202bc00f06ce03a4047800b1ab603a40078367011e002c0f8933700ae049c6508bff1ab20b9c5ca8d5305f217b434b8669047210620f8c0570cae082c48080e9011e002c0078367024e32846a98c93051a2aac0f8910e851b002c6ac937d110e443c42b84fd173633f2105c0e9001e023c005836718b1049e3238056811f003c1b381271ab6049c074808f001e015c32b83651922287c5fe8c57172615ac1d582f90ef9049e074808f00ae003c0f6823906ce049c99b8c59273644dc55541e5a32a12744ee412781d2023c02b8647001e07b411c8365024e44dc93a872b1146207c44f877903ca0b249be83db0d36467ca018fff0b52090424e8bdb0efe2dd20f2c72b112e1ffc44c880914a626045208a7328d6382417c837b1d7616a4540814b15324234546412781d2003c1b380570c8e49d43958897109e195c34483650e12303462789cb0ad60e9460f85a9187251743af9497185a10e4921408f81d2015c33f81ed20a20e5c2fa8303011e014c4008107085200aa02bc0e9001e0d9c093800b1ab603a40078367024e002c1059337079a0c1c65086b500ae116418a82e704da07947ac8c59047208a411e8f9d1eee3b9c1668033081e019a105c0e9001e0d9c02b81270416240400581f109c63412105c4fb0519049e02b800f06ce049c66b85ab09c634ea093c20b0d1a0e8c0f28127060e03a493a872b1132227c45188090ef2207c00a8bfd18ae4ae45c9420b801e0d9c09380e904164cdc5558d5b27363162105c127060e015c07492750e56226444b88a310c6202440f820b065a0c948cf85ab09c618da196c5ef15522ff462b91a117250c96404832525b2179c8c6832d0a1e1b8c1af83db0592290447c8a5286bf2e8c17c8b36865b2f145398b592342307a192cc4b265a2a82105cc4f15463544a36932c824f015c074800f06ce1c24093408f940a0984105808e86434d6c845818f07190c1e327805685cf002c5558bff1ab631645ca925b22210a360058d4c838718d406141279276138c3af408f87160f4c1c5818b2035015e00783670cbe003c11e8057001e0d9411c808f074a47a2047c7090642043c0838be5004610149c293a9285d015e00793a7074a023c0e1914301d2049c005800f06ca0d9c3848239046608a4828832d079a4b5499b87010df61bd46398a2105ce015c8fa828d241e485a146c619051a3d5c7cd8f751f1218ac205844710bd0bbe06d8e4726ee0bba0e1c107021e003c19080e9024e002c1b3808f074a0d94384822919260d7c1e68307266e1e5c3f681c30b0a485c38f92370a4e) (ReplayFast.packedGroup 6 0x2c0a380e9064e0cac2c2800f069a1cb444f877920ca087438f868b0d861a6c29992628657181c32f42cb83f206cc6c041098a3207fa074c1470a4e002c19380e9093a453c26e84eb021217ec05583ff0b7e4afa084c60709f1040e26284b481d3149c005814706561cbc44f8779001e1a2c10e80e90d861a6c05584a902121c7c08187490736178c29d9262820717ec3458dfb083205e40ba8103086e3a62084c14709ba149c005800f0c0e0c9c6f6832b043a1cbc44f87790d861a6c05584a901d204243a485e30322174a084c72f1132218c0bc80f503fe10743bd86dd0c1503a6293800b028e0cac30383271bda003c10e872f113e1de441a85fb0d1615c426e84eb0bc21b0c165869b245602ac8638db9095203a41cd810900be119420e81fe82131ecc3038143001e4f6411f8109036607e2074c68b087605d4074926302b6503a195c6070e4e197c193c4e3028d08761939463043907c60f8867c828f003c0a3430d893600aa0a3c1470a4e0d9404e872700160c348bb832b08f214e2186c30d06ca111c2a4430d828e149c1b2800b0e4e0c3429cc3730e721624740875f1fed0c3632785270e4e0d940a38373061a071429c430d88b20274136847f09063d4c78a8edd007228220a3c147061a0cae29387270016111c39585490656127447691950b8e39944738efb02c244dc6ec84fd1e0d155e85c822f0a7d15263958b4b22fa4c1a195c8990fea0da48bd8b5c861b051c88280730c9e149c1a68537091622643fa8549001612744738161207e440c882830d03ca071419586388a930da45ae92c314cd051e095852700161ce4393875f06ca09b404e8ff70aaa051c6d48ddf0a9235da2aace811b6a08f46ef8d8a88130e6c80e86fd08110cae084832a8a9305148554539a5b24b3458245379506518c9834527801e04da1a7caef069d1496271810089fb126c21386012719049e093936288e711cc32044f5813a1a2c93983a1279113c61d081791216040c9ac44ed8b8e46540b344e5a0fa0fc226fc4af289d079634581e489a703949e0448b8e5e1cac223c71128e904de09b809d1216111c4b282df22d9111e09b809d0d32111a23ed2a127824aa2224c01b08ad111e1d082df24e60fb41b593c8826f04dc1b2c3650b5607fa21dc6ef250110de91590c704c200aa20cc10910f1103e1d086ff2746180c30080071cd613c430186010dfe1a2c84f80070cf612da128c5370ac615a4572401f8d16431c33e8251003d102639c849d0c664e440b187eb09150ffe345849d0c660f5495f89dc87ab12740ae85a08733038c9c04137826e0d1604e86990742521c9e49272826f181c09b84e31bda157c0ffcaf128c629ca09bc13703fe1cbc44c88970ace290438882f30732393c53941ff826e0c448cd8b1515e21ca444b81ff157104de274875d0d163fd41ff872f1132159c09b8409068a170209bc72f1132159c40487f50eba1a2c815813707aa102209bc75d0d163fd41d08fef026e0f441d4840887ff1d743458ff5205613a48cd8729113e1de41ff840907aa0d1497b4409870a08e49e543d583260f5415b82bf218d0ffe3ae868b1fea40ac27483a109d63fbc26e821d21be1b0c161869b2796431c33e8e2f1ca90fae1d0836b07ed0f468918d9721c10f3e0b18ecf272e442a1b2c36516190e961d28e6a87831ebc916817287471d6c1cf83a2874b0984608434d8e220d348cd43a3893a367437586e90b3a168c319818d0d5e13b21ccd463154d0d36a318a408137026c21691768437127410d83990dfa0d321cbc3091d564104896436795a6518c52c4365a8c62a621b0c8010aed0b9626982e486bf1ce48754357801e35e21a8d11322010d3e4a59222869b48cc1a2d22727210cf622c8c2a865b05f42e64329a30610ea0e1d13d1046070a192c71116b10c8634682591d5e2a5c95f800c861b427469742e7874251720cbc1970a922e9a167c1130cd50a86969943484cf0834502421586aa052408d857e83731c840dc826904ce0a2463980c1042a14e4822428d877a473213dc353068a08fa126c78b02364a1a10ecafd15d9082e1df85e283ef0a741ec82ce83d70a8447741db88fa15fa09ac2751e21049e2ad8356821f1ce48994107a1b218ea074c5fb1ce1007e24b80c2801f041c3268107003e1c7c0748709001e0d3418082130692047c126810f0a0617fc5b3810706021c24074871f069a084c1a4811f049a4f44a0f410f820e003c1808709003e03a438f834d04260d2408f824d27a204d44969468803f003c1a78107001e1c84180812704264d1c00f8cf4820f1c240878367020e45541d2906f28d2076c39e8303089218fc10e41db821e0d9c074810722aa0e948379469003a00a438d86590e12003c180835103b63bf432e873f043e0f3c7208349251e368480341db821e0d9c083871b01d245541d2800f06020d442b98659043e0d2408f8da107a203042794107821e0d9c1d2800f06021c741a7907106a2041c14641bb88624f6a087c10f001e0d3421b89010e1206ec994930928d209ec07941bb821e0e5c0078a1703d6076c1a69429086e0c0c480813519ea51a40dd84fb13f218820ddc68b0c7248ac24d8199899a2772087c0e90e120e940cc800f069a0c041a79071142e1c8c087810703b606ec34884e920de507c32d858903ee))) (q (ReplayFast.packedGroup 6 0x4f3c12e81870d12125a038c16700e107ee32986470d1217d400f81fb07864dd4a0e418581be165c0c2411d823e0ba44ef801f023a20141d0800f022205ca1bac353001e1ce46c683c3078a0fdc89e800d22aa0dd417582e902ce103c1f184e10cbd0f8e6c6873906ea0f8c29c440f8e4617ec109859287ef36341e18353003e521c207808707ee0bac31f868b261518fe05d8087010a39221fbc0bb010e02141fb8cb72615103e6c683c507860c7200fc68b003e4aec53a90ad04be0ef420781870cf918b61288a0328c625da00fc353077a0fb495e815b06123e0c575875d215a29d4761867b05d2007a312c62d0c4918ee254885c8c6b064c866462d885e0b4c9b446258d2a19ac9b58e6a83ab1c1c0ea462185ea18846cb89188c43090c8c8912283eb1cac3868c8c83c307d40f0802a8abb049c2ae4313956616ac55641b5836a0c4a30ec05d00fe12ec86b45ff853648020cdc19b02f1171629981248b874b349ab45c18a4e002a292c1b3001e07e21a2c52506891636204858787361cec345901d18c64e422b9c1cf1c1915c61d085398eba3b12296c3a907c9144e38881c50b8513660659086826304c4705442da256174a149c25305250ede38e852c84430cc48d1823b046a3c547cb888f1ea5083e4ed8a19087227ea0cdcaf3287d061e26686bc801b01bc32b835300de19541078353001a01bc32a83d70b0e31d40c391a3047608d4455418780de061c32a8c7506a6161c76e83d7076e15c40cd418786a60034037870709b219540c3820f8b0a369a0c3c65506a6161c63a86470ca608840c385f50a710036115800c83ab0e843b2400d80de195c109820f00de19541a983d70b0a273c76e842d0ca6089410f8f971ea6033c34a8da7226e272497683e10f663e1493e800d053207542c686b518a2470c30f8fc0885b19544e785850426083c10683531b4e194c976818707c217d434481fb05230b7c5f6406f86a6144c03782910cba36341e2857307c610b42e2457386ea01ba0cdcd711e4901be148806f0522197422c835303360ede1d08393a6be0e620cdc3930b063b741eb8f2500623d144ad83b7033515c69af8f3313523d1226cc6f30ae105560aa8640805b1364016429186a615cc148437586a64712168cf6b09823dc2148c2910b0e31d41d082d1078a0dd21dbc17d26be3cca1bac3a10b810b461a9837506a6084c7b7872105a24aec30c83d706623eb41f6945926be0b7c9b287cf1e660edc7c2429186a615cc14845b18b622582150c651054117069af85c08bfb0e9c6714457894a4dfa1cfc69705a6115a04ac39f28460fb414683c3012917c634b85f903c2185a2f7c7390d123fca006c5f50019178634d85cd082916ee24c85ba896b12d401591d1085e0b4a2e6c5f50c65171674c85c1a3ba05ca2dfc429085e41e22ddc50926aa1672269c72109a5165620b91768a7f337c6674095812a030a190c5291bc102461848eab20160f1c29f832105c2024229fc60102be18e478380970a7d04168b6809d226e397c0d9817703ce0412197c68b065e07b488b823e8b031974148c581207501b618483bd072a01b2146c291052a06cc14643f78e8e1d3c1fb4549861615222c9d2bf27a915ce3ae91c50aee13740b3442d8eba10b227cc3a1001e4134049816102f24f24a1f823e885b47146d3857705b613e40b3410b8d1615cc0858538813310b404c91768b2312d41d08099064e45da2bbc3a1078a0fc22bac739061608340db9135206515ce34581e50217404c0b0810a8ae31bf438093e68adf13dc2adc55b239d126e24d8e5e8ad3073c5b7455b8ab621a220cc3a10831159653081cf15bd156e423851a8aaf1ea491a84b68aab18b4312454983b2418229ccfef0c6608448098caf031a42a229bc68b1fde12740f844f99046140c2708584892f125c98544e7a6262a62269c0e3268d122e9df8b0c820f1cec083446584ae0d3a218c4e70861111e12a945e886f1bec3768ff687a31ce48fc43b3847608d489b41bb802e008c0dd42d1804a0c2c106934681d30ecc04e83a704da03a4293800b0e720b8c89b90b9079a1b043658dab046608d47448e5b1aee36a473982ab005e0b421d9c527001603a4274848b1132218c1d9849d0e721b2c31986fd0bca1ba42d18dab02da3b048bb43b3801e03a4274853686cb18e4319434d809210c2193c43117ca21e20cbc7f510120f420a3c09d074e42ac269817481d3051c293800b064e02741d3800f01d2181c855817501ea138c6f6855f0aa6155c0cb90651d31065e1d98b49202e065a195c0c91be50c9e0a380e90c0e138c6f6855f001e07fa10ec257249d03a607481470a4e002c8a7821d013a0e9c2c9421d843a03a404e83a704da051c2ea852700161a2c39c860702561064855817501ca18e427184dd09d637b42ab855520061cbc1ff889f100a20d40bd91a71e2a3d146f58ddf0076119210ec0e9013a0e9c85593f302e9001695f800481d3149c393800f01d20dcc1b28e810016051c19386071bda0cac3458739088e0e6c1a6872d113e1de4801843727220872223c607096a0f347d6919f192a10747d8843117ca01244ad43658a4e003c19387270016051c074832b0b0a0d34396889f0ef2419410e8365086f0e6c2fd868b1bf61b0c34d80ab218e12a412f817502b60c721b2c5270e4e) (q (ReplayFast.packedGroup 6 0x30602b870d0e5622644398f8100ae030496d8b14801b167437e8353001e1cec2ce8e650de61c0400690b308324f3486c4099812a042c1a9800f25da40fc02b826d0136023c393873b0d16041404c863903ca14dc0f68147001a197c375907300e60f9c13d4095811e025497685e10e221cac44f87790d86211204ac095026e003c1894137a5da015c136809b011e01c40078b09160a0e442808b14812b4bb42f0808f0e4e0c5404a80710d6a0d4c09b8657046a071412690431f8203d410a8588826f4bb402b826d013601c41a986b50bc240fc32b8f55263205347c38269003604da0a6d2ed00ae09b404d808f0e4e09bc7cc824309da2eac2bf8fc0826f1c1c39d82690c52419c9bc85f9271e50740064095a5da178434a805704da026c04780952936053409b805716f6090c67c8b8c829b02541d080570bca17d43108b7a826f127493a81e5042207c42d08b5d0482052c818410b811e149c5dc4107a5da015c136809b0d361054082809906c9035604781371771023e007848b011e4d4c976873b0e0e0e843ab8764811f023c5dc40c1a78a349a047c08f0181026604c859081834bb41d0873b211e4d4a04bc277204a1f8a047c057039e4bb4136808f01361a2c4368eff0a7d023e930808f00ae073c04b87f9105e245430880c10c9a3312060c5ab083a34b43258c7e812f015c13680f3062a446c43b90fa811f015c348826d01e64c641b68057039e4274430905d012e023c17a82431a6e0de4161852c812f1d1c1b6887d00ae073c84e8863110a21ac3fe886110560c5497683a10d3a1ab48b886c5090e0b0c1f283eb10364b0c04a85810786399a04acb1b0b562c7a02bc00f012e0254682805709ce0a4417e809d0d324c1c93392cc812b03540a6805709ce40fc04a86eb0e8a0d4c04e8699074215dc06082d727e2465424a849b09a1030614683ee812b015c27386990742517481f80d50eb6025406080b5017e125494d8e5f200e042a04ac05709ce1a6404e814d0e76041c06a8094820f0d541a583e90bf9025681f8699074218f404a815d27e103560a6805707c21cec273809d0d320e8424e810522ee40fc1d18161099a06ac0bb821113ba035412b8055020e4364150811b09e906ae3a2840e81ab1a641d1849d1fd2027489b8ef1121603541ff41778dfe1bc43018677217a493a0b0c09d22ee041424e873b0d3218cc85f86810dfa1bfc37486f104a6404c24d90bd0515053602b84e70522025c5dc852726a502b60568bba828f06ac0d9862681c305dc12092a280af025c9a98147012e139c0f4809d01d2003c02b80e125c24b340a68ae281c34b84966816080af07a4074809d00ae03840e292cd029a0586128811b06d105363978feb049103860f480e900ae44dc161816127fe4944070811b0299058689b82c30b56076c57681610a8a046c503416183c248649fa808e80af14f49838057259a456c0ed4147812e139c0f4821d01d22c1c2a78161028d087604b935309ce08741d3859325d908765f38097043a139a124c6110b2a170a10ec21d03c2003c586421d8aba046c65c41e981ca2ee20f0c44122a5076e92885db0771076689187f320ba0bd41d3924f04820df40a5863c82c349ec682414790da051c00789ba828f0eac2ba4097812e139a082c1610a16404a04dc40901e5025e97686590c9a025c04d903f074e04140ae863c820b136c94d87b522da44dc127810508ae109c0b08f06820b44dc0f390d901ca0e9c39d87051cbe041424c92b71e0e0584585871b09a1026e04e8699207e025c1d387050136428c9aa8aef021604542dd8f071255042e04e869901ca0e9c39d84a524d21674379870121e211246f4409ba07e025c39d87050b8e140c8ca871b0f6a45b493d9325016613ca04bc6550c9a026c085809703ce07641a740978d1a0e9c14a8d6d012e1192085d03f05c2042c37e9119099a0ffa085c59d2636127c3da409b8d1a0e9c04e849d22ee07c437e810b0136180419340f18a8e471a072c6970e0e0e9c04e80e51fee3fe421b843b0dee1d0c0f483c481cb12d423e873f21560e9c31e80e5043a020c04e8707028e07842148c971cbe465c1c4929301e1051e85583a70c7a039410e8083028e4da43358248828f44dc15683a70c7a020c85580e508fa1cfc10e809d04da1c1c0b1815d04d64c942f88503085608ec18e8239001e19540a381db250e04ac87c447d874e18f404186f3096a07a489b82ad08fa057424d84950f69126e06a859c88fb12d41d3863d010642ac07286f124be07a4124c249085200ac12a8e98843b11f42fa925f1002078410e802a88fb10a424d439f8e7a4a4c81b4147a1560e9c31e80e5013a1a5c0a3847d0be2058c1cf45c98c7214da130c25504c213ea2c9c1630c7915d685580f522461fcc3fa905d10324a546dd44b583d2493a24bc7070bdd103e1a9909687ef1cec76243e3819a36521e2c7070c2e1d04381432fa66e03a4298425d9bf64afa110c3fd0f424f1c046420d899650420fdc23b1dbe186c1128ed6823b162c2e440718522195c400800f003e1ce4038800d221212d41a98801001e1ce4038800d0ca6191c39186550bea1c1c1ba801f00360c2c9e7820d0aea0974294878b1ede088408e832e80e31a242fa880106a6007c329864703da07ec08b81dd06164f3c12e80710616) (ReplayFast.packedGroup 6 0x69209bc5d5094a3da401d8f2301be131c0068d9b0bb21e8c7b890890b96406428e8f6b098646aa099c00d05660afc7b281231ecd04be2528f688247034421941138a3a043c9af40c1801a22a41ec8f0b034212ac06087b8821f147c0a08f6e80eb00740a080748217138c00240c7806a225201dc0c71ed200ec7858f3d02d23cb40be816f000a17540068e2b1c5a042c76b8035019a06743de90a100ca11849038f6e821700ec785804b000a015c271813900e9031e01d808d89623c2a01dc10b1e5a05ac79e80451dae00ec7b480051c5638b40468f6f095e485a046c02f018e38ac71684af011a400c3c98f710f7e3872085cf3d008a3b5c01780c7000a17540068df11c69041e7b9829f1ec900ee01d80c91e7900ee0838f6f007600142ea800d01c604f48ab8f71243a3cf2083c107008a3b5a083c03b001a041623081039d92031c44e40bd852e030a022c0e3008a04e40854093828a4fa2047d1bf0f05011e5588f6480230ff4210400d9e7a0044041800d1dae04ac02b8483046a49c48d1823b1e963c8c7858f65025e01e406488a905823dbc7b3878d1bca23a43c28f6b1ee20b447b9805d03024852008c00d1dae04ac02b80111e4604bc0238f6e80a3015c023c04700324032023c48522ae3dc479180571ffa3da401f8f2d1c5638b402391a31e963c2c06482211eda08ec7b288a905823d9c3c6818f0242048c8d683211ed60b44172805d12720a7c7b94011801a3b5c09580e3001e50fa006c12b025a04cc7918f6f01c6003400885330b8a048c26980bf11250046006805f02663dbc047812d1e4604ac0288093001e063c05e80b71ee2060407180cd2782004409283490e3a035655285828023017c8b58f691ece3cb41688f6b01c601647158e2d0a3a14a429a81051e16012c008810f226a089a049c05f02663dbc04782d11ed604b479180e3019a04ac091851d001e4f047b4916b006a39d46fb405180be04cc7b7808f05a200347b88181025a3c8c066812b02d23c2c9af85290a3a4d6c7b580e300be00bc06a8f6d00a2024c73f40518a3a1c8c0418f6b1c5638b471e81b700a2078c85e83571ed245ac136888d1bed03569af852926b61c8c04180e31c5638b48cb8e571c7a01e49af851d0312038c02c80572782024c7b48df7219e435c14b90a4801b017c0998f6f011e3dc40c0812d1e46038c06680590256015c7158e2d0e021bd437f80d51e1601e4017800d06620d0c184830b06023d9c9e08f690126044c7b582d1020e040c7968e9903124d7c8528e64820700bc7b88181019a08840818f6c820f02f414b91db21ae14748678df68207021c0a58f67005e3dc402c8107026e3d8c1518102826f01e4131815704da3dcc04582ab21c5044e0718e2b1c5a14cc091935f016e3cb41108f6d0816133c3d48e5708e63d2c0ab88711ec5024e07193c11ed200bc02f845922d614cc3d4935f1eda0884796400d81aa3c2c02f81331ede023c0968f2301c60334095800d1ace4d6ca1785c5016e02f428e8f6b05a2024c083410b801e0442083cf2d1ece3dc40828f6900a60444191830323ea3d2c1fc840510e210f47b68f63105a165c77b91d50cc2124a082c3fb041210f206ac05f02663dbc0478f71030204b479180e3019a016409580d5031e06247968105285e17141688f6b0a3a01ec7b380bd0096020402b8e2b1c5a05bc00881bf00560fe4083843d219e435c14e82ab1eca3dcc14086cf04ca49841c284fd0b1100467b58f631c7e3c3c00890cf087a041e258916a820b012c071922882070ddc03d84a30305035602580e3025648a400640c5907a3cb2060cf6d00fe104a058c53b0911023e79e808f1dad02b62998488812b3cb40a088e880af035c06c8f0b1dae025402b409988c2117c7b482bd1ed5025606c8ed700b2035c785802f00f23cf406d8f65016202bc7158e2d025604cc096800d1ede3c8c8ee80e30a3a14cc2978f6b05a23dc40c0809506fe1e048509089082613646fb843d1ece3d8c7b483f906420704029802a812b036476b8f3d02663dbc058812b025a3c8c8ee853301c6024e8b5800f2781023e095812d0a5e4ed479140579c161e0c6d880d91dae035c785802f018a0232016c3871ec5003679e8ed7025a418c7914005805a2114976903f00ae09b404d800d0206127400285fb0c8e181400d808f012610c48bb408fa0a61ac42fd868b04ba06441ff4005a5da0014006406f893a1a2c0cc8632800b015c136809b001e0014a09887b0916501c16482f503622ee42fa85e10caa07949a989c91b31003602b826d25da026c0029413263221ec0068883280d0036326800f0c8e0032016c6590ca6003c006c05726a62ee4a31848a800b02543248099012a02b4390808f06624bb481f861900ae09b404d87270e76003c1a98213018232e4037812b0832045c089864f23ae15fc7408f6f1e8a035405a8495000a00b400685a1037208d41179339273d03562e881671f7e3e5c2eb8181053603440ce907f040d030604a80ad0c9e4bb481f84ed232a084c1a9811b09f213ca056c08f0a4e02543238bb88133191c04ad2ed012a1d6c1d0869128ba023c39d8907035a015c136872727ae196c31685891d020d4c06a4095a5da40fc02b826d0136023c04a8107001e0264060839128c602b2060c08f00ae030458294631771))))) (q (q (q (ReplayFast.packedGroup 6 0x1640358f6d001212f40c0807f001a015c2ec814d017a0f8a023c0471ed6004476b803b1e4601ac7b680630f02208477740478a66119a01bced700763c8c0358f6d157e0022008c06b1eda002425e803b1e460a140a08f6f0bb200dc00881851e590046024801108b2020c0238f6b0806479c800404780120a140a08f6f0bb201ac7b684bd030201fc006805700ba08d411d8f4b1eca03440608d951ece0a7c3c28f72806f147428f84671ed500460088f6f008e3cb40418189006e01ac7b68009097a060401d8f23001a015c02c8031019a01943c087872112208411b87bf052e067406184cd09923dcc7b58401281a51242d786a70925011e0088f6f001201ac7b6803b1e46165c41e8037a45e3b5a008c009030200342ec8011033a032404640118f7636c4258803b02663c8a004c06b1eda3dc400484bb1ed60044a058f6880233dc4023806b1eda002425d8f6b097e3dcc01b8f6f00763c8c02a8ed7006222543c187e50a2e004202acf7100d63db400484bb1ed612fc7b98471016100de22c80b0801300dc7b980471ede002404c8ed701a611640458f6702fe3dc40358f6d00fe015c02a8f690322392c8548f6b1ec60a8c02e91290fe208d411d8f4b0b1e3d9202ac0371ee6011c7b7800908b23dc422d80b11ed5002601b8f7301163d9c0bf80471ede3dc40358f6d00fe00ec791805700123b5c01880cd020a0a8c0c890a88013022c7b380d30012015414e81568013011c7b78f7100763c8c004805d1ed603fc7b48517013d015601b8f7301163d9c0238f6f02fe01ac7b6807f10721ee486b8827001a365409185d51eca31b423d80c71ed100de0458f6702fe011c7b78f7100d63db403f803b1e46003434d82ab012a3da40818f0b006e032402a810528163dac02e840107763a1c0fd87b902463d92082c0590209015604a8f69008e3dbc7b88459023a3b5c22f8054823b040c785803b1e46032404a8f6901163d9c155817f1ee201ac7b6807f28163dac02e91491b6208d40a2828e820b415c44a4103812a12c47b440ff88d6392a04ac08b1ece0aac0bf80471ede01ac7b6807f00763c8c28b808f1dae0254004805d1ed6040c04fc06b1eda0ff401d8f23007e00342108829013e03fa04ac06b1eda01fc0238f6f01163d9c0bf82ab011e3b5c04a845b1ed6040e22c8f67008e3dbc7b8823b1eca0fb429d8ddb07b2193419e409580d63db403f80471ede022c7b3817f0556023c76b809501a703440ab40c780d63db41fe803b1e46145c01f8420812b01ac7b6807f02fe0aac1fe803b1e46145c01f90d7104e1082047c05908c2033482b80c68117011c7b7806b1eda00ec791808b1ed200fc28b83fd012a3b5c230808f018d025601d8f23008e3dbc0458f690a2e3dc40068057012a3dcc0698e011e16020c41b80df1e59025601d808b1ee2064c02b84cb219a02548a08e04812b01ac7b68f630cca3da47b282351e96092c3ee83df0145022e7b8808b1dae064c02b84cb219a3d8c035823504763d2c7b280951ee61b2c15f86bb20be378a04ac1a900d63db401d8f230cca1e54046408b9ee2011c7b7808b08be502c7b5408b819a00ec79180311ee2064c02b84cb219a3d8c0238f6f112a1e0c6d884b11e16022c6be8491045e3d9202ace4b1ed5011e0828f7108fe01ac7b681031ed6100425d805d00fe00ec79180571c5638b426585dd09e61b04023916b012a1b5c3658f651ee6034414f9149225247546d887f1091e482433091691e1636ac143886f01e6419c7b340479ee2132c23f85dd00ae13cc0358f6d02063dac20084bb00763c8c2588f0b24121e34410848f027201ac7158e2d0dae1b2c6d5804722d2015430a82830a4904167b8803b1e460034082811d1dae00c406680650f0636c42588132823b015c09c810588fe01ac7b681031ed6100425d811d087e177408280cd01a23d9463681fa820b132c0358f6d02063dac25d84010a5e3da42ee81050f0600ec791803f00ba01fc006805700ca3b5c04a9149052e06440a0918e812b05f404a411d8a5e01ac7b681031ed6100425d882d0bba04168ea806b1eda0474246410380ae13542ee846d09e61924295406b820a12a47858f3d00763c8c2528f69007e01ac006813702063b5a082c06b0a660412081d16b0205041624381050f5101ae03584a91e1501ae01d80891e7a05ac7b8806b1e5a166ca4c406b9e7a05ac7b8819100d61e9c097406b8f7a01aa0b5c03b1e4600dc7b7800d019206042ec8df282c33b5c0abc23b1ec904162368471020a3db2062c03b1e4606240628f3c820b3dbc01d8f231dae00c400684a9094a3c2c0828f68829b00ec7918031001a131c2648f6d1ed6117c28f8147862e01920a2cf4b04ea3d9401d8f23006e003411d8dc31dad011e76b8f4b001a011a09cc1411ff904de25284a9026e3da478587931b6201e406487bf028a3cb46f28138828b00ec791800d01be38d42d3832c827304e40c6859b1c4504e67b5805d00ae3dc4168818122920a5c0c490a4825f00ec79180df001a3dbc6cd812e826f00ec79184a902674824785406b80ae4294263803b1e461ec403581331eca474c15889ee826700ec79180df02fa1ec40a9858b00ae42940998f73001a0344091819d1ece0adc09b8f6f02723dac205846d204243242fd8e36827305f403d805d0986) (ReplayFast.packedGroup 6 0x15f40a688d504da1d741d0803b028a4a5c09cc68b1d8a248c09c8920829b040c2bc810111ba040c2be8579020209b43ae814d074200ec0a292970d163b140abc8b5027222ca0a6c26d00f201f407d928901f616a409b8147820615e4080857d074200ec0a292970ae223ec49b868b01cd051603e8dd722261e6209cc07900fa3aca09bd00f24c904ce0428087017202ec6fe412f810e0c32091cf951f560f647a1411d8bee4c52089c44701e5043e6e48dcb0ea1040e1b68102821b451c8e741078a0e41d2082c3a91fe20012081cda7000903fe0078b1681c34e6400540df821634aa069c1c50489034648a8b14819b00a4915932a8193159c69a40c7874e0f42062c00f06e5030617981b1017b195464440b18cb23242055d2cb0ae5022e3aa808a806f163401b40a18e760e7a04fc68d0525019607680648133069c2914095806645ca033c45906c5010e1b7857d1b4d004e5a38c890026026432a809f085e10a4184865301ca3244021909500ce4f3c3238241012a323a033c39b2675010e072830913f24ff49e7825b2561004e644865319122d1c04f80a10be6195464882c70d6a184c0558013045608a476f8fb31eaa033c02080670f061f9421183fb07fa3ee48408fbc802732242f98013016208f40048f550bfe33c478b80812346010c16740b19daa3ba476c85ff00821f2c3f2842307f60ff477590811dd9004e06780131ef23d3402080670f061f9421183fb07fa3df48408f7e80270a6c0588f5b006a004ca0040b1806646cc2ff40ab991217cc3628887113607d464940a199121a5432986170c8e08bc119821f046a0b1c35a80091dbe3e647d9803528020a6c009c7810f06426c3f282010026108a04fc6550132001404f8c670b52161c63d409f900217d4184873d0e0e027c63b8723221249048e8826705a610bc670409f803e194c4928c910e1e027c39540998caa0014649865301ca02643238653192207d404fc89f0ef230347f18a608133039424b8c911766298464786470486025667c8c8c811f16b4078408d80e22c52045c7570c6d020e2938375000901d600f852680d701ac76980d11db501ae06780cd1e7d019619c812480af15ec1df4055827a4532028c7510dda0e2a024c4e90009011e347870723c100fe00789908077468c0cd40378d2a1cec38380e501363fcc877800a80630dd458a402d874e0274070924e804700a400e81f8802311a4229400d8276229a004cf3d001206040358f6d00763c8c00680111ed200fc011802d00621164240846d1dae3dac066806521421872018c02d004600240358f6d00763c8c01b80311e160324904878d1b6208dc02480591ed6379476b4031805a00440238f6b006248ec8b54047806e01440164031804600ec79180111ed200fc004818100d63db400680310c3a433c8508065281a011c76b405180ae38ac7168533099212cc0b692170ea213cc3a9857e8093008c0358f6d001212f40c0807f00ba00c48a4403780d63db40088f6907fa002401d8f231e5a165ca0487b707be1e82018c0cd01a20582016c02300d63db40088f6907fa002425e818100fe00ec7918e2b1c5a3dbc28b808f1dae00b479680310b1600dc0c480491d320e6c028845b1ed601546d587c880ab3dbc0088f6900d63db401d8f230a2e00240168f2d00fe12f40c08023011e3b5c018858b1d320e6c2ec800d1c5638b46d38dab04763d9472f80d11b2a249c48682c9118101460048f6f0bb201ac006805718ee27342218c5f02363dac8aa8da718ce002c1b08dec806f01ac7b6807f00223da400484bd0302008c0478ed700763c8c28b83fd001a116423884431ed500c60358f6d00fe00447b48009097a06040118f6f011e3b5c01d8f230a2e1764006803710aa014422c80310ad901467b7803b1e4601ac7b6800900223da40168f2d097a0ff402488590b6501260c485ad00d638ac716851d0a3e42d47b584c91b72115420690bb0b3a0f2a01bc06b1eda00447b48009097a0ff4086402d81be165c41f8dd32811008e0088f69001216b40358f6d00763c8c02b8297006e14740168ed70062011c7b584c91b721154011840d018601247b7864d0a2e062479685a50b2e16e46554049805a3b5c00480370062015c28e80471ed601d46dc4047801200ec28f8113021e01447b7403188e212047b5851f1edd00b601b8009005a11bc7b5851f08fe3dba016c05f006e1474008806b1c5638b4016916b09921154315862f1ee602ac3f782ab054a3d9c1c18f62805b004401b851d052e3da40048057005a3dac2648db90046011c061402d801a028414b806b1eda12f4736861900623d9401686d1030d00b67b986a3005a3242023c06b1eda0624a0c80c4806f028401d8f2300223da401f806b1eda003401b8ed7008e012402a8f6b22d6051a02ac29700ae13242998db908aa008c70a8f670c560aac7b940499dae3da401d8f23001a3dbc0a4851708c22732023c03b1e4600447b4803f00d63db400484bd001a116403287810f0e42244088df71ed611b47b785d9218500de0ab803180ae0a7414c829f1ece3d8c7b980850f0900b636b86cb020d00460358f6d001212f40c0807f00763c8c00680111dae00c406680371e5a020c0c480491ede011c2c58e9922e6020c02b8297018613347b982ab054a00b47b34049819a)) (q (ReplayFast.packedGroup 6 0x1e47c5827104de3c6c7ae8081009a205a03cc5350a52050c87a800300963ac43ea82b91486464c1a8924b07024e0200ec0290006012c758814304da01e42948535003a3e2c3ea82b904ca13fc8c993150ce60e0423b92170b121ccc20f401d803a3ac4136827104de3c6c7ae84b1023a0d5a03cc01d0052050c87a8fc726be049479b8f4706620cfc7bd87d707ea3ca47c58111249613fa025c14308da14cc03d80271c861c142c2400d897a01fc7dd8fa3009601e478f808101ae00343c28f2b1f9649347a4400d84da01e478f87af02d205bc0068f6104de3e3c15c8ef3051101e6136827504e23d8474d8f8e809712f4260807900fe3eec7d1826d011a012c78f82751ec23d2400780631e56038c09d88a4809719cc3ea808501ae135c0c48f491e7626a4795813b0096003c3b0408d84da37547c7827104de3c7c7b0804d0d16003c165407f898212f403c840b1e1101f6315865e80f711b42999322801b038c006407984da3f547d084a91e3a09d41388f5f0cf23e3203bc40b08da386a031cd6100c501be0a1935a805b03d4016404793fe2b7a018c0e700622264395870d12b21cbc497855f0c9e2472018c00f00620714023892e806300c43fa80e70e563f9446e40478b5201ec03f894480632024023807700f601bc03c88f3043600c4492892080f34994078403180de01ec451881f01e2039c0a8803080df01ec451881f008e01e403e808d014a0284007806f04b202748b682391e1902860e280a1001e2372050c04700ee086c24e88090fea218c18a831901421b7c9dc8e5e814b16a403f89370062003c92c4031808e039c018831500de0e5c074407f808e01fc03c849d013a38e489b408d81ca01ee04687e100f201f44a9807b12a61f84018807900fa0294002925d1d6e003c2748b16814b040c2d488c51012011c932858d117d023640480e7001e023403c80310fc201f475b865312cd01ee461925d01e1011e02380e700620f5c00589631d2a21d444d872f01be24bc2b1811b1171011e4b180e7008e21d444d872b0e5e254c386895901ce191448e855f125d011e023807b12b1011e03f807d0bda19b2018c04701ce246c293803101ce08b403dc64712a5011e00780311236039c46e872f0e561c344ac92bb120a04dc28a892e8063246c44c880910e600c4023804900f5028693688d880df202492c80a124ca01ba050c80911e6499492c407b81ce253ca47807511fe499407f404780f622644398047072a1cf4050895d0a7224a42d484091281028603f807d0cda17b409c407b80f6003c44c880924ca194c58b407b8ca623fa037c5a911ed00c648d803101ce149c44c806f12a621cc03e9343027101be0738527113201bc4a6800f124616a449e880901ce00dc052406f80f62104037408d9176230c93285a9117e00dc462406f80de003c046406f81ce149c44c880924ca02840a2889910124994073852700de163447d406f8d8217d4323806e828b24dc47b8395029902862d4868b12421c1c7f98004811b039c29388d90bea1b0432388d50b5201bc46b403181ce2264439891b011a3a54050800528c6003c01840a1913221cc48d808d1d2a20240a280a1003e0f8449e85a91245028644c80a11012499448240a19132023443180a111b9029658a926511f90286050807700f601fc03c84510696506c05281df038a427430689590bca051c79881691e25028639c80a0828f1c843848b0b082200aa0a2c60701ce01ec03c807d119201d445f9265117611441a5941b014a149478681691e5d02360078953028a02344a98899028e055e1ca873d029b14e400241479012499403888fc828b039c03e8cf90273191c4ac4103801e22ea078c00f11a9039e4b480050e0a1d540738ed11fee028603f807900fa1cf439d8dd7013a368c0508db281cf01fc03c807d01ce375c88990af1b45039e081800f09c62374073875502ae3b1407880e702ae1d5438289531d7a38cc0a3814511a64a5c3aa813881e3039c0ab87550e0a03c40cf8ebd12a503c60738157252e1d540788147028a0532078c75506ba42642d688d302c2499417a880b101a200c42985b501e22394487891f0e2e1482078c07d00f21a4438c895902d603c44898eb7126505ae03c807d12123adc648416180fe01e447988f111ea151c25384b31e3d055e03c807d0736055c71988d302c223cc47888f50a8e05ac32188fb083a4eba0b0d0990b5a01e403e92651016203442985b524ba058448989171212243c078864312b1058603c807d24ca20342da8eb700f201f4932880d0b6a49740b041578736055c1cd814c82d70e6c47888f500f601e44ac945308723c740b68f3882c3196432a894e81cf15f4073839b02ae053446a415791ba051c07d81371209051e03c807d116222b44579265101a16d492e8eb71166194c45b40e78afa1d5438288dd01ce05340a288ad1d8a107c0a3414581f604dc45f8ec50289053603d807d118623cc0de81cf0caa24820a3c157028b01e403e80fb251204dc47d40e7a52e15f43aa870511ba039c09c88c281cf16a4762841f1d7a039c49b4103800a1d744b48705020615e42be8101028a0e8401d814d118622ec45680fb0b5204dc45f8ebd028d053603f807d1da2053439e873b1bae1e643ce80a1a54a02820a6c7051fed051608185790202) (q (ReplayFast.packedGroup 6 0xed4042812b139e4faa042c5d51bf2036c02886e50dda068c1eb839d1c8e0d24094406d806a00cc70b405781b6015c00b874d0e8a08e436b8775056604fc266811e80af005c383874b0375005e3a6874b00ae005c11781f2802f08e402b80850e961ba404386830e9a1bb49d18081002e008416187070e0a1c240fc8e451b52384c32d864f0b6209cc46688c72312232a02bc051021e034c036823900ad034e039810e80db0b6c11c865b0c9e089408b806d01a5045e08780730472014402bc0050e8a15ec2f18057022e1382087c239021d032609280c8821f01443a687450e9604dc093810e826f01443a680f526be05ca05fc239017d049e3a68709072504966bb8df90e9a1d143a58709025a06241cc810e819337e43a687450e9635dc09691dd021d02fe11d8d7680a3089402882db0192049c05d80bf0249049e0288127227a059a093c0b700a20ba416d874d0e8a08e408fce1507e101960348dbc80a30324324811f0e0e1bb43a6870500a208e406d82ef1c8e0192028c051023e063c16a83d280a308e4064811f1ce609b43a686e70e8a1c143a58127266e014413f82811b5208ec1128d771c26186400482a7034e080c3e58db110c9049e38386ed0e0a002c7558064823f047c37286ed024e0ac41579124824f0324109864f0e0e1d2c0dd81258dd21b94118815481a71ba437286ed0e9a1c143a582b1055a4dd4159834907164cdc6508e9c81931c1438386d70183042c32f406d8dd21b94376874b056201b205ecd490d3a352a058cd3d05ba34fa04dc51d008a14cc006406da6ea0d240054065865e39ca026c25326ea255a009c0650026193464640138026310403680650e764fbc0024013816201b403280131766013404d401394c2003c0098ade813729840078adf190a169c00c809b1766004e17a83310362004a058cb4714c2003c56f80c100c9013639e804c80db049c069806501621a64530806d01923032036c699017a0194080874f00da509458a406d8e9e01b4032864d017a1a5464494251682297c96e8c8a81a71a5464440bd80da040405e8c8915be2d1c179939d0d32298205ec65500c901b634c8065017a0194036810101a62b7c6478bb326e62982069c0650e9e5092032c00f15be324c092806519121704073889910c6323c8c184170bd2003c96680d30ac901966498125000a181c032875d074231a42d483f700310196032800a824b003c56f8c93024a01246f680e7113e1de46448c9128c64b340e2801514c104d68d193e902f1049609283310c0e004a093c00f15bd049632981251922049c649841b168d049e5308c93001e2d1c15a8ade824b001424b8c0c823b0e6c0bc8173237a02240af8eb704fa09040e2945f0c4904660f7830682230c3c8834105a19646840f583328207186c00440f18742388448540ef81ce08b2076c39b074903ae04d85872161039e39780e71a561cac387870d0c9e33ca073c72f01ce046c4fa40e789c61cbc08d812681ab16a400c40958dd21c1c3b8403180620252062c03120ed02b601892fa814b00c435c40a18062420a046c03122dd01fe018912080f700c43b5407980621d8a03bc03121ad01c6018876e80df00c43b3400d801a3a02032c3310025012e35a8187099a12947f4401f839e452a00ec2d91fb90066025801d003231f400f86571a21007e00f9463151901361cd929680330064025c0651a49006600c8d230ca6012a00cc04d0e5e227c3bc801918723f8c546801f81ca012a00cc019009a003c580872f11321fd443993d71a4601bc03b801f17b6448c07a80711a22073c8558a8c80e303943238071151a34643568d1e80ef1cbc44c83a106d6003c58085271a22055c5ed8105032d01be0078b0122362f6c00f92b516e9007e85692bb003e090468c8e931a3d00660328d25195a01bc61c80191a22091c32980e51a460cdc546406f801e2c0450080fb00ca3494026872f22a622645ed87f525d6003c580875d15d640d45ba40658caa012e0258d10809b012c68884450caa3492025ccad0033012400780191a4a348c58092cd038a518c54682470f4a44da00cc00f1602197400c401d801e2c0200ccc7d083a00640e281cf151a1a641d3924f226e09042d58d071da24a5c68f82ed20f50066382883117b600143aa8ebc801b01a46e44003897a13042d6800d003a01dc026800309520192001c4c10b5a12f4006801d00ee012c03783390286000c00c867523260d6c06a406f898216b425e801d00ee012c0a18003009a006433a806f00f243d4090807b0e9201fc39a80c480ff050c87a93ec80f701ec338921700fe1b3423f90a280ff1d4403dc7450e9a0fcc6ba407981da03bc25480650e0501be0a187310a6a035200cc4c10b5a12e425e801d00ee012c0a180190de60d0429a806f060a049200cc5ad0972000c26084bd003a01dc025804d0952019436580190c461ad200cc08700f2009400c802701da436c8e540798d964f8408c40659b5e39341388e62809b0124761404b84da3e540258679095204d47a8404b8952250a00ec01d1f6a11b4056401d8006012c00e80eb01c63cdc79489a91e8d0076001804b1f3e3ac40a1826d21ea3f1c00e804d26be01940928f371e8e0cc419f83411ef61f5c1fa8f291f161f5438185a120110136001804b1f3e3ac413685290a6a) (ReplayFast.packedGroup 6 0xba01cc2df001e13d404e84f1283900d6002836b0f4a4712018c39b061231bc1c593fb04be056c061402f88820762013c41d26cd005e20e8012801b003c588400180020114000801700e600bc0138705001a147411e84750c9e08ac7448e790206152a006c001005e150c11e800c802f00d4009802f004e000400b8e891cb60a7c0188e7908b6010411a86c11c26374406440318002005c72d80271d1200bc38284c9046a08ac70980090062514c3d4844f250e186473e83f9280a12fc3e591d5091a162c00b8e5b005e150c3a28df90bc602b40bd85d28063026c000402f804e00040188483046a08f401c8141005e08ac74480090a66013c30d8e7880630004383870500a2197c11e822b046a1864018804e80a3000424280388083009c00086e50e0a0102027c001002e468c7098e5b0012088c6d440418456025201cc001047a3a02013c027006b08f40004027800a138c00084e9002e396c3838705002608d4013865f1c2639e411586190012088c6d480c92346116c018c1411d0100060248000805f1c142778e8080470b245504003943e03ec66a4001800a138c0018023002e1c1c3a28705002600c432f8619000235cc6c58d69005e35fc22d8d830c5618c46c98d6b280a001411187cb1aba475404080d70952361c0518d6f056e08342f1402f9ad2005c6b987070e9612c40dd8d5d000a0b0426e84eb0f2251dc87480c3280a0aec6b540018e0e1c1401180310cbe186400980350992000470f84611c2e02a4017851d00a60192000c7070e0a008c01880170cbe186401a86310c5613240018039008202a4017804f0a3a014c03480011b890106009800300621c1c38280230cbe186401a862b0c6200e4230805f1c62501484d878100ad00e62648059002e39a47658e3b019e0a7c04c82230f9643a46da91d501ae12a40278ebf1d4a028c25f8e5300ee05ec86640358026005c028806700b900c602080030046005c01a90d1047e1dcc0184035807200d2020c0030046005c2668d910a1a1d340a183c0806b1b943828229012900c615d86b6800700d4001847f004635a46bd80171ae6010430c8d6502fe00c46b58223015a357425c80d7095213cc6c385dd097a363a018c2291aed000e01a847f0e0e1c140098055006a010430c80170e9a1c2403685850a66000c40980e30aa205d49f987730062117402d8e608063005c7318e911c0622a46d74003806a1c1403685850a6616242ee85d5002601542a180170dca018c22e8e631d2239e40358e031b9a3ae414e822902fe0f6409681f7012a000c0184063806a1c1403685850a6614742c485dd0082186400b807d0452018c7508e8d1cc237fc7548e31053a033c0bf84c1014d01f60318e7680db004c02a8033006a010401180170256050c09e85b70a1a018c73c845d1d1a39847568dff02fe0312031c74d23d1015601a804100461c2423f801300da386422e8e170962367c02a8dbd00c637ba036c47f002e16dc01cc7050286527201ac0410c9e00d402086190046005c00980510072362c02ece691d6a117475284b11b6a3a0411182291c7500e60098023002e019c6b98d7b1b060a7402e845b1afe12942588d871aba12ec01c80cb04ea1e3c0bf8d6480cf004c00b874d0e0a1d2c230845f1d42398c25882951b5e09d46ef812b00cd01466b48e1908be387a01ac0230e0e13242378013006a35a470f84611c2e02a42018be50a3a019201ac04108de18c4315803500a1017e00b8d7308c2398201ac0130082186400b8707006a35cc7378e2708c246a4730909b0962100c5f287811b4a04c46e240358082004c30c87070e9600d42ab851d089601a40008be500b611846b582231ab900066df82230001016e71882231b5900d600b80230b6e004c254804f006a016c71884611ad5016e3a586e90cfa1864376870900b6069c90687cb21361f943c080571afe361c1fe807901ba017c2af8553084a01a42e08d5f2592154202fc70519ae145c2b08d5f0276288202bc70528c215ac1d84051802e0104237862b0c6218646c58e691d2e3b2c71d8059019e0a748d482230f9643a46da91d50952013c75f8ea507fa12fc246807f00ee162c763817b0a7644ba020c7070e0a030201ac06d1afe01046b440238466087c011402f8e0e30ca011c0351cee35dc02c80171cb6033c383870900120a6c23c8dcf25e239e425280c9004639f4017826d0976377c3c78df9032a220201acd77006a014474480171cb61c1410f800900ae11bc00984611d0214cc3d4857f0b0a39f42ee812b097e3a146fc81810149015e00b8e5b019e3a2438386e90dca1c148798e7908b20aa2028c017043e009c37286ed1cb635dc0048e79006a0a6c22e83fb00265004327847f0f021e0c74090891d463a146f183491ce6014473d8e45223a03740c8812102561aac6fc40519aee117401a80171cb6033c73e84bb0f12023428e817b248d009e383870508de01f200bc0bf002e015c028874b0aae013c3d48e5f00ae005c0288db90e0e1c24011802680af08e473c80170026117411c805f00ae02146ef80c99cee12c46d4408580a204ac0644057845e09b400b80510476015c6dc87a908ce514c30c80271ad235fc6c38225091235ac6c980cd235235bc6e087ca804f014402b846700da014400b8db9004e1c1411c82250dae)))) (q (q (ReplayFast.packedGroup 6 0x2c9a01cc0310006002c0e2800d22361ff445180310c8e03ba001c0450062194c00680e71132225c3fa884f007e2ff417a91230006195c32380131aa2011c08d911519f6023c01c40478e1a355c2f68511112100fe0228031007e1d742d480190e76075201fc03f01ce225c427889910e61fd402280310ca600345d18a59224603ec2d486570c8e272c00c85110a2a313c08d86ad269e31542d68038807f011c01f8a52808f039c44f877911321fd40228031001a0bd48918647008e14447f18aa324422a9a023c03101ce22643fa800d22361a543238045224603f407d88a3103e02fc17a88090ca6005433085f5009a07b447789810b5236ec1be835900320ea40a5907320250116018865314e633540238bc5008a039c44c889f10e61de43238ccb0d5a33441ba8fe3183d011600680450061011e0068a730062194c66a869500c6307c01f80458016144c5ac403fa712039a005c657001500c600a8cc3006200d6085803480630014006801501ce226401f803107420d4c1c283a9032e2fc2018c015189600fc00a8bf1008a0034002803101ea0d64a4580130abe03ec00a80fd01f2039c451881f113220243fa87e1112e446c17a8aa112a203040e385a90a32144400c811b19da1c3c9f185e5008e3a9c0a5815302e21ec404490a100de09e4862843508c5011e120824304223522022c015001a00c407d8a12807f00c407a80448063039c44c87f5001a448c18d82f10b520064075801517e100360078031162e00340728af1145a001401f849715a601340258657008d01362fa80e70b52227c00c8779207a4df2025c6890bea046400780e5145a237c55c8fe71146207c99683a91e0a03b426280d4807f003c0188b17001a2bc40258005001e2bc42a180df0ac600fc08d80e08097003c58a80e5145a1cbc44c85a910e6006401b8ac30d5a012a01ccaef1296039434485f5092e029432b8119069e07746fa8647001616fc2e481e503da173424e83d50de616846b1883b26bd003600a800c80630054329800c805b0c244af8255063a0f2402b401580620054002807d005a00e407492cd038a0134073889f0ef244dc16186c71aad005600a802d81d2039c44c88730bd200c401c92cd038a218c17d4015807203a496680e71132013444f877910121fd4018802d0029013601c815100621a6403c8133010600e407480e7113220243fa8727074e027401680810122027c3af804d063a177c1ea8cb480f3462c0184015838a44dc171801517f100e600780e901ce2264431803901a207144398b15006217a417d407584323c1a01cc0310e7200e402680ff00d60012026c03101d21524073889f0ef2226443186c100621ce402e86990e4e04cc3af804d038a0052026c09d074e1a6430686110bca105c0268015096e0c740f3812f02b205d201cc00f01d2039c44c886300620b7c04e9137038a03443088075082e45dc01c4031809200c2038c3a100fd00c603d80790062149c03880e711321fd443180a90141029e2ce8018814300c4293835300e2001452983bd072a3fc203dc083006101e60078a2d00e300c429380e7113221cc4048863000a159c038807b001e0d4c1ba8b1501a2460c34f869d03a2072446d8b1304264aec0048ac323524dec12187cb07fa475403c848d05fe053c1be407b8062149c07388990ace03fa038c0310a4e039c44c856701fe00c429390d501cd00c600780710062012407480e728c6227c6808b1680e3003c1b3403194b2003c51680e901ce227c3bc8049155200c416686c68063012400780e901ce226440488a3103e00c452982f501821fd489180ab10c602b496681d30396234455480bf113e1de405086c70d86012400780e711321fd40188a53224602ac46892cd03a6072c43180ad00e21f6c03d876d1552202434f824b1d4e029c0a940c1875e0f740be837a817f0b141d640ad8bd6042430540ab81f207fa054d123154e29cc28c91828063001427d80e90736332427584dd0061029e2d481fe814b0e6c1e740a3a27a0e148e2932705620c7204dd13d02ba138204cc547002502563ae8da70af6139401ec3851b4e062c82a803c81274e5c015408da03640b431a4085839e02aa000c001020d020600080c680ff000420f407d80021d6203bc0011fe501b60008ebc80d700048f9406980020d7a033c0011275019600083e680c700043ef405f80021fa202ec0011fed016e0008b0a80b30004898405782ca089a02acbff1632353455593731ab1012e3238b128017012c01a80050002002c34a8ff30df21bbc37b86fb09be0f12025c035009600642d480591146207c44c88090fea1f8400780e51002015402b8cd514e62bc45ac91f10e22001407a8497183e46849b682c9178a0ea408e4059864a1caa025c0350c8e015401a85f505a61a54025863280af2bc49608b5880ab194c01a403d80021f7c3ae8ff3238a0e841c2887d05ce03c42729491221a006498180930c7500d607480350026003c01e8c4a808b46f406a403d9622002c01e8cc30b1a035201ec045001619849808899112e228c3fa88090ffe207c59092af007a2e24388810517e101162af8cc2806b011401a852700a72e245098afb198501461b58ff0806b149c9eb8b891a961c4401a404f868a0012022c1010a4e2c42016d11b224607140164041838a) (q (ReplayFast.packedGroup 6 0x514c03540018092000400e80470076014403b86f5005d0006013800b0092003c032804500a2013c851873f00021294800925322ba04840018541200e132c1a3809b00aa02cc06c8217029208fc02f807b0369000e013850500ae0d340a4400180ca013c39f8747009201448518045004e002c039800d016a131c2658115014e4a3c0009315000e02440018013047601ba001c00300b601c2003c01b000d00360249085001a01f2039c4c921024cba032c07301b2012403c90070016514c03a800d004e01f4929819100c901f67d48f9307b23d0203cc077000901ce0248079077e01cc03b90a280f301d46aa94430a9a01de02385e280eb08ec03a80492146491a03ac047041501ae04f8fb6805f064c017403180a20012014cf05007d00860358004803700a4010801b006101ce019924680b3011c00240038006027402c406f801a3ea202dc059002e016a00ec01d0161000e045800280d70edc0014069803a1552032cdc70005016e00e853080b300748cf40539da2000a028d1550005013e89f8002809b15e4001404b8afa000a023c7550005011638d8002808700746164041803a307a01fc01d15a500f639a800280771cdc0014039803a312a01ac01d189d00ce1b88002806303b4089402f803a0f34256839b085900b6071943e80570d6c00140278caa000a012c569142500760028003008600ea00ac1cf1301004e00a80131dc602a47e440138142004c77240159f8a3b840558fc2801b048c0508d5480171934001c065001a013c00683a100721b0400180050eba125c01e92fd00a20b6c00a83a90d763a7c76240038016000c00683a1062a0014013803d25fa02541618375012d0036007800d000a1754016802500b20bd40158039007e00cc01882c90b52020c6ea8fff04821a6c40e801d24260f6c0e686c502fe22143f092d706563ada012c02b000600940e78030804b00ac001805905ea00b4345800b006a446c8e087f30096417439085fb006616a40418e0f0c0a01a41208025061601bc0de8dbb02960ea405692c928f500ae016802b0d1604cc39c800f00b200d400680e505ea000c01781c5223647043f9804b20ba1c842fd92772156052c02d8ea7048201d2016c00f00b200b4022800d01ca0bd4001804122cd0116016800f00b200e40188243001a0bd4022803f00a60072022c02d00961ab44398885237200fa01cc02b007100d60058033005600d401c403781061a2c056808f0dfa07c201ac065006e013401a8047007e00c48888db70b520904022800301063752026c03f008e00dc2ba806480570014019800f001a00ac02687f9105e16a4031806b0ca6000c8e48030809b194c00180592236073c026803080b3002c01b402b805600ca026c06b0b52018a015c6530cb602f2013c36b0079006607d808480170064044800a80331d1c05f868b004d002e03d873d0016021c05780b7017202ec703801900ee4b12005c39b0016044403c802b00e6024a015c083011d002e05f839b00161bf437f86f100b1002e015804d0736002c00c808f0e0202341c6400b805601341cd80bf00fa002c62993970102406c03f933481030e6c816807f219a0e3a03ec0bf07361c0480d8867260a09846998002809b01f4026402b817e03cc03c839b022205cc9cb80e3005501e603c8081011d02fe93b807b011316a401940719fa23f4c2cb8f34809b022400cc07b003100f63ae8071007a47141a983a1068a003c01d875d09d213ac01384e3026a0cec762804c817b005c001403d817a08e401e4097801a00c40e78096807b0e843ae857709c600f205ec2db253d028e7d980131f710196007800c807719741b6800f074200ec8e2838500c2028c03240a780de029a04bc02d001a00c404b80368163199c25684f2815b020c00c401388ba004a055c45f002502a62308012814b158400940a188b6004a04fc439002502762ac80128137162c2e740918b16201200cc5a10031023e2d180188113125400c4083893a0062040c4a1003101fe24c801880fb16f400c407b82c6006203cc509003101ce285801880df140c00c40638e76006202bc40717c901562e888e70b9d014e0e786470007000c6a6404d80060152025c0031aa5011e0019336808b000c92d403f8006316201cc0031ab500de0018bfe806b000c5ca40338006335a016c0031ab1009e00184fb263e353200ac2db05d20014016800505b60ba400a8003001e003416f8031006635340028cd70a8615ec0098311004e2ffa019c00305d6191c650403180062aaa016c00319ae003c2d4801500320e840e185030a164e0404d8584802b000c66b800f0b5200641d081c3273247ec2858599270100360018b188017167c00c4009817a02c2001c00901ca000a004c009002a284c0048003001a005400289551986520c07d85a900a600648a9904317e2071410d91b7249e0f1c016400980060394002803501ce22643fa800d00120c7c07a90ab0005002601a800b0006002409e90aa80130d6407388990fea00c4198800304da003400a87271d0601ac32f8619042600240d782050f961f0c0eb803307663b72018c12b000609b4006801508b201cc2bd948b1e8a3b7407a917f063e0bdc3c1803301ed002e00a811b03f9000e00280450062000c2d480370031000e018800d0006002c0e280390c12) (ReplayFast.packedGroup 4 0xcd2009c44d0ff10046288850f021a0c6a000c23d0001003611c8000801308cc0004007807a0002002c0330001000e0158001809200140038001009a012c8d18051001e00b40014007800a001c000804d001a005c00d8417000a009c00580510002013435a80091dbe514c051400d801a001c002802700160004025800f0022354450f8d4b1552006458b4011801a001c0028047004e002c02880010096013400886b500d21224033801d002603ec50c89fb130226d427b82f50049004e002800b003a009c02880010a86004c5518a810ade2a82009c005004e002c0288001009a47dc6768d43002600e200ec00500a20004026800f007e2c4c5168af900270b2404f8f94802300340038005004e002c028800100960134007801b00263ecc76f801110263ee4793820f01f604b401f92051459006e00385a9000a002c028800100964d7c01b4013801a001c0028047004e002c007800900da0ca443587e700261a74551803516262fdc0e7924880270004002804b001e2c545538a1d0032353a006c005008e0ecc030805c800f003c5788007000a011c00580530d6a187c745805c800f0014013800b00a2000402685431946330c5398ccb013e1c4c2b381b110a25142001d35f02e1000608580210062000400580350002010c02080990016))) (q (ReplayFast.packedGroup 3 0xbcc6a585e7003e009407d93c3109a005c008851a802b004c004800d0092042c0138003000a00644f3899f1422005c963913712f9004e00e8009001a042c0138003000a006400a8cc314262e2401c93c3226e008c0094015800600542f380210035005600b801501f6156c3708010802b005c8e7886b0ffa000c00289a1258244dc00a401d8216000c0028019003a02940148017239e21ac3fe89a10a2a40d2014c027000a284a012d13714dd007601380031986179c00e8021803e2d6200ec009001a006e89b8a72803301640138b1100da002c58980271622042c5788017239e21843ff800315721c540148ac305f2) (q (ReplayFast.packedGroup 2 0x3c013800b0006000466540038006001400c80011a862e3450c80172786029407d87f90ff616a4417884700c6146c36e80070c1e073c551400780b20172000c02700060064003805902160124000801d0f3e004c00a8009170e2d5407d8017010a017451f4009802a004c00e8009001a012408580270032) (ReplayFast.packedGroup 0 0x216)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36850 : (runProg 6 (evenMask 217) (s36850,get4 s36850 0) p36850).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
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
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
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
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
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
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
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
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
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
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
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
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h63 h64 h75 h78 h80 h84 h102 h104 h106 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s36850 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3574,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z938 u20 20),(R (R Z4882 u63 63) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u1 Z1672 1),(R Z5588 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2550 121),(R Z6320 u80 80),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3824,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1105,(R (R Z5284 u63 63) u127 127),Z1105,Z1105⟩,⟨(R u104 Z1862 104),Z5690,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2769,(R Z6554 u28 28),Z2769,Z2769⟩⟩,⟨⟨(R Z465 u14 14),Z4412,(R Z465 u14 14),(R Z465 u14 14)⟩,⟨(R u121 Z1265 121),(R (R Z5396 u63 63) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2105,Z5819,Z2105,Z2105⟩,⟨(R u121 Z2963 121),Z6894,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4783 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1478,(R (R Z5493 u63 63) u127 127),Z1478,Z1478⟩,⟨(R Z2290 u106 106),Z6000,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3351,(R Z7643 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3620,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1001 84),(R (R Z4903 u63 63) u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1734 u38 38),Z5618,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2637 u52 52),Z6392,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 Z305 7),Z3863,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1141 7),(R (R Z5302 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1914,(R Z5759 u106 106),Z1914,Z1914⟩,⟨Z2829,Z6602,Z2829,Z2829⟩⟩,⟨⟨(R u75 (R Z540 u67 67) 75),(R Z4567 u106 106),(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨Z1317,Z5425,Z1317,Z1317⟩,⟨Z2210,Z5835,Z2210,Z2210⟩,⟨(R u121 Z3059 121),Z7031,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z783,(R (R Z4812 u63 63) u127 127),Z783,Z783⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5518,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R Z2345 u110 110),Z6052,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3390,Z7714,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3668,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1023,(R (R Z5221 u63 63) u127 127),Z1023,Z1023⟩,⟨Z1789,Z5636,Z1789,Z1789⟩,⟨Z2665,Z6448,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z332 71),(R Z4213 u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1177,Z5333,Z1177,Z1177⟩,⟨(R u7 Z1995 7),(R Z5777 u106 106),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2878,Z6660,Z2878,Z2878⟩⟩,⟨⟨(R u75 Z581 75),Z4639,(R u75 Z581 75),(R u75 Z581 75)⟩,⟨(R u75 Z1377 75),Z5450,(R u75 Z1377 75),(R u75 Z1377 75)⟩,⟨Z2236,Z5855,Z2236,Z2236⟩,⟨(R u126 Z3197 126),(R (R Z7445 u28 28) u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z856 65),Z4832,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1582,(R Z5548 u106 106),Z1582,Z1582⟩,⟨Z2432,Z6120,Z2432,Z2432⟩,⟨Z3488,(R Z7765 u28 28),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z159,Z3775,Z159,Z159⟩,⟨Z1067,(R (R Z5257 u63 63) u127 127),Z1067,Z1067⟩,⟨Z1833,(R Z5666 u106 106),Z1833,Z1833⟩,⟨Z2719,Z6502,Z2719,Z2719⟩⟩,⟨⟨(R u1 Z396 1),Z4324,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u84 Z1220 84),(R Z5373 u106 106),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u104 Z2061 104),Z5799,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u57 Z2947 57),Z6848,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4716,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1432,Z5476,Z1432,Z1432⟩,⟨Z2257,Z5966,Z2257,Z2257⟩,⟨Z3318,Z7553,Z3318,Z3318⟩⟩,⟨⟨Z897,(R Z4862 u106 106),Z897,Z897⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5568,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u104 Z2497 104),Z6260,(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3591,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z943,Z4887,Z943,Z943⟩,⟨(R u65 Z1695 65),Z5594,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2570,(R Z6336 u80 80),Z2570,Z2570⟩⟩,⟨⟨Z247,Z3829,Z247,Z247⟩,⟨Z1114,Z5289,Z1114,Z1114⟩,⟨Z1885,(R (R Z5697 u63 63) u127 127),Z1885,Z1885⟩,⟨(R u126 Z2803 126),(R Z6566 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u78 Z477 78),Z4423,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u121 Z1274 121),Z5400,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2126 121),Z5823,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6900,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u75 (R u71 Z742 71) 75),Z4790,(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨Z1490,(R (R Z5498 u63 63) u127 127),Z1490,Z1490⟩,⟨(R Z2294 u106 106),Z6008,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3357,Z7656,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3637,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5199,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u102 Z1744 102),Z5622,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u116 Z2644 116),Z6408,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u7 Z315 7),Z3875,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1148 7),(R (R Z5311 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5765 u106 106),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2848,Z6618,Z2848,Z2848⟩⟩,⟨⟨(R u75 (R Z545 u67 67) 75),(R Z4579 u106 106),(R u75 (R Z545 u67 67) 75),(R u75 (R Z545 u67 67) 75)⟩,⟨Z1337,Z5431,Z1337,Z1337⟩,⟨(R u75 Z2219 75),Z5841,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7152,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z817 1),Z4818,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1553,Z5524,Z1553,Z1553⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z6062 u28 28),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3417,(R Z7733 u28 28),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3708,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1044,Z5226,Z1044,Z1044⟩,⟨Z1794,Z5640,Z1794,Z1794⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6460,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u7 Z336 7),Z4239,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1197,Z5343,Z1197,Z1197⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5781 u106 106),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u116 Z2909 116),Z6692,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R Z598 u80 80),Z4664,(R Z598 u80 80),(R Z598 u80 80)⟩,⟨Z1389,(R Z5464 u106 106),Z1389,Z1389⟩,⟨Z2245,(R (R Z5859 u63 63) u127 127),Z2245,Z2245⟩,⟨(R u126 Z3203 126),(R Z7475 u80 80),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z871,Z4836,Z871,Z871⟩,⟨Z1591,Z5554,Z1591,Z1591⟩,⟨(R Z2448 u127 127),(R Z6130 u28 28),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3498,Z7778,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3782,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1074,(R Z5271 u106 106),Z1074,Z1074⟩,⟨(R u116 Z1847 116),(R (R (R Z5671 u63 63) u106 106) u127 127),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6518,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z422 65),Z4344,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1225 84),(R Z5377 u106 106),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5803,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u121 Z2951 121),Z6862,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4731 u63 63) u127 127),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1436,Z5481,Z1436,Z1436⟩,⟨Z2261,Z5974,Z2261,Z2261⟩,⟨Z3322,(R Z7589 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u84 Z903 84),(R Z4866 u106 106),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1643,Z5572,Z1643,Z1643⟩,⟨(R u57 Z2512 57),Z6280,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3609,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z950 84),Z4891,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u65 Z1703 65),(R Z5609 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6360,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u78 Z287 78),Z3835,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1126,Z5293,Z1126,Z1126⟩,⟨(R Z1895 u38 38),(R (R Z5706 u63 63) u127 127),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z6574,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4432 u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u121 Z1280 121),(R (R Z5407 u63 63) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u46 Z2143 46),(R (R Z5827 u63 63) u127 127),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u57 Z3022 57),(R Z6994 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u75 (R u71 Z749 71) 75),(R (R Z4798 u63 63) u127 127),(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨Z1498,(R (R Z5505 u63 63) u127 127),Z1498,Z1498⟩,⟨(R u46 Z2300 46),Z6020,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3375,Z7682,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3649,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1010 84),Z5210,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1762 u106 106),Z5627,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u116 Z2649 116),Z6418,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z320 71),Z3999,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1163 71),Z5319,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5769 u106 106),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2863,Z6630,Z2863,Z2863⟩⟩,⟨⟨Z561,Z4599,Z561,Z561⟩,⟨Z1341,Z5437,Z1341,Z1341⟩,⟨Z2223,Z5847,Z2223,Z2223⟩,⟨Z3107,(R Z7356 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u1 Z827 1),Z4822,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1558,Z5529,Z1558,Z1558⟩,⟨Z2412,Z6076,Z2412,Z2412⟩,⟨Z3445,(R Z7744 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3718,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1051,Z5232,Z1051,Z1051⟩,⟨(R Z1814 u67 67),Z5647,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u116 Z2704 116),Z6472,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4249 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1205 u20 20),Z5349,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2018 71),(R (R (R Z5785 u63 63) u106 106) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u104 Z2914 104),Z6713,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z4689 u63 63) u127 127),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1424,(R Z5468 u106 106),Z1424,Z1424⟩,⟨Z2249,(R (R Z5867 u63 63) u127 127),Z2249,Z2249⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z7524 u28 28),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z883,Z4841,Z883,Z883⟩,⟨(R Z1603 u127 127),Z5559,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2452 u127 127),Z6168,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3505,Z7804,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3801,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1079,(R Z5275 u106 106),Z1079,Z1079⟩,⟨(R u104 Z1851 104),Z5675,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2748,Z6532,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z430 65),Z4375,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1235,(R (R (R Z5381 u63 63) u106 106) u127 127),Z1235,Z1235⟩,⟨(R u104 Z2074 104),Z5809,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u121 Z2955 121),(R Z6886 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),Z4772,(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨(R u84 Z1440 84),Z5485,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2275,Z5984,Z2275,Z2275⟩,⟨Z3326,(R Z7594 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z907,Z4870,Z907,Z907⟩,⟨(R Z1655 u80 80),(R (R Z5576 u63 63) u127 127),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u57 Z2525 57),(R Z6296 u80 80),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3615,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z997 84),(R (R Z4897 u63 63) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1715,(R Z5613 u106 106),Z1715,Z1715⟩,⟨Z2613,Z6374,Z2613,Z2613⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),Z3859,(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨(R u7 Z1132 7),(R (R Z5297 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u102 Z1902 102),(R Z5755 u106 106),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6588,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u75 Z526 75),Z4464,(R u75 Z526 75),(R u75 Z526 75)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5417 u63 63) u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2154 46),(R (R Z5831 u63 63) u127 127),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z3046 121),Z7005,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z777,Z4806,Z777,Z777⟩,⟨(R u126 Z1535 126),(R Z5511 u106 106),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2334,Z6032,Z2334,Z2334⟩,⟨Z3384,(R Z7696 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3661,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5215,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1773,(R (R Z5631 u63 63) u127 127),Z1773,Z1773⟩,⟨Z2656,Z6428,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4047 u63 63) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1171 71),(R (R Z5326 u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1977,(R (R (R Z5773 u63 63) u106 106) u127 127),Z1977,Z1977⟩,⟨Z2874,Z6642,Z2874,Z2874⟩⟩,⟨⟨(R u75 Z574 75),Z4632,(R u75 Z574 75),(R u75 Z574 75)⟩,⟨(R u75 Z1370 75),(R Z5444 u106 106),(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨(R u75 Z2230 75),(R (R Z5851 u63 63) u127 127),(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7379,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4828 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1577 u63 63),(R Z5544 u106 106),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2427 u63 63),Z6100,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3469,(R Z7753 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3752,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1058,(R (R Z5246 u63 63) u127 127),Z1058,Z1058⟩,⟨Z1818,(R (R Z5652 u63 63) u127 127),Z1818,Z1818⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6492,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4291,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1212,Z5355,Z1212,Z1212⟩,⟨(R u71 Z2023 71),Z5794,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2939 57),Z6817,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u78 Z626 78),(R (R Z4707 u63 63) u127 127),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u84 Z1428 84),(R (R (R Z5472 u63 63) u106 106) u127 127),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2253,(R (R Z5871 u63 63) u127 127),Z2253,Z2253⟩,⟨(R u126 Z3304 126),Z7538,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u84 Z891 84),Z4847,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1614,Z5564,Z1614,Z1614⟩,⟨Z2461,Z6248,Z2461,Z2461⟩,⟨Z3521,Z7837,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3809,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5279,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u116 (R u104 Z1856 104) 116),Z5681,(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,⟨Z2761,(R Z6542 u28 28),Z2761,Z2761⟩⟩,⟨⟨Z450,Z4392,Z450,Z450⟩,⟨(R u57 Z1248 57),(R (R Z5389 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2089 57),Z5814,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2959 121),Z6890,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),Z4778,(R (R (R u78 Z704 78) u80 80) u110 110),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5489,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2285,(R Z5992 u28 28),Z2285,Z2285⟩,⟨Z3335,Z7611,Z3335,Z3335⟩⟩,⟨⟨Z915,Z4874,Z915,Z915⟩,⟨Z1659,Z5581,Z1659,Z1659⟩,⟨(R u121 Z2542 121),(R (R Z6310 u28 28) u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3575,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z940 u20 20),Z4883,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u65 Z1689 65),Z5589,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2551 121),(R Z6322 u80 80),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3826,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1107,Z5285,Z1107,Z1107⟩,⟨(R u116 (R u104 Z1863 104) 116),Z5691,(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,⟨Z2770,(R Z6556 u28 28),Z2770,Z2770⟩⟩,⟨⟨(R u78 Z467 78),Z4416,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u121 Z1268 121),Z5397,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2121 121),Z5820,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2964 121),Z6895,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z719 7),Z4784,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1484,Z5494,Z1484,Z1484⟩,⟨(R Z2291 u106 106),Z6002,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3352,(R Z7645 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3632,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1002 84),Z5193,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1735 u38 38),Z5619,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 Z2640 116),Z6400,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u7 Z306 7),Z3864,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1143 7),(R (R Z5306 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1923,(R (R (R Z5760 u63 63) u106 106) u127 127),Z1923,Z1923⟩,⟨Z2832,Z6606,Z2832,Z2832⟩⟩,⟨⟨(R u75 (R Z541 u67 67) 75),(R Z4575 u106 106),(R u75 (R Z541 u67 67) 75),(R u75 (R Z541 u67 67) 75)⟩,⟨Z1322,Z5427,Z1322,Z1322⟩,⟨(R Z2212 u11 11),(R (R Z5836 u63 63) u127 127),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨(R u121 Z3060 121),(R Z7097 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z784 u14 14),Z4814,(R Z784 u14 14),(R Z784 u14 14)⟩,⟨(R u126 Z1544 126),(R (R Z5520 u63 63) u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2346 u110 110),Z6056,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3412,Z7719,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3670,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1032,Z5222,Z1032,Z1032⟩,⟨Z1790,(R (R Z5637 u63 63) u127 127),Z1790,Z1790⟩,⟨(R u116 Z2694 116),Z6452,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4215 u106 106),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1182,(R (R Z5339 u63 63) u127 127),Z1182,Z1182⟩,⟨(R u7 Z1996 7),(R (R (R Z5778 u63 63) u106 106) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),Z6664,(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u75 Z582 75),Z4644,(R u75 Z582 75),(R u75 Z582 75)⟩,⟨(R u75 Z1379 75),Z5451,(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨Z2242,(R (R Z5856 u63 63) u127 127),Z2242,Z2242⟩,⟨(R u126 Z3199 126),(R (R Z7446 u28 28) u80 80),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z859,Z4833,Z859,Z859⟩,⟨Z1584,(R Z5549 u106 106),Z1584,Z1584⟩,⟨Z2434,Z6124,Z2434,Z2434⟩,⟨Z3489,Z7769,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3776,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1070,(R Z5268 u106 106),Z1070,Z1070⟩,⟨(R Z1842 u52 52),(R Z5668 u106 106),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2732,Z6506,Z2732,Z2732⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R Z4329 u106 106),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R u84 Z1221 84),(R Z5374 u106 106),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u104 (R u102 Z2067 102) 104),Z5800,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6849,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4719 u63 63) u127 127),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1433,Z5477,Z1433,Z1433⟩,⟨Z2258,Z5968,Z2258,Z2258⟩,⟨Z3319,(R Z7568 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z899,(R Z4863 u106 106),Z899,Z899⟩,⟨Z1634,Z5569,Z1634,Z1634⟩,⟨(R (R Z2503 u80 80) u110 110),Z6264,(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3593,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z944 84),(R (R Z4888 u63 63) u127 127),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u65 Z1698 65),Z5596,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6340 u80 80),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R Z268 u14 14),Z3830,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1123,Z5290,Z1123,Z1123⟩,⟨Z1888,Z5698,Z1888,Z1888⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z6568 u28 28),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u78 Z478 78),Z4424,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u121 Z1276 121),Z5401,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2128 121),Z5824,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3018,(R Z6961 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z745 71),Z4792,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1495,Z5500,Z1495,Z1495⟩,⟨Z2295,Z6014,Z2295,Z2295⟩,⟨Z3359,Z7667,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3642,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5201,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u102 Z1750 102),Z5623,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u116 Z2645 116),(R Z6410 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u7 Z316 7),Z3881,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1149 7),(R (R Z5312 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u102 Z1957 102),(R Z5766 u106 106),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2850 u63 63),Z6620,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z546,(R Z4580 u106 106),Z546,Z546⟩,⟨Z1338,(R Z5433 u106 106),Z1338,Z1338⟩,⟨Z2220,(R (R Z5842 u63 63) u127 127),Z2220,Z2220⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7159,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z819 1),Z4819,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1554,Z5525,Z1554,Z1554⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6068,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3437,(R Z7734 u28 28),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3713,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1046,Z5227,Z1046,Z1046⟩,⟨Z1805,(R (R Z5642 u63 63) u127 127),Z1805,Z1805⟩,⟨(R u116 Z2700 116),Z6464,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u7 Z337 7),Z4240,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1198,Z5344,Z1198,Z1198⟩,⟨(R u104 (R u71 Z2012 71) 104),(R (R (R Z5782 u63 63) u106 106) u127 127),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u116 (R u104 Z2910 104) 116),Z6698,(R u116 (R u104 Z2910 104) 116),(R u116 (R u104 Z2910 104) 116)⟩⟩,⟨⟨Z599,(R (R Z4672 u63 63) u127 127),Z599,Z599⟩,⟨Z1421,(R Z5465 u106 106),Z1421,Z1421⟩,⟨Z2246,(R (R Z5861 u63 63) u127 127),Z2246,Z2246⟩,⟨(R u126 Z3204 126),(R Z7491 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z873,(R (R Z4837 u63 63) u127 127),Z873,Z873⟩,⟨Z1600,Z5555,Z1600,Z1600⟩,⟨Z2449,(R Z6132 u28 28),Z2449,Z2449⟩,⟨Z3500,Z7783,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3783,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1075,(R Z5272 u106 106),Z1075,Z1075⟩,⟨Z1848,Z5672,Z1848,Z1848⟩,⟨(R (R Z2743 u54 54) u61 61),Z6520,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),Z4357,(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R u84 Z1226 84),(R Z5378 u106 106),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5804,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u121 Z2952 121),Z6868,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4732 u63 63) u127 127),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u84 Z1437 84),Z5482,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2262,Z5978,Z2262,Z2262⟩,⟨Z3323,(R Z7590 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u84 Z904 84),(R (R (R Z4867 u63 63) u106 106) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1650,Z5573,Z1650,Z1650⟩,⟨(R u57 Z2515 57),Z6284,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3610,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z952 84),(R (R Z4893 u63 63) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u65 Z1704 65),(R Z5610 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2590 116),(R Z6362 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),Z3837,(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨Z1127,Z5294,Z1127,Z1127⟩,⟨Z1897,(R (R Z5707 u63 63) u127 127),Z1897,Z1897⟩,⟨(R u126 Z2813 126),Z6576,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u75 Z522 75),Z4435,(R u75 Z522 75),(R u75 Z522 75)⟩,⟨Z1282,(R (R Z5411 u63 63) u127 127),Z1282,Z1282⟩,⟨(R u46 Z2147 46),Z5828,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u57 Z3032 57),(R Z6995 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z751 71),Z4801,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1499,(R (R Z5507 u63 63) u127 127),Z1499,Z1499⟩,⟨(R u46 Z2302 46),Z6026,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3376,(R Z7689 u28 28),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3651,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5212 u106 106),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1765,Z5628,Z1765,Z1765⟩,⟨Z2651,Z6420,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z321 71),Z4027,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1165 71),Z5320,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5770 u106 106),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z2864,Z6632,Z2864,Z2864⟩⟩,⟨⟨Z564,Z4611,Z564,Z564⟩,⟨(R Z1363 u28 28),Z5438,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u75 Z2224 75),Z5848,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3116,(R Z7358 u28 28),Z3116,Z3116⟩⟩,⟨⟨(R u65 Z843 65),Z4823,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1559,(R (R Z5531 u63 63) u127 127),Z1559,Z1559⟩,⟨Z2423,Z6080,Z2423,Z2423⟩,⟨Z3446,(R Z7747 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3719,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1053,(R (R Z5234 u63 63) u127 127),Z1053,Z1053⟩,⟨(R Z1815 u67 67),Z5648,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6478,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4251 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1207 u20 20),(R (R Z5351 u63 63) u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u71 Z2019 71),(R Z5786 u106 106),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u116 (R u104 Z2916 104) 116),(R Z6786 u80 80),(R u116 (R u104 Z2916 104) 116),(R u116 (R u104 Z2916 104) 116)⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z4691 u63 63) u127 127),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u84 Z1425 84),(R Z5469 u106 106),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2250,(R (R Z5868 u63 63) u127 127),Z2250,Z2250⟩,⟨(R u126 Z3301 126),(R Z7527 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z884,Z4842,Z884,Z884⟩,⟨(R Z1604 u127 127),Z5560,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2453 u127 127),(R Z6236 u80 80),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3506,Z7812,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3803,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1082,(R (R (R Z5276 u63 63) u106 106) u127 127),Z1082,Z1082⟩,⟨(R u116 Z1852 116),Z5676,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2749,(R Z6534 u28 28),Z2749,Z2749⟩⟩,⟨⟨(R u65 Z431 65),(R Z4383 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1239 57),Z5382,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u104 Z2081 104),(R (R Z5810 u63 63) u127 127),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u121 Z2956 121),Z6887,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),(R Z4774 u106 106),(R (R (R u78 Z701 78) u80 80) u110 110),(R (R (R u78 Z701 78) u80 80) u110 110)⟩,⟨Z1443,Z5486,Z1443,Z1443⟩,⟨Z2276,Z5986,Z2276,Z2276⟩,⟨Z3327,(R Z7596 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z908,Z4871,Z908,Z908⟩,⟨(R Z1656 u80 80),Z5577,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u121 Z2535 121),(R Z6300 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3616,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z998 84),Z4898,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1720,(R Z5614 u106 106),Z1720,Z1720⟩,⟨Z2632,Z6376,Z2632,Z2632⟩⟩,⟨⟨(R u102 Z292 102),Z3860,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u7 Z1135 7),Z5299,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u102 Z1903 102),(R Z5756 u106 106),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2825,Z6592,Z2825,Z2825⟩⟩,⟨⟨(R u75 Z529 75),(R (R Z4467 u63 63) u127 127),(R u75 Z529 75),(R u75 Z529 75)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5421 u106 106),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2160 u58 58),Z5832,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z3047 121),Z7016,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z779 u14 14),Z4807,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5513,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨Z2336,Z6040,Z2336,Z2336⟩,⟨Z3385,Z7701,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3663,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5216,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1782,Z5632,Z1782,Z1782⟩,⟨Z2657,Z6434,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z326 71),Z4191,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1172 71),Z5327,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1990 7),(R Z5774 u106 106),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2875 u127 127),Z6644,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u75 Z575 75),Z4633,(R u75 Z575 75),(R u75 Z575 75)⟩,⟨Z1372,Z5447,Z1372,Z1372⟩,⟨(R u75 Z2233 75),(R (R Z5852 u63 63) u127 127),(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7384,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z851 65),Z4829,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1579 u63 63),(R Z5545 u106 106),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2428,Z6108,Z2428,Z2428⟩,⟨Z3470,(R Z7755 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3754,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1060,(R Z5248 u106 106),Z1060,Z1060⟩,⟨Z1820,(R Z5663 u106 106),Z1820,Z1820⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z6494 u28 28),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4309 u63 63) u127 127),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u84 Z1213 84),Z5358,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u104 (R u102 Z2057 102) 104),(R (R Z5795 u63 63) u127 127),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u57 Z2941 57),Z6832,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u78 Z628 78),Z4709,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u84 Z1429 84),Z5473,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2254,(R (R Z5872 u63 63) u127 127),Z2254,Z2254⟩,⟨(R u126 Z3305 126),Z7545,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u84 Z892 84),(R (R Z4848 u63 63) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5565 u63 63) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u46 Z2467 46),Z6252,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3524,Z7850,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3821,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5281,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u104 Z1857 104),Z5685,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2764,(R Z6544 u28 28),Z2764,Z2764⟩⟩,⟨⟨Z456,Z4399,Z456,Z456⟩,⟨(R u57 Z1250 57),Z5393,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2095 57),(R (R Z5815 u63 63) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2960 121),(R Z6891 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z705,Z4780,Z705,Z705⟩,⟨(R (R Z1470 u30 30) u61 61),Z5490,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2286,Z5994,Z2286,Z2286⟩,⟨Z3337,Z7612,Z3337,Z3337⟩⟩,⟨⟨Z917,(R (R Z4875 u63 63) u127 127),Z917,Z917⟩,⟨(R u1 Z1663 1),(R (R Z5583 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2544 121),(R (R Z6312 u28 28) u80 80),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3579,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z941 u20 20),Z4884,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u65 Z1692 65),Z5591,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2556,(R Z6324 u80 80),Z2556,Z2556⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3827,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1108,Z5286,Z1108,Z1108⟩,⟨(R u116 Z1864 116),(R (R Z5692 u63 63) u127 127),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2771,(R Z6558 u28 28),Z2771,Z2771⟩⟩,⟨⟨Z469,(R (R Z4419 u63 63) u127 127),Z469,Z469⟩,⟨(R u121 Z1270 121),Z5398,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2123 121),Z5821,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6897,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4786,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1485,Z5495,Z1485,Z1485⟩,⟨(R Z2292 u106 106),Z6004,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3353,(R Z7648 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3633,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5196,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R Z1737 u38 38),Z5620,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 Z2642 116),Z6404,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u7 Z309 7),Z3866,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1145 7),Z5308,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5762 u106 106),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2837,Z6614,Z2837,Z2837⟩⟩,⟨⟨(R u75 (R Z543 u67 67) 75),(R Z4576 u106 106),(R u75 (R Z543 u67 67) 75),(R u75 (R Z543 u67 67) 75)⟩,⟨Z1328,Z5428,Z1328,Z1328⟩,⟨(R Z2213 u11 11),(R (R Z5837 u63 63) u127 127),(R Z2213 u11 11),(R Z2213 u11 11)⟩,⟨(R Z3069 u127 127),(R Z7133 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z811,(R Z4816 u106 106),Z811,Z811⟩,⟨(R u126 (R u78 Z1545 78) 126),(R Z5522 u106 106),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨Z2347,Z6058,Z2347,Z2347⟩,⟨Z3413,Z7727,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3699,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1034,Z5223,Z1034,Z1034⟩,⟨Z1791,Z5638,Z1791,Z1791⟩,⟨(R u116 Z2695 116),(R Z6454 u28 28),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z334,Z4223,Z334,Z334⟩,⟨Z1191,Z5340,Z1191,Z1191⟩,⟨(R u7 Z1997 7),(R Z5779 u106 106),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6672,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z587,(R (R Z4647 u63 63) u127 127),Z587,Z587⟩,⟨(R u75 Z1384 75),Z5452,(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨Z2243,Z5857,Z2243,Z2243⟩,⟨(R u126 Z3200 126),(R (R Z7449 u28 28) u80 80),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z864,Z4834,Z864,Z864⟩,⟨Z1585,(R (R (R Z5550 u63 63) u106 106) u127 127),Z1585,Z1585⟩,⟨Z2438,Z6126,Z2438,Z2438⟩,⟨Z3491,Z7772,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z163,Z3778,Z163,Z163⟩,⟨Z1072,(R Z5269 u106 106),Z1072,Z1072⟩,⟨(R (R Z1844 u40 40) u52 52),(R Z5669 u106 106),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨Z2735,Z6508,Z2735,Z2735⟩⟩,⟨⟨(R u65 Z418 65),(R Z4331 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1222,(R Z5375 u106 106),Z1222,Z1222⟩,⟨(R u104 (R u102 Z2068 102) 104),(R (R Z5801 u63 63) u127 127),(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u121 Z2949 121),Z6852,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z641,(R (R Z4720 u63 63) u127 127),Z641,Z641⟩,⟨(R u84 Z1434 84),Z5478,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2259,(R Z5970 u80 80),Z2259,Z2259⟩,⟨Z3320,(R Z7578 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u84 Z901 84),(R Z4864 u106 106),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1637,Z5570,Z1637,Z1637⟩,⟨Z2507,Z6268,Z2507,Z2507⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3594,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z945 84),Z4889,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u65 Z1700 65),(R (R Z5597 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6348 u80 80),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z3832,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1124,(R (R Z5291 u63 63) u127 127),Z1124,Z1124⟩,⟨(R Z1893 u38 38),(R (R Z5701 u63 63) u127 127),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u126 Z2807 126),Z6570,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z480,(R Z4429 u106 106),Z480,Z480⟩,⟨(R u121 Z1277 121),(R (R Z5402 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2131 u106 106),Z5825,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z3020 57),(R Z6972 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z746 71),Z4794,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1496,(R (R Z5502 u63 63) u127 127),Z1496,Z1496⟩,⟨(R u46 Z2297 46),Z6016,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3372,Z7669,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z35,Z3644,Z35,Z35⟩,⟨(R u84 Z1008 84),(R (R Z5207 u63 63) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u102 Z1751 102),(R (R Z5624 u63 63) u127 127),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u116 Z2646 116),(R Z6412 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u7 Z317 7),Z3983,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1158 71),(R Z5317 u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u102 Z1960 102),(R (R (R Z5767 u63 63) u106 106) u127 127),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2851 u63 63),Z6626,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z557,(R Z4584 u106 106),Z557,Z557⟩,⟨Z1339,Z5434,Z1339,Z1339⟩,⟨Z2221,Z5843,Z2221,Z2221⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7322 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z823 1),Z4820,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1555,Z5527,Z1555,Z1555⟩,⟨Z2401,Z6070,Z2401,Z2401⟩,⟨Z3441,(R Z7737 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3715,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1049,Z5230,Z1049,Z1049⟩,⟨Z1808,Z5643,Z1808,Z1808⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6466,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u7 Z339 7),Z4244,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1202,Z5345,Z1202,Z1202⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5783 u106 106),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u104 Z2912 104),Z6700,(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨Z615,Z4679,Z615,Z615⟩,⟨(R u84 Z1422 84),(R Z5466 u106 106),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2247,(R (R Z5862 u63 63) u127 127),Z2247,Z2247⟩,⟨(R u126 Z3206 126),Z7500,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z881,(R Z4839 u106 106),Z881,Z881⟩,⟨(R Z1601 u127 127),Z5556,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R Z2450 u127 127),Z6142,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3501,Z7791,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3787,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1076,(R Z5273 u106 106),Z1076,Z1076⟩,⟨(R u104 Z1849 104),Z5673,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6524,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),Z4364,(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨Z1228,(R Z5379 u106 106),Z1228,Z1228⟩,⟨(R u104 (R u102 Z2072 102) 104),(R (R Z5806 u63 63) u127 127),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u121 Z2953 121),Z6873,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u78 Z686 78),Z4769,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u84 Z1438 84),Z5483,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2264,Z5980,Z2264,Z2264⟩,⟨Z3324,(R Z7591 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u84 Z905 84),Z4868,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1653 u80 80),Z5574,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u57 Z2518 57),Z6292,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3613,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z958,Z4895,Z958,Z958⟩,⟨Z1706,(R Z5611 u106 106),Z1706,Z1706⟩,⟨(R u116 Z2602 116),Z6368,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u102 Z289 102),Z3854,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1128,Z5295,Z1128,Z1128⟩,⟨(R u102 Z1899 102),(R Z5753 u106 106),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6580,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u75 Z523 75),Z4444,(R u75 Z523 75),(R u75 Z523 75)⟩,⟨Z1288,(R (R Z5414 u63 63) u127 127),Z1288,Z1288⟩,⟨(R u46 Z2149 46),Z5829,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u57 Z3033 57),(R Z6997 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z764,(R Z4803 u106 106),Z764,Z764⟩,⟨(R u126 Z1530 126),(R (R Z5508 u63 63) u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u46 Z2304 46),Z6028,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3378,(R Z7690 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3656,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5213,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1767,Z5629,Z1767,Z1767⟩,⟨Z2652,Z6422,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z322 71),Z4035,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1167 71),Z5321,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u102 Z1969 102),(R Z5771 u106 106),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2872 u127 127),Z6638,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R (R Z569 u11 11) u28 28),(R (R Z4620 u63 63) u127 127),(R (R Z569 u11 11) u28 28),(R (R Z569 u11 11) u28 28)⟩,⟨(R (R Z1364 u11 11) u28 28),Z5440,(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨(R u75 Z2225 75),(R (R Z5849 u63 63) u127 127),(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨(R u116 Z3117 116),Z7373,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4825 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1565,(R Z5542 u106 106),Z1565,Z1565⟩,⟨(R Z2425 u63 63),Z6086,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3447,(R Z7748 u28 28),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3725,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1054,(R Z5237 u106 106),Z1054,Z1054⟩,⟨(R Z1816 u67 67),(R (R Z5649 u63 63) u127 127),(R Z1816 u67 67),(R Z1816 u67 67)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6480,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4275 u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1209 84),(R Z5353 u106 106),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2021 71),(R (R (R Z5787 u63 63) u106 106) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u116 (R u104 Z2921 104) 116),Z6805,(R u116 (R u104 Z2921 104) 116),(R u116 (R u104 Z2921 104) 116)⟩⟩,⟨⟨(R Z623 u14 14),(R (R Z4692 u63 63) u127 127),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1426,(R Z5470 u106 106),Z1426,Z1426⟩,⟨Z2251,Z5869,Z2251,Z2251⟩,⟨(R u126 Z3302 126),(R Z7530 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z885 u20 20),Z4844,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1605 u127 127),Z5562,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2454,Z6240,Z2454,Z2454⟩,⟨Z3517,Z7819,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3805,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1088,Z5277,Z1088,Z1088⟩,⟨(R u116 Z1854 116),Z5678,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2757,(R Z6536 u28 28),Z2757,Z2757⟩⟩,⟨⟨Z440,Z4387,Z440,Z440⟩,⟨(R u57 Z1242 57),Z5383,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2083,Z5811,Z2083,Z2083⟩,⟨(R u121 Z2957 121),Z6888,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),Z4775,(R (R (R u78 Z702 78) u80 80) u110 110),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,⟨Z1447,(R (R Z5487 u63 63) u127 127),Z1447,Z1447⟩,⟨Z2277,Z5988,Z2277,Z2277⟩,⟨Z3328,Z7601,Z3328,Z3328⟩⟩,⟨⟨Z909,Z4872,Z909,Z909⟩,⟨(R Z1657 u80 80),Z5578,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u121 Z2538 121),(R Z6304 u80 80),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3617,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z999 84),(R (R Z4900 u63 63) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1726,(R Z5615 u106 106),Z1726,Z1726⟩,⟨(R Z2634 u52 52),Z6380,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),Z3861,(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨(R u7 Z1137 7),Z5300,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u102 Z1905 102),(R Z5757 u106 106),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2826,Z6598,Z2826,Z2826⟩⟩,⟨⟨(R u75 Z535 75),(R (R Z4511 u63 63) u127 127),(R u75 Z535 75),(R u75 Z535 75)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5422,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2189,Z5833,Z2189,Z2189⟩,⟨(R u121 Z3048 121),Z7018,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z780 u14 14),Z4809,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u126 Z1539 126),Z5514,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2342 u110 110),(R Z6044 u80 80),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3386,Z7704,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3665,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5218,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1787,Z5633,Z1787,Z1787⟩,⟨Z2658,Z6436,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z330 71),Z4192,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1174 71),(R Z5330 u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1992 7),(R Z5775 u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2876 u127 127),Z6652,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u75 Z576 75),Z4635,(R u75 Z576 75),(R u75 Z576 75)⟩,⟨(R u75 Z1373 75),Z5448,(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨(R u75 Z2234 75),Z5853,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z7413 u28 28) u80 80),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z853 65),Z4830,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1580,(R Z5546 u106 106),Z1580,Z1580⟩,⟨Z2429,Z6114,Z2429,Z2429⟩,⟨Z3471,(R Z7758 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3756,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1062,Z5249,Z1062,Z1062⟩,⟨Z1822,(R Z5664 u106 106),Z1822,Z1822⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z6496 u28 28),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨Z387,(R (R Z4311 u63 63) u127 127),Z387,Z387⟩,⟨(R u84 Z1215 84),Z5360,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5796,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u57 Z2945 57),(R Z6844 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u78 Z629 78),Z4711,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1430,Z5474,Z1430,Z1430⟩,⟨Z2255,Z5954,Z2255,Z2255⟩,⟨(R u126 Z3306 126),Z7546,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u84 Z894 84),(R Z4859 u106 106),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5566,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u104 Z2485 104),(R Z6254 u28 28),(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3525⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3822,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5282,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u116 Z1858 116),(R (R Z5686 u63 63) u127 127),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2766,(R Z6546 u28 28),Z2766,Z2766⟩⟩,⟨⟨Z460,Z4407,Z460,Z460⟩,⟨(R u57 Z1251 57),Z5394,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u57 Z2097 57),(R (R Z5816 u63 63) u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2961 121),Z6892,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z707 7),Z4781,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5491,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2287,Z5996,Z2287,Z2287⟩,⟨Z3339,Z7617,Z3339,Z3339⟩⟩,⟨⟨Z932,Z4877,Z932,Z932⟩,⟨(R u1 Z1666 1),(R (R Z5585 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2547 121),(R Z6316 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3589,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z942 u20 20),Z4886,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u65 Z1694 65),Z5593,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2560,(R Z6328 u80 80),Z2560,Z2560⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3828,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1110,Z5288,Z1110,Z1110⟩,⟨Z1871,Z5694,Z1871,Z1871⟩,⟨(R u126 Z2800 126),(R Z6560 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4420 u63 63) u127 127),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u121 Z1271 121),Z5399,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2125 121),(R (R Z5822 u63 63) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6898,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4789 u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1487,Z5496,Z1487,Z1487⟩,⟨Z2293,Z6006,Z2293,Z2293⟩,⟨Z3355,(R Z7651 u28 28),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3635,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1004 84),(R Z5198 u106 106),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u102 Z1739 102),Z5621,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u116 Z2643 116),Z6406,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u7 Z312 7),Z3868,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1146 7),(R (R Z5309 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5764 u106 106),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2838,Z6616,Z2838,Z2838⟩⟩,⟨⟨(R u75 (R Z544 u67 67) 75),(R Z4577 u106 106),(R u75 (R Z544 u67 67) 75),(R u75 (R Z544 u67 67) 75)⟩,⟨Z1336,(R (R Z5430 u63 63) u127 127),Z1336,Z1336⟩,⟨Z2217,Z5839,Z2217,Z2217⟩,⟨Z3071,(R Z7136 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z814 1),Z4817,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5523,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6060,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3415,Z7729,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3703,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1038,(R Z5225 u106 106),Z1038,Z1038⟩,⟨Z1793,Z5639,Z1793,Z1793⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6456 u28 28),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u7 Z335 7),Z4236,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1196,(R Z5342 u106 106),Z1196,Z1196⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5780 u106 106),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),Z6690,(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z588,(R (R Z4648 u63 63) u127 127),Z588,Z588⟩,⟨(R u75 Z1386 75),(R (R Z5453 u63 63) u127 127),(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨Z2244,Z5858,Z2244,Z2244⟩,⟨(R u126 Z3201 126),(R Z7468 u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z869,Z4835,Z869,Z869⟩,⟨Z1590,Z5553,Z1590,Z1590⟩,⟨Z2440,Z6128,Z2440,Z2440⟩,⟨Z3495,Z7776,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3780,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1073,(R Z5270 u106 106),Z1073,Z1073⟩,⟨(R u104 Z1845 104),(R Z5670 u106 106),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6512,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4332 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1224,(R Z5376 u106 106),Z1224,Z1224⟩,⟨(R u104 (R u102 Z2069 102) 104),Z5802,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u121 Z2950 121),Z6855,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z651,(R (R Z4727 u63 63) u127 127),Z651,Z651⟩,⟨(R u84 Z1435 84),(R (R Z5480 u63 63) u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2260,(R Z5972 u80 80),Z2260,Z2260⟩,⟨Z3321,(R Z7588 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u84 Z902 84),(R Z4865 u106 106),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1641,(R (R Z5571 u63 63) u127 127),Z1641,Z1641⟩,⟨(R u57 Z2509 57),Z6272,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3608,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z948 84),Z4890,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u65 Z1701 65),(R Z5608 u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6352,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R Z270 u38 38),Z3833,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1125,Z5292,Z1125,Z1125⟩,⟨(R Z1894 u38 38),(R (R Z5704 u63 63) u127 127),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u126 Z2809 126),Z6572,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u78 Z483 78),(R Z4431 u106 106),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u121 Z1279 121),Z5405,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u46 Z2141 46),Z5826,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u57 Z3021 57),(R Z6992 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u75 (R u71 Z748 71) 75),Z4796,(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨Z1497,Z5503,Z1497,Z1497⟩,⟨(R u46 Z2299 46),Z6018,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3373,Z7674,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3645,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5208,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u102 Z1757 102),Z5625,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u116 Z2647 116),Z6416,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u71 Z318 71),Z3995,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1161 71),Z5318,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5768 u106 106),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z2855,Z6628,Z2855,Z2855⟩⟩,⟨⟨Z559,(R (R (R Z4587 u63 63) u106 106) u127 127),Z559,Z559⟩,⟨Z1340,Z5436,Z1340,Z1340⟩,⟨(R u75 Z2222 75),(R (R Z5846 u63 63) u127 127),(R u75 Z2222 75),(R u75 Z2222 75)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7333 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z825 1),Z4821,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1556,Z5528,Z1556,Z1556⟩,⟨Z2402,Z6074,Z2402,Z2402⟩,⟨Z3443,(R Z7740 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3716,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1050,Z5231,Z1050,Z1050⟩,⟨(R Z1813 u67 67),(R (R Z5646 u63 63) u127 127),(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u116 (R u84 Z2702 84) 116),Z6468,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u7 Z340 7),Z4248,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1203 u20 20),Z5347,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2016 71),(R Z5784 u106 106),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2913,Z6708,Z2913,Z2913⟩⟩,⟨⟨Z618,Z4683,Z618,Z618⟩,⟨Z1423,(R Z5467 u106 106),Z1423,Z1423⟩,⟨Z2248,(R (R Z5865 u63 63) u127 127),Z2248,Z2248⟩,⟨(R u126 Z3208 126),(R Z7522 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z882,Z4840,Z882,Z882⟩,⟨(R Z1602 u127 127),(R (R Z5558 u63 63) u127 127),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R Z2451 u127 127),Z6160,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3503,Z7793,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3789,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1077,(R Z5274 u106 106),Z1077,Z1077⟩,⟨(R u116 (R u104 Z1850 104) 116),Z5674,(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,⟨Z2746,Z6530,Z2746,Z2746⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),Z4369,(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨Z1232,(R Z5380 u106 106),Z1232,Z1232⟩,⟨(R u104 Z2073 104),Z5807,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u121 Z2954 121),Z6885,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u78 Z695 78),Z4770,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1439,Z5484,Z1439,Z1439⟩,⟨Z2274,Z5982,Z2274,Z2274⟩,⟨Z3325,(R Z7593 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u84 Z906 84),Z4869,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1654,Z5575,Z1654,Z1654⟩,⟨(R u57 Z2524 57),(R Z6294 u80 80),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3614,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z969 u67 67),Z4896,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1712,(R Z5612 u106 106),Z1712,Z1712⟩,⟨Z2611,Z6370,Z2611,Z2611⟩⟩,⟨⟨(R u78 Z290 78),Z3858,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1129,Z5296,Z1129,Z1129⟩,⟨(R u102 Z1900 102),(R Z5754 u106 106),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u126 Z2816 126),Z6586,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u75 Z525 75),Z4447,(R u75 Z525 75),(R u75 Z525 75)⟩,⟨Z1296,(R (R Z5416 u63 63) u127 127),Z1296,Z1296⟩,⟨Z2151,Z5830,Z2151,Z2151⟩,⟨(R u57 Z3034 57),(R Z7000 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z775,Z4804,Z775,Z775⟩,⟨(R u126 Z1533 126),Z5509,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2310,Z6030,Z2310,Z2310⟩,⟨Z3382,(R Z7693 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3658,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1013 84),Z5214,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1771,Z5630,Z1771,Z1771⟩,⟨Z2655,Z6424,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z324 71),Z4039,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1169 71),Z5324,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z5772 u106 106),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R Z2873 u127 127),Z6640,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R (R Z570 u11 11) u28 28),Z4627,(R (R Z570 u11 11) u28 28),(R (R Z570 u11 11) u28 28)⟩,⟨(R (R Z1365 u11 11) u28 28),(R (R Z5442 u63 63) u127 127),(R (R Z1365 u11 11) u28 28),(R (R Z1365 u11 11) u28 28)⟩,⟨(R u75 Z2228 75),Z5850,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3120,Z7377,Z3120,Z3120⟩⟩,⟨⟨(R u65 Z847 65),Z4826,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1574,(R Z5543 u106 106),Z1574,Z1574⟩,⟨(R Z2426 u63 63),Z6092,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3449,(R Z7750 u28 28),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z87,Z3729,Z87,Z87⟩,⟨Z1056,Z5243,Z1056,Z1056⟩,⟨(R Z1817 u67 67),(R (R Z5651 u63 63) u127 127),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u116 (R u84 Z2708 84) 116),Z6484,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4283,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1210,Z5354,Z1210,Z1210⟩,⟨(R u71 Z2022 71),(R (R (R Z5788 u63 63) u106 106) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u116 (R u104 Z2923 104) 116),(R Z6808 u28 28),(R u116 (R u104 Z2923 104) 116),(R u116 (R u104 Z2923 104) 116)⟩⟩,⟨⟨Z625,Z4693,Z625,Z625⟩,⟨Z1427,(R Z5471 u106 106),Z1427,Z1427⟩,⟨Z2252,(R (R Z5870 u63 63) u127 127),Z2252,Z2252⟩,⟨(R u126 Z3303 126),Z7535,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z887 u20 20),Z4845,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1606,Z5563,Z1606,Z1606⟩,⟨(R u46 Z2458 46),Z6244,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3519,Z7827,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z194,Z3806,Z194,Z194⟩,⟨(R (R Z1098 u30 30) u54 54),Z5278,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u104 Z1855 104),(R (R Z5679 u63 63) u127 127),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2758,(R Z6538 u28 28),Z2758,Z2758⟩⟩,⟨⟨Z443,Z4391,Z443,Z443⟩,⟨(R u57 Z1244 57),Z5384,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2086 57),(R (R Z5813 u63 63) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2958 121),Z6889,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4777,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1461,Z5488,Z1461,Z1461⟩,⟨Z2278,(R Z5990 u28 28),Z2278,Z2278⟩,⟨Z3333,Z7604,Z3333,Z3333⟩⟩,⟨⟨Z910,Z4873,Z910,Z910⟩,⟨(R Z1658 u80 80),(R (R Z5580 u63 63) u127 127),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u121 Z2541 121),(R Z6308 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3619,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z4902 u63 63) u127 127),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1732,(R (R (R Z5616 u63 63) u106 106) u127 127),Z1732,Z1732⟩,⟨(R Z2635 u52 52),Z6386,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z304 7),Z3862,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1139 7),Z5301,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1911,(R Z5758 u106 106),Z1911,Z1911⟩,⟨Z2828,Z6600,Z2828,Z2828⟩⟩,⟨⟨(R u75 Z538 75),(R Z4555 u106 106),(R u75 Z538 75),(R u75 Z538 75)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5424,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2194,(R (R Z5834 u63 63) u127 127),Z2194,Z2194⟩,⟨(R u121 Z3058 121),Z7023,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z782 u14 14),Z4810,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u126 Z1541 126),Z5517,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2344 u110 110),Z6046,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3388,Z7712,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3666,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1017 84),Z5219,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1788,Z5635,Z1788,Z1788⟩,⟨Z2659,Z6440,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z331 71),Z4199,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1175 71),Z5331,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1993 7),(R Z5776 u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2877 u127 127),Z6658,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u75 Z580 75),Z4636,(R u75 Z580 75),(R u75 Z580 75)⟩,⟨(R u75 Z1375 75),Z5449,(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨(R u75 Z2235 75),Z5854,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R u126 Z3195 126),(R Z7437 u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z854 65),Z4831,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1581,(R Z5547 u106 106),Z1581,Z1581⟩,⟨Z2431,Z6118,Z2431,Z2431⟩,⟨Z3472,(R Z7763 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z141,Z3763,Z141,Z141⟩,⟨Z1064,Z5254,Z1064,Z1064⟩,⟨Z1827,(R Z5665 u106 106),Z1827,Z1827⟩,⟨(R u116 Z2713 116),Z6500,(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4312 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1219 84),(R (R Z5362 u63 63) u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5798,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u57 Z2946 57),(R Z6847 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4712,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u84 Z1431 84),Z5475,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2256,Z5958,Z2256,Z2256⟩,⟨(R Z3315 u127 127),Z7548,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z895,(R Z4861 u106 106),Z895,Z895⟩,⟨(R (R Z1630 u30 30) u64 64),Z5567,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u104 Z2488 104),(R Z6256 u28 28),(R u104 Z2488 104),(R u104 Z2488 104)⟩,Z3527⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3823,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1103,Z5283,Z1103,Z1103⟩,⟨(R u116 (R u104 Z1861 104) 116),Z5689,(R u116 (R u104 Z1861 104) 116),(R u116 (R u104 Z1861 104) 116)⟩,⟨Z2767,(R Z6548 u28 28),Z2767,Z2767⟩⟩,⟨⟨(R Z462 u14 14),Z4411,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u57 Z1254 57),Z5395,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2099 57),Z5817,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2962 121),Z6893,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z713 7),Z4782,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1475,Z5492,Z1475,Z1475⟩,⟨(R Z2289 u106 106),Z5998,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3341,Z7622,Z3341,Z3341⟩⟩,⟨⟨Z935,Z4879,Z935,Z935⟩,⟨(R u1 Z1668 1),(R (R Z5586 u63 63) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2548 121),(R Z6318 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3572⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36850 ok36850)
