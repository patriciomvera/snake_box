import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s38071 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326247) (lf 909834889216999492) (lf 90117)) (node (lf 12819095707) (lf 8855355973274968883224) (lf 12819095707) (lf 12819095707)) (node (lf 117111747289221) (lf 1080981565829988416) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892455) (lf 101164197412872) (lf 1892455) (lf 1892455))) (node (node (lf 352267) (lf 3440987) (lf 352267) (lf 352267)) (node (lf 10847144912193109417990) (lf 8855401011470265925660) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 130305886871693) (lf 8486511200076538052698) (lf 130305886871693) (lf 130305886871693)) (node (lf 61030076833839) (lf 828747003763834900) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14161191059) (lf 702645113813434392) (lf 14161191059) (lf 14161191059)) (node (lf 16040583343) (lf 1144034160575987756) (lf 16040583343) (lf 16040583343)) (node (lf 14430134419) (lf 1103466581167652886) (lf 14430134419) (lf 14430134419)) (node (lf 1859763) (lf 7453376400973216923670) (lf 1859763) (lf 1859763))) (node (node (lf 101715094462613) (lf 1035944471588290644) (lf 101715094462613) (lf 101715094462613)) (node (lf 12752076954) (lf 1144034160575987764) (lf 12752076954) (lf 12752076954)) (node (lf 14832853149) (lf 134702926594110) (lf 14832853149) (lf 14832853149)) (node (lf 17248952545) (lf 765702103586127908) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1204359) (lf 3408183) (lf 12348883038) (lf 1204359)) (node (lf 87046201075363972919820304) (lf 8412724187497681911832) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15503909063) (lf 1035953265466703936) (lf 15503909063) (lf 15503909063)) (node (lf 131407143297191) (lf 828743704692031500) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 647185) (lf 3457381) (lf 647185) (lf 647185)) (node (lf 12416508041) (lf 116553870114860) (lf 12416508041) (lf 12416508041)) (node (lf 6375989323) (lf 9372063007504822370404) (lf 6375989323) (lf 6375989323)) (node (lf 140203773485287) (lf 936849887495585812) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 46732801187861) (lf 1116978478555529244) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499315) (lf 1026920777309929524) (lf 1499315) (lf 1499315)) (node (lf 1761367) (lf 1103478676064174106) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 7674611231267590848538) (lf 7986667575) (lf 7986667575))) (node (node (lf 6789122479188201341064) (lf 1117015861950873696) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11732696719070564040734) (lf 1080992560946430004) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 69825364451407) (lf 1103496271203270726) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178761) (lf 7305703377987562766374) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630814725) (lf 3342661) (lf 8781587036667273412678) (lf 4630814725)) (node (lf 3422855203) (lf 1080949679992438812) (lf 3422855203) (lf 3422855203)) (node (lf 58829979607107) (lf 9150566957436944203852) (lf 58829979607107) (lf 58829979607107)) (node (lf 1925227) (lf 6125039685380314759180) (lf 1925227) (lf 1925227))) (node (node (lf 1187857) (lf 3309935) (lf 1187857) (lf 1187857)) (node (lf 15771984035) (lf 1053942375476805676) (lf 15771984035) (lf 15771984035)) (node (lf 12396644407632502292496) (lf 1103478674856214536) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 62129856716849) (lf 6125039690877872898070) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1237015) (lf 116557292929076) (lf 1237015) (lf 1237015)) (node (lf 11437512784544503480342) (lf 139646432968756) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16711868629) (lf 1103475378200330276) (lf 16711868629) (lf 16711868629)) (node (lf 25233924200) (lf 7674584212968361459744) (lf 25233924200) (lf 25233924200))) (node (node (lf 2214830107) (lf 83566373732376) (lf 2214830107) (lf 2214830107)) (node (lf 5033730115) (lf 1144014369366474806) (lf 5033730115) (lf 5033730115)) (node (lf 1153045214430625952) (lf 5903624711100845686792) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3326223) (lf 7674755353052736733222) (lf 3326223) (lf 3326223)))) (node (node (node (lf 581639) (lf 3211601) (lf 581639) (lf 581639)) (node (lf 55528894275619) (lf 8412535038512355262492) (lf 55528894275619) (lf 55528894275619)) (node (lf 1053962173398221003) (lf 9371972926716181774420) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16175177963) (lf 936849886958714892) (lf 16175177963) (lf 16175177963))) (node (node (lf 11879456905) (lf 3506553) (lf 11879456905) (lf 11879456905)) (node (lf 7449485359) (lf 1117004865827602476) (lf 7449485359) (lf 7449485359)) (node (lf 16174948497) (lf 1103490769752735756) (lf 16174948497) (lf 16174948497)) (node (lf 1153054011731607728) (lf 7674611229068567592982) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 6715326495144419672198) (lf 1008906381149601846) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653869361651925158) (lf 1080980466318344244) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1794139) (lf 134701315325990) (lf 1794139) (lf 1794139)) (node (lf 1720444884563509310) (lf 101165807943712) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 990879889489035404) (lf 7822239225953552613400) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 11953868503918561476612) (lf 1117004865827602496) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 8634112179769926238370) (lf 6125039683181291503624) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3277083) (lf 882806693846089776) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 155655) (lf 3309867) (lf 1071964475802632260) (lf 155655)) (node (lf 35736342749209) (lf 8486457120597125791768) (lf 35736342749209) (lf 35736342749209)) (node (lf 1630279) (lf 1026940568519524416) (lf 1630279) (lf 1630279)) (node (lf 57731273252903) (lf 891787499989942280) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 80999653353768227677749252) (lf 3244383) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15503515811) (lf 8855446047466539712540) (lf 15503515811) (lf 15503515811)) (node (lf 8707854109071898132676) (lf 8855464095949909688410) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 110620845065368920025317422) (lf 7674566191972782178324) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12013756563) (lf 954846692946640920) (lf 12013756563) (lf 12013756563)) (node (lf 11215908654132681342992) (lf 1144039658134208556) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1744981) (lf 1103475377260806166) (lf 1744981) (lf 1744981)) (node (lf 2007269) (lf 7674755344256643710998) (lf 2007269) (lf 2007269))) (node (node (lf 10805780631) (lf 1026938371845161046) (lf 10805780631) (lf 10805780631)) (node (lf 532525) (lf 1080987063388209204) (lf 532525) (lf 532525)) (node (lf 14832804045) (lf 134704134553680) (lf 14832804045) (lf 14832804045)) (node (lf 3195139) (lf 936849888569327652) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597587) (lf 3162431) (lf 7453376422963449479230) (lf 1597587)) (node (lf 88521223381137) (lf 8486529178191163850776) (lf 88521223381137) (lf 88521223381137)) (node (lf 1630405) (lf 1144039658134208576) (lf 1630405) (lf 1630405)) (node (lf 1071983720075411622) (lf 7453151215494289850380) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 81605370723245044590002182) (lf 3178857) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12416589961) (lf 125351036878892) (lf 12416589961) (lf 12416589961)) (node (lf 7449862223) (lf 9372026979807314968678) (lf 7449862223) (lf 7449862223)) (node (lf 140203773485231) (lf 7453376399873705295892) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 83418980840616371454885892) (lf 100064618266668) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1466515) (lf 1116992771199516724) (lf 1466515) (lf 1466515)) (node (lf 12618104422856248672326) (lf 134700510019610) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16712130743) (lf 101165405372442) (lf 16712130743) (lf 16712130743))) (node (node (lf 10404368998033136959498) (lf 1144050653854679160) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 17114325167) (lf 1144046255204073524) (lf 17114325167) (lf 17114325167)) (node (lf 105785658228184424664121374) (lf 1103496271471706186) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3293449) (lf 909828290939273254) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221568645) (lf 3260743) (lf 936859779476357194) (lf 13221568645)) (node (lf 11208532131) (lf 918820090991247388) (lf 11208532131) (lf 11208532131)) (node (lf 99740291233317385788735498) (lf 9371972922318135263308) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1630363545428901930) (lf 7305649320498383061004) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 5435957261) (lf 3457393) (lf 5435957261) (lf 5435957261)) (node (lf 26941055131661) (lf 117653516058668) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085573325) (lf 1103490769484300296) (lf 123709085573325) (lf 123709085573325)) (node (lf 1657386792661942320) (lf 720658410059857942) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 47832447000599) (lf 125353386082356) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015777091735) (lf 1026932871938015284) (lf 105015777091735) (lf 105015777091735)) (node (lf 2040023) (lf 1103489671851704356) (lf 2040023) (lf 2040023)) (node (lf 1153058410315284664) (lf 7231871362397781671968) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 2214830093) (lf 819738698689445912) (lf 2214830093) (lf 2214830093)) (node (lf 14161584323) (lf 8855401025763917086774) (lf 14161584323) (lf 14161584323)) (node (lf 7181492323) (lf 7674512142180183867400) (lf 7181492323) (lf 7181492323)) (node (lf 3162391) (lf 7305703380186586021930) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1630343) (lf 3375445) (lf 1630343) (lf 1630343)) (node (lf 10773348923200854310916) (lf 1026906483658850332) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535388921925) (lf 8412697199984778100822) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175177933) (lf 7674737324360576057356) (lf 16175177933) (lf 16175177933))) (node (node (lf 14027202705) (lf 3416479) (lf 14027202705) (lf 14027202705)) (node (lf 4228243495) (lf 1035944469373550636) (lf 4228243495) (lf 4228243495)) (node (lf 5839167571) (lf 1103469879568367636) (lf 5839167571) (lf 5839167571)) (node (lf 974899) (lf 855785094336987158) (lf 974899) (lf 974899))) (node (node (lf 7896026205551422750854) (lf 116557292929088) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653868811560468630) (lf 1026938369496236084) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558297154224209946) (lf 1103490771766001706) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 141304358887615) (lf 7674728328156437577760) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 4228128799) (lf 8855256894083166552088) (lf 4228128799) (lf 4228128799)) (node (lf 13758931139) (lf 1008922871206674496) (lf 13758931139) (lf 13758931139)) (node (lf 1603338648727339076) (lf 720650713478463496) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3244321) (lf 7674701315354766327856) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 286739) (lf 3260721) (lf 108864000032838) (lf 286739)) (node (lf 53328528777241) (lf 8265105198911463276568) (lf 53328528777241) (lf 53328528777241)) (node (lf 12027736546106338197510) (lf 1117012562409111616) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61029808136231) (lf 1071931485487611912) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112710479093893) (lf 3375457) (lf 112710479093893) (lf 112710479093893)) (node (lf 127005875298467) (lf 8855464061865049227292) (lf 127005875298467) (lf 127005875298467)) (node (lf 8707854107422429315212) (lf 8855464099248444571744) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203907735787) (lf 828753600833699860) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 29138736029715) (lf 1053925884748972056) (lf 29138736029715) (lf 29138736029715)) (node (lf 16174686353) (lf 1117024657037197356) (lf 16174686353) (lf 16174686353)) (node (lf 1531270608053633044) (lf 1103489670912180246) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8121147495) (lf 8781587010278994346006) (lf 8121147495) (lf 8121147495))) (node (node (lf 101715631349909) (lf 1144031962157006934) (lf 101715631349909) (lf 101715631349909)) (node (lf 368669) (lf 1053967664244621364) (lf 368669) (lf 368669)) (node (lf 53332690034767) (lf 1103489673596534846) (lf 53332690034767) (lf 53332690034767)) (node (lf 3318163) (lf 7453376408669798318116) (lf 3318163) (lf 3318163)))) (node (node (node (lf 872488965) (lf 3350935) (lf 7453376426261984362564) (lf 872488965)) (node (lf 8264866511433774596240) (lf 8855473066865280729112) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1712325) (lf 1144040757645852736) (lf 1712325) (lf 1712325)) (node (lf 62129454243941) (lf 8781316788803793485836) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1695889) (lf 3359083) (lf 1695889) (lf 1695889)) (node (lf 101166211170440) (lf 136347495333932) (lf 101166211170440) (lf 101166211170440)) (node (lf 13893198023) (lf 9372063014101892137072) (lf 13893198023) (lf 13893198023)) (node (lf 9372026984762366017710) (lf 936830092662407188) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 117108525703317) (lf 116557292929068) (lf 117108525703317) (lf 117108525703317)) (node (lf 1499191) (lf 117653516058676) (lf 1499191) (lf 1499191)) (node (lf 103367511432038389123694614) (lf 134702523744288) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577781975) (lf 7453376403172240179226) (lf 16577781975) (lf 16577781975))) (node (node (lf 120407060603027) (lf 702645109048705048) (lf 120407060603027) (lf 120407060603027)) (node (lf 1144019320927797406) (lf 963870381587300406) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 53332689952801) (lf 1103512764549021776) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244301) (lf 1071957877524906022) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074183301) (lf 3195211) (lf 1071971067906211920) (lf 11074183301)) (node (lf 11476983971) (lf 1026906483658752028) (lf 11476983971) (lf 11476983971)) (node (lf 129206375243971) (lf 9372062994310682837068) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407411962059) (lf 747674510265991180) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 3288604689) (lf 3424627) (lf 3288604689) (lf 3288604689)) (node (lf 3288703013) (lf 126450682822700) (lf 3288703013) (lf 3288703013)) (node (lf 15101206733) (lf 1103512759717183496) (lf 15101206733) (lf 15101206733)) (node (lf 141303419363537) (lf 7674584207470803320854) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 84023517546408279781031942) (lf 131950455947316) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802102669463) (lf 1117004865827602484) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101239449) (lf 1103512761596231716) (lf 15101239449) (lf 15101239449)) (node (lf 2007277) (lf 7305676353091263610912) (lf 2007277) (lf 2007277))) (node (node (lf 88521223348365) (lf 963853888912785432) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235342531) (lf 9371972910223507357750) (lf 15235342531) (lf 15235342531)) (node (lf 15772459235) (lf 828744803935240200) (lf 15772459235) (lf 15772459235)) (node (lf 3293463) (lf 936849888971980842) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1188959098322862084) (lf 3490133) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 125355399856260) (lf 1116978477548437532) (lf 125355399856260) (lf 125355399856260)) (node (lf 1495239061920104516) (lf 9150593984532266614870) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 62129856929895) (lf 6124994653782087483412) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1812111379) (lf 3441023) (lf 1812111379) (lf 1812111379)) (node (lf 11879702695) (lf 981902372551442476) (lf 11879702695) (lf 11879702695)) (node (lf 6107619411) (lf 134702523645972) (lf 6107619411) (lf 6107619411)) (node (lf 2023669) (lf 101165136855062) (lf 2023669) (lf 2023669))) (node (node (lf 18143619768329) (lf 126452897726528) (lf 18143619768329) (lf 18143619768329)) (node (lf 16711622809) (lf 1117010363385823284) (lf 16711622809) (lf 16711622809)) (node (lf 120960977617098) (lf 1103486374122078256) (lf 120960977617098) (lf 120960977617098)) (node (lf 140754603131070) (lf 8781541979780278698016) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 6375596059) (lf 1008889885857677336) (lf 6375596059) (lf 6375596059)) (node (lf 125908377182403) (lf 1080980466318344256) (lf 125908377182403) (lf 125908377182403)) (node (lf 130307497681061) (lf 7305658325498614562824) (lf 130307497681061) (lf 130307497681061)) (node (lf 3195173) (lf 1071953475720167472) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1106053) (lf 3309875) (lf 111063023288394) (lf 1106053)) (node (lf 53328528744465) (lf 9371909843336049639448) (lf 53328528744465) (lf 53328528744465)) (node (lf 14430036163) (lf 1053965465221333056) (lf 14430036163) (lf 14430036163)) (node (lf 131407143526567) (lf 6051198665889813790732) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 112160656195725) (lf 3514795) (lf 112160656195725) (lf 112160656195725)) (node (lf 12416508069) (lf 9150638988642703196188) (lf 12416508069) (lf 12416508069)) (node (lf 5436465223) (lf 8855473108646722584676) (lf 5436465223) (lf 5436465223)) (node (lf 132507192058063) (lf 7305676346494193844244) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 46731190542357) (lf 85770967089180) (lf 46731190542357) (lf 46731190542357)) (node (lf 3557187619) (lf 918834384642424884) (lf 3557187619) (lf 3557187619)) (node (lf 117112149942421) (lf 134700241502230) (lf 117112149942421) (lf 117112149942421)) (node (lf 8523800663) (lf 828753601236353050) (lf 8523800663) (lf 8523800663))) (node (node (lf 101715631349897) (lf 1117012563415990362) (lf 101715631349897) (lf 101715631349897)) (node (lf 69823216672815) (lf 1053968763756265524) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825498701903) (lf 1103490773510832196) (lf 69825498701903) (lf 69825498701903)) (node (lf 3482023) (lf 936838889426518052) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409392645) (lf 3547567) (lf 909835982688829510) (lf 1409392645)) (node (lf 1008894837687255184) (lf 85765396987932) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 114362498449544) (lf 1117024657037197376) (lf 114362498449544) (lf 114362498449544)) (node (lf 1621357445551800420) (lf 7305586270103599759372) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 1433759) (lf 3506539) (lf 1433759) (lf 1433759)) (node (lf 10994466657705893576714) (lf 954863182198259756) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1712209) (lf 1103466580228128776) (lf 1712209) (lf 1712209)) (node (lf 9372022478413690945710) (lf 828747003898052630) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 954848893111279762) (lf 4295393287) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 11437260579116744491030) (lf 126450682822708) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14430036119) (lf 134700912590880) (lf 14430036119) (lf 14430036119)) (node (lf 2039929) (lf 936833391868379162) (lf 2039929) (lf 2039929))) (node (node (lf 981871590655615122) (lf 8412417942723020161048) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4362477601) (lf 1035927976698970166) (lf 4362477601) (lf 4362477601)) (node (lf 15101305041) (lf 5682227753418909384712) (lf 15101305041) (lf 15101305041)) (node (lf 3211535) (lf 7674737338654227218470) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1105927) (lf 3440973) (lf 1105927) (lf 1105927)) (node (lf 15235113123) (lf 1116978477548339228) (lf 15235113123) (lf 15235113123)) (node (lf 129207314800843) (lf 9150566961834990714964) (lf 129207314800843) (lf 129207314800843)) (node (lf 1071986469458690250) (lf 855785093665898508) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 10805715085) (lf 3408249) (lf 10805715085) (lf 10805715085)) (node (lf 1433647) (lf 139646432968748) (lf 1433647) (lf 1433647)) (node (lf 123709085556881) (lf 1103472078054785036) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303419117745) (lf 7674593214670058078230) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 118209782161559) (lf 100064618348598) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015642742935) (lf 1008922871206674484) (lf 105015642742935) (lf 105015642742935)) (node (lf 2040033) (lf 1103490771497566246) (lf 2040033) (lf 2040033)) (node (lf 2089087) (lf 882806692772347936) (lf 2089087) (lf 2089087))) (node (node (lf 720662262378037388) (lf 1080947480969248792) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1613893) (lf 963882476215304256) (lf 1613893) (lf 1613893)) (node (lf 15504007363) (lf 675614717204676616) (lf 15504007363) (lf 15504007363)) (node (lf 3522841) (lf 7674728333653995716650) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1187977) (lf 3424599) (lf 1187977) (lf 1187977)) (node (lf 56628540203047) (lf 8486457122796149047324) (lf 56628540203047) (lf 56628540203047)) (node (lf 121510062301387) (lf 8855473100950141190230) (lf 121510062301387) (lf 121510062301387)) (node (lf 62129856897071) (lf 7674521155976508391444) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 3422773267) (lf 100064618266635) (lf 3422773267) (lf 3422773267)) (node (lf 12819226795) (lf 1026940568519524396) (lf 12819226795) (lf 12819226795)) (node (lf 14295916739) (lf 1103496267847827476) (lf 14295916739) (lf 14295916739)) (node (lf 2023651) (lf 855766398881218582) (lf 2023651) (lf 2023651))) (node (node (lf 1261025489527685128) (lf 139647037456448) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12819194011) (lf 1035947767908483124) (lf 12819194011) (lf 12819194011)) (node (lf 120410617757850) (lf 1103496269726875696) (lf 120410617757850) (lf 120410617757850)) (node (lf 17249067249) (lf 8781587015776552484896) (lf 17249067249) (lf 17249067249))) (node (node (lf 10805829787) (lf 1080947480969347096) (lf 10805829787) (lf 10805829787)) (node (lf 15369674949) (lf 1008923970718318656) (lf 15369674949) (lf 15369674949)) (node (lf 1099008066820260004) (lf 882806691161735176) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3211559) (lf 936853188446388286) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 155653) (lf 3162411) (lf 936856486981271620) (lf 155653)) (node (lf 12819095703) (lf 9150503878454858579992) (lf 12819095703) (lf 12819095703)) (node (lf 125907840311429) (lf 1117010363385823296) (lf 125907840311429) (lf 125907840311429)) (node (lf 57731273482311) (lf 7674701293364533772296) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 614411) (lf 3473755) (lf 614411) (lf 614411)) (node (lf 88859811120685952352403462) (lf 8486484144393913319452) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724033677) (lf 9150593986731289870426) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438324271) (lf 6125039689778361270292) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10403111059) (lf 83571943833624) (lf 10403111059) (lf 10403111059)) (node (lf 1450033) (lf 1117015860944044076) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 1103469879702585366) (lf 14698569923) (lf 14698569923)) (node (lf 1728691) (lf 7674737329858134196246) (lf 1728691) (lf 1728691))) (node (node (lf 10268893333) (lf 1117009264881107028) (lf 10268893333) (lf 10268893333)) (node (lf 11946770586) (lf 1026943867054456884) (lf 11946770586) (lf 11946770586)) (node (lf 15101305045) (lf 134703329247300) (lf 15101305045) (lf 15101305045)) (node (lf 1157564758855909600) (lf 828759099465662500) (lf 1157564758855909600) (lf 1157564758855909600)))) (node (node (node (lf 1335431) (lf 3424567) (lf 130854232637534) (lf 1335431)) (node (lf 87046201075363972919787536) (lf 8486511163792654336024) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 127008023109831) (lf 1053967664244621376) (lf 127008023109831) (lf 127008023109831)) (node (lf 135805189808295) (lf 7010429357724455305228) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 385055) (lf 3506533) (lf 385055) (lf 385055)) (node (lf 12416589989) (lf 117653515960364) (lf 12416589989) (lf 12416589989)) (node (lf 7449731147) (lf 9150639029324633423974) (lf 7449731147) (lf 7449731147)) (node (lf 131407411994831) (lf 101165002637332) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 46732801122309) (lf 3490021383) (lf 46732801122309) (lf 46732801122309)) (node (lf 12282388643) (lf 1035927976698888244) (lf 12282388643) (lf 12282388643)) (node (lf 52232641470535) (lf 134702523695130) (lf 52232641470535) (lf 52232641470535)) (node (lf 17114800375) (lf 855785094605422618) (lf 17114800375) (lf 17114800375))) (node (node (lf 1269787) (lf 1117019160485757030) (lf 1269787) (lf 1269787)) (node (lf 12819292335) (lf 1117021358502264884) (lf 12819292335) (lf 12819292335)) (node (lf 69825364451359) (lf 134703462727750) (lf 69825364451359) (lf 69825364451359)) (node (lf 3211529) (lf 855785095410728998) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9463472261) (lf 3162439) (lf 108858631241798) (lf 9463472261)) (node (lf 2886000675) (lf 1116978477548273692) (lf 2886000675) (lf 2886000675)) (node (lf 99739700883462732043010058) (lf 8486529206778466173004) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076604459) (lf 828750301761896460) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1140957193) (lf 3342703) (lf 1140957193) (lf 1140957193)) (node (lf 128654538793122) (lf 1116992771199516716) (lf 128654538793122) (lf 128654538793122)) (node (lf 12396716465226540220432) (lf 134702523547656) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 62129454063665) (lf 828750302432985110) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 47830433718291) (lf 117656804573236) (lf 47830433718291) (lf 47830433718291)) (node (lf 101717107957927) (lf 954875276826345524) (lf 101717107957927) (lf 101717107957927)) (node (lf 14430150809) (lf 1103478676735262756) (lf 14430150809) (lf 14430150809)) (node (lf 17249018103) (lf 738678306798600224) (lf 17249018103) (lf 17249018103))) (node (node (lf 15944730714125) (lf 83567179038744) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033746499) (lf 8412634131997808754742) (lf 5033746499) (lf 5033746499)) (node (lf 1859683) (lf 6124985639985762959368) (lf 1859683) (lf 1859683)) (node (lf 3195157) (lf 909818390502785062) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1122439) (lf 3244369) (lf 1122439) (lf 1122439)) (node (lf 55528894341157) (lf 954848888547180572) (lf 55528894341157) (lf 55528894341157)) (node (lf 1053962173263995074) (lf 8855473099850629562452) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 15906726117) (lf 101164465848332) (lf 15906726117) (lf 15906726117))) (node (node (lf 14026940553) (lf 3539321) (lf 14026940553) (lf 14026940553)) (node (lf 3154468903) (lf 1144026463994478636) (lf 3154468903) (lf 3154468903)) (node (lf 132506252353681) (lf 1103496267310956556) (lf 132506252353681) (lf 132506252353681)) (node (lf 1153054011597390000) (lf 7305703369191469744150) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 7895918115861830975622) (lf 1080963973643681803) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076653869361651925142) (lf 1144030862041055284) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232909840411) (lf 1103512761730449446) (lf 52232909840411) (lf 52232909840411)) (node (lf 1720444884026638398) (lf 101165808025632) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1302559) (lf 8043600154838469885976) (lf 1302559) (lf 1302559)) (node (lf 11953940561512599404548) (lf 1144026463994478656) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1876069) (lf 828750301493461000) (lf 1876069) (lf 1876069)) (node (lf 3293467) (lf 891813893100847152) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 155659) (lf 3178801) (lf 909835988728627270) (lf 155659)) (node (lf 53328528793625) (lf 8855392002071987912728) (lf 53328528793625) (lf 53328528793625)) (node (lf 56630687883331) (lf 1035947767908483136) (lf 56630687883331) (lf 56630687883331)) (node (lf 61029808365639) (lf 909801898499457032) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 81000833945388945089052676) (lf 3277151) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12282355879) (lf 9371954881531346681884) (lf 12282355879) (lf 12282355879)) (node (lf 8117504253868195217548) (lf 9371972930014716657754) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 110621361578709332299202606) (lf 720657310548230164) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 14161240211) (lf 963853892201398296) (lf 14161240211) (lf 14161240211)) (node (lf 11216124826914795126800) (lf 1080990361923141676) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 46734814781461) (lf 1103478675795738646) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007253) (lf 909809594409762838) (lf 2007253) (lf 2007253))) (node (node (lf 101715094462601) (lf 1035945571099918422) (lf 101715094462601) (lf 101715094462601)) (node (lf 532509) (lf 1117015860944044084) (lf 532509) (lf 532509)) (node (lf 14832803997) (lf 16443179102) (lf 14832803997) (lf 14832803997)) (node (lf 3227907) (lf 1071957877390688292) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597603) (lf 3244351) (lf 7674737351848366751806) (lf 1597603)) (node (lf 123705863938201) (lf 8855464059666025971736) (lf 123705863938201) (lf 123705863938201)) (node (lf 13356277897) (lf 1053968763756265536) (lf 13356277897) (lf 13356277897)) (node (lf 1108012517094375590) (lf 7674512144379207122956) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1187975) (lf 3228009) (lf 1187975) (lf 1187975)) (node (lf 828759099600830600) (lf 126450682724396) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14027448523) (lf 9372063008604333998182) (lf 14027448523) (lf 14027448523)) (node (lf 140203773452495) (lf 7674737328758622568468) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 86321931657363) (lf 4295327751) (lf 86321931657363) (lf 86321931657363)) (node (lf 3557187605) (lf 1144014369366392884) (lf 3557187605) (lf 3557187605)) (node (lf 12618104422856248672278) (lf 1103472079396962336) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17114783975) (lf 7674701303260138422298) (lf 17114783975) (lf 17114783975))) (node (node (lf 10671595675) (lf 702645107706527768) (lf 10671595675) (lf 10671595675)) (node (lf 17114325151) (lf 1144050653250650164) (lf 17114325151) (lf 17114325151)) (node (lf 105785658228184424395685918) (lf 134703731163210) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3326217) (lf 936849888703545382) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10000375941) (lf 3293511) (lf 936859780147445834) (lf 10000375941)) (node (lf 11476967587) (lf 954848888547082268) (lf 11476967587) (lf 11476967587)) (node (lf 113813212455107) (lf 8855473095452583051340) (lf 113813212455107) (lf 113813212455107)) (node (lf 1630361895557480490) (lf 738667311682322444) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 2214731785) (lf 3482023) (lf 2214731785) (lf 2214731785)) (node (lf 3020251173) (lf 119852807749676) (lf 3020251173) (lf 3020251173)) (node (lf 132505178595533) (lf 1103496267042521096) (lf 132505178595533) (lf 132505178595533)) (node (lf 1657386792259289136) (lf 720658410730946582) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 84022336846697872777953286) (lf 126452897726516) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135802505339063) (lf 1035940071326974004) (lf 135802505339063) (lf 135802505339063)) (node (lf 1761433) (lf 1103490771363348516) (lf 1761433) (lf 1761433)) (node (lf 2105589) (lf 7305658338692754096160) (lf 2105589) (lf 2105589))) (node (node (lf 88521223397525) (lf 83567179104280) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235326147) (lf 8486529194683838267446) (lf 15235326147) (lf 15235326147)) (node (lf 6913024067) (lf 666607517949919240) (lf 6913024067) (lf 6913024067)) (node (lf 3211543) (lf 7674638261661448142890) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1122313) (lf 3391829) (lf 1122313) (lf 1122313)) (node (lf 10773348927598900822020) (lf 1035913683047809052) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 44535388921869) (lf 8855419057754612645974) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906676941) (lf 891789698342109196) (lf 15906676941) (lf 15906676941))) (node (node (lf 7674638256168252833928) (lf 3359103) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7449468967) (lf 1053958868151468076) (lf 7449468967) (lf 7449468967)) (node (lf 6107603027) (lf 1103472078591655956) (lf 6107603027) (lf 6107603027)) (node (lf 811091) (lf 882806692101259286) (lf 811091) (lf 811091))) (node (node (lf 1253401) (lf 117656804573248) (lf 1253401) (lf 1253401)) (node (lf 12416639129) (lf 1035945568885194804) (lf 12416639129) (lf 12416639129)) (node (lf 1558295504352788506) (lf 134701583761450) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 140204310388927) (lf 7453376406470775062560) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 6375612447) (lf 918817891968090136) (lf 6375612447) (lf 6375612447)) (node (lf 15369543875) (lf 1026937269984591936) (lf 15369543875) (lf 15369543875)) (node (lf 1603338648727339044) (lf 720650714149552136) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3277089) (lf 7453376415266868084784) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 548883) (lf 3309873) (lf 1071965575314260038) (lf 548883)) (node (lf 53328528777233) (lf 8412679151501408124952) (lf 53328528777233) (lf 53328528777233)) (node (lf 12027736550504384708614) (lf 1144034160575987776) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 108203214782563847118798918) (lf 5534689831825006821388) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 85771571798148) (lf 3408225) (lf 85771571798148) (lf 85771571798148)) (node (lf 127005875364007) (lf 8634112140179386712092) (lf 127005875364007) (lf 127005875364007)) (node (lf 8707854109071898083468) (lf 9371972933313251541088) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192090831) (lf 7305658332095684329492) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 46730922074131) (lf 1080947482513244184) (lf 46730922074131) (lf 46730922074131)) (node (lf 131953275027600) (lf 1144046255204073516) (lf 131953275027600) (lf 131953275027600)) (node (lf 1531270608053633044) (lf 1103490770423824406) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8121147479) (lf 82470352175126) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805780629) (lf 1144031961552699403) (lf 10805780629) (lf 10805780629)) (node (lf 1564735) (lf 1080989262411497524) (lf 1564735) (lf 1564735)) (node (lf 69825498701915) (lf 1103490773108179006) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326211) (lf 7674737337554715590692) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409359877) (lf 3440961) (lf 8781541999571487998020) (lf 1409359877)) (node (lf 1008894837821505688) (lf 9371981900930087698456) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 14027366537) (lf 1080992560946430016) (lf 14027366537) (lf 14027366537)) (node (lf 66527500755045) (lf 6051207673089068548108) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1302663) (lf 3391851) (lf 1302663) (lf 1302663)) (node (lf 101166882275464) (lf 139646432870444) (lf 101166882275464) (lf 101166882275464)) (node (lf 16040714443) (lf 1103458883646619656) (lf 16040714443) (lf 16040714443)) (node (lf 8855513644349823500462) (lf 936830093333495828) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 117108525670533) (lf 119855827861548) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638307680279) (lf 119852807749684) (lf 34638307680279) (lf 34638307680279)) (node (lf 14430134471) (lf 1103486373048336416) (lf 14430134471) (lf 14430134471)) (node (lf 16577781943) (lf 7674737332057157451802) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698127515) (lf 7822122132363240767512) (lf 14698127515) (lf 14698127515)) (node (lf 4362592305) (lf 981884780365217846) (lf 4362592305) (lf 4362592305)) (node (lf 193520556818512) (lf 16442523742) (lf 193520556818512) (lf 193520556818512)) (node (lf 3260685) (lf 7674701309857208188966) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13221666949) (lf 3244363) (lf 130849266532446) (lf 13221666949)) (node (lf 12013854883) (lf 1035913683047710748) (lf 12013854883) (lf 12013854883)) (node (lf 129207314784459) (lf 8412679184486756958292) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407411962027) (lf 7305676342096147333132) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 5436088337) (lf 3506547) (lf 5436088337) (lf 5436088337)) (node (lf 26941055082509) (lf 128649974513708) (lf 26941055082509) (lf 26941055082509)) (node (lf 16174948557) (lf 1103463281961631756) (lf 16174948557) (lf 16174948557)) (node (lf 141303419363505) (lf 738672809240461334) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 100615582834835) (lf 136348502523956) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015642841255) (lf 1144026463994478644) (lf 105015642841255) (lf 105015642841255)) (node (lf 2040021) (lf 1103478676869480486) (lf 2040021) (lf 2040021)) (node (lf 2007261) (lf 828759099197227040) (lf 2007261) (lf 2007261))) (node (node (lf 121506840682645) (lf 1026904284635496472) (lf 121506840682645) (lf 121506840682645)) (node (lf 14161633475) (lf 8855473083357955145782) (lf 14161633475) (lf 14161633475)) (node (lf 15369789635) (lf 7010438362724686807048) (lf 15369789635) (lf 15369789635)) (node (lf 3326231) (lf 101166479114282) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1188963496369373188) (lf 3539285) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1368103) (lf 1144000075715313692) (lf 1368103) (lf 1368103)) (node (lf 1495239061920104460) (lf 8486529212276024311894) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 69826572574827) (lf 6493929535256949604372) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 3422724115) (lf 3473791) (lf 3422724115) (lf 3422724115)) (node (lf 12819243183) (lf 1026938369496236076) (lf 12819243183) (lf 12819243183)) (node (lf 5839151123) (lf 1103486372243030036) (lf 5839151123) (lf 5839151123)) (node (lf 2007267) (lf 101165136936982) (lf 2007267) (lf 2007267))) (node (node (lf 18143619751945) (lf 126450682822667) (lf 18143619751945) (lf 18143619751945)) (node (lf 136351858475160) (lf 1144031961552699444) (lf 136351858475160) (lf 136351858475160)) (node (lf 120960977617050) (lf 1103489672657010736) (lf 120960977617050) (lf 120960977617050)) (node (lf 140754603065534) (lf 7674755349754201849888) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 4228112407) (lf 1026904284635594776) (lf 4228112407) (lf 4228112407)) (node (lf 14295867589) (lf 1117009263874179136) (lf 14295867589) (lf 14295867589)) (node (lf 125909316706469) (lf 747672311242735624) (lf 125909316706469) (lf 125909316706469)) (node (lf 3227941) (lf 882809992917844030) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204357) (lf 3391797) (lf 114361558089808) (lf 1204357)) (node (lf 53330676293657) (lf 8265123213309972791320) (lf 53330676293657) (lf 53330676293657)) (node (lf 15503777987) (lf 1080987063388209216) (lf 15503777987) (lf 15503777987)) (node (lf 127008828350631) (lf 6124985642184786214924) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 112160656171140) (lf 3375461) (lf 112160656171140) (lf 112160656171140)) (node (lf 11208532105) (lf 100059182432300) (lf 11208532105) (lf 11208532105)) (node (lf 6376005711) (lf 9371981942711529554020) (lf 6376005711) (lf 6376005711)) (node (lf 132507192058031) (lf 828759098391920660) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 29138736029701) (lf 819740903148535836) (lf 29138736029701) (lf 29138736029701)) (node (lf 3691405347) (lf 954863182198259764) (lf 3691405347) (lf 3691405347)) (node (lf 14832803989) (lf 134700241584150) (lf 14832803989) (lf 14832803989)) (node (lf 8523800631) (lf 7305658335394219212826) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805780617) (lf 1035951068658057312) (lf 10805780617) (lf 10805780617)) (node (lf 69823216672799) (lf 1080990361923141684) (lf 69823216672799) (lf 69823216672799)) (node (lf 69825498701855) (lf 134703328510020) (lf 69825498701855) (lf 69825498701855)) (node (lf 3514795) (lf 828755801064947750) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483134469) (lf 3178821) (lf 8781560015069509140550) (lf 2483134469)) (node (lf 1335331) (lf 85766202294300) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 1144046255204073536) (lf 1663051) (lf 1663051)) (node (lf 1621361843598311524) (lf 7674521151578461880332) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 1695903) (lf 3162479) (lf 1695903) (lf 1695903)) (node (lf 90068884478223274941366282) (lf 963870381587218476) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62128917192783) (lf 1103469878763061256) (lf 62128917192783) (lf 62128917192783)) (node (lf 1974385) (lf 7010456384819777716246) (lf 1974385) (lf 1974385))) (node (node (lf 954846693886673028) (lf 9060220980) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11437512784544503578662) (lf 128649974513716) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16577650839) (lf 134700912672800) (lf 16577650839) (lf 16577650839)) (node (lf 206716307161192) (lf 8781587012478017601562) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1286173) (lf 8486204919017992585240) (lf 1286173) (lf 1286173)) (node (lf 1441187619047604256) (lf 1053942375476887606) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 17248821457) (lf 5903588682303826657288) (lf 17248821457) (lf 17248821457)) (node (lf 3244303) (lf 891803991993270310) (lf 3244303) (lf 3244303)))) (node (node (node (lf 73735) (lf 3457357) (lf 73735) (lf 73735)) (node (lf 8338730055520019054755) (lf 1144000075715215388) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 129207314768067) (lf 8486529211176512684116) (lf 129207314768067) (lf 129207314768067)) (node (lf 1071986469458690218) (lf 882806691430170636) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 11879456909) (lf 3424633) (lf 11879456909) (lf 11879456909)) (node (lf 3288719403) (lf 963882476215304236) (lf 3288719403) (lf 3288719403)) (node (lf 132505178579089) (lf 1103475376589717516) (lf 132505178579089) (lf 132505178579089)) (node (lf 1153054011731837136) (lf 747680007824130070) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 100615985488019) (lf 954863185621057590) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802505322663) (lf 1026937269984591924) (lf 135802505322663) (lf 135802505322663)) (node (lf 1843353) (lf 1103492970520854566) (lf 1843353) (lf 1843353)) (node (lf 69826438225983) (lf 891813892027105312) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 990879889489084564) (lf 1143997876691959832) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 55531042021443) (lf 981896874993221696) (lf 55531042021443) (lf 55531042021443)) (node (lf 15504007331) (lf 675614717875765256) (lf 15504007331) (lf 15504007331)) (node (lf 3162395) (lf 7453376411968333201450) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1253513) (lf 3490135) (lf 1253513) (lf 1253513)) (node (lf 10846928735012479320070) (lf 8855392004271011168284) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 130306155323595) (lf 9371981935014948159574) (lf 130306155323595) (lf 130306155323595)) (node (lf 69826572574799) (lf 675621314274443284) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10134659219) (lf 9060220939) (lf 10134659219) (lf 10134659219)) (node (lf 16040452267) (lf 1035947767908483116) (lf 16040452267) (lf 16040452267)) (node (lf 14295916691) (lf 134700107284500) (lf 14295916691) (lf 14295916691)) (node (lf 2023635) (lf 855766399552307222) (lf 2023635) (lf 2023635))) (node (node (lf 1261025489527668744) (lf 963886877550231636) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 12013887643) (lf 1053962166686400564) (lf 12013887643) (lf 12013887643)) (node (lf 15101305051) (lf 134701986332720) (lf 15101305051) (lf 15101305051)) (node (lf 17249067233) (lf 828753601907441700) (lf 17249067233) (lf 17249067233))) (node (node (lf 10805829783) (lf 1116976278525181976) (lf 10805829783) (lf 10805829783)) (node (lf 14295801989) (lf 1026938369496236096) (lf 14295801989) (lf 14295801989)) (node (lf 1099004218327990436) (lf 891813890416492552) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3227943) (lf 104465953439806) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 286725) (lf 3195179) (lf 107764488323140) (lf 286725)) (node (lf 855771900802187414) (lf 8265096191712208519192) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 125908377182341) (lf 1144031961552699456) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029942616135) (lf 7674737322161552801800) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1155085) (lf 3490139) (lf 1155085) (lf 1155085)) (node (lf 11745419427) (lf 8412724189696705167388) (lf 11745419427) (lf 11745419427)) (node (lf 121510062301325) (lf 8486529214475047567450) (lf 121510062301325) (lf 121510062301325)) (node (lf 69826438291535) (lf 828750302298767380) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 12013723795) (lf 819738704125280280) (lf 12013723795) (lf 12013723795)) (node (lf 62126769446959) (lf 1144037459110920236) (lf 62126769446959) (lf 62126769446959)) (node (lf 14698569875) (lf 1103472078725873686) (lf 14698569875) (lf 14698569875)) (node (lf 1108019663920054450) (lf 891795195900248086) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 88520954929289) (lf 1144030862645379156) (lf 88520954929289) (lf 88520954929289)) (node (lf 104465551409306) (lf 1035951066443415604) (lf 104465551409306) (lf 104465551409306)) (node (lf 15101305037) (lf 134703463465030) (lf 15101305037) (lf 15101305037)) (node (lf 3162371) (lf 792723701350400036) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597575) (lf 3506487) (lf 130854232637544) (lf 1597575)) (node (lf 88521357631641) (lf 8855446045267516456984) (lf 88521357631641) (lf 88521357631641)) (node (lf 8486466157489704943750) (lf 1080989262411497536) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1108016365720846534) (lf 7231790286609372577804) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 647199) (lf 3359079) (lf 647199) (lf 647199)) (node (lf 11879620745) (lf 119852807651372) (lf 11879620745) (lf 11879620745)) (node (lf 6375989319) (lf 9371999958209550696550) (lf 6375989319) (lf 6375989319)) (node (lf 131407411994799) (lf 101165002719252) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 83417800140907063963435012) (lf 9060122668) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12282388627) (lf 1053942375476805684) (lf 12282388627) (lf 12282388627)) (node (lf 47834326425623) (lf 1103490770692259866) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130791) (lf 936849887898239002) (lf 16712130791) (lf 16712130791))) (node (node (lf 10404098780955983101962) (lf 1144040758250029158) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12819292319) (lf 1144042956669141044) (lf 12819292319) (lf 12819292319)) (node (lf 69825364418639) (lf 134703462809670) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227913) (lf 882806693175001126) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10000343173) (lf 3211591) (lf 1071965570348073030) (lf 10000343173)) (node (lf 3422871587) (lf 819740897712701468) (lf 3422871587) (lf 3422871587)) (node (lf 99740291179273090748661770) (lf 8855464088253328293964) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1630363545429098570) (lf 7305631306099873546252) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 2214731789) (lf 3408241) (lf 2214731789) (lf 2214731789)) (node (lf 26941055131685) (lf 112155286831148) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396716473473078771728) (lf 1103486371437723656) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1657386792662138960) (lf 7305631311597431685142) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 30238650343447) (lf 119855827861556) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107957911) (lf 963882476215304244) (lf 101717107957911) (lf 101717107957911)) (node (lf 1843415) (lf 134702523777060) (lf 1843415) (lf 1843415)) (node (lf 16712130745) (lf 6494001599448057430048) (lf 16712130745) (lf 16712130745))) (node (node (lf 18143888187405) (lf 954846689523761176) (lf 18143888187405) (lf 18143888187405)) (node (lf 13356277955) (lf 8855392018564662329398) (lf 13356277955) (lf 13356277955)) (node (lf 6913040483) (lf 828743704423596040) (lf 6913040483) (lf 6913040483)) (node (lf 3227925) (lf 936839988267057190) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1237127) (lf 3260753) (lf 1237127) (lf 1237127)) (node (lf 55528357404677) (lf 963856087936139292) (lf 55528357404677) (lf 55528357404677)) (node (lf 1053962173398212802) (lf 9150621005030519259220) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15906726093) (lf 7305793435686459179020) (lf 15906726093) (lf 15906726093))) (node (node (lf 11879587985) (lf 3187075) (lf 11879587985) (lf 11879587985)) (node (lf 4228243499) (lf 963886874261880876) (lf 4228243499) (lf 4228243499)) (node (lf 8855446076609906966672) (lf 134699570495500) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 974947) (lf 7674638250666331865110) (lf 974947) (lf 974947))) (node (node (lf 7896026202252887867526) (lf 1116992772206690358) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076626847213796245654) (lf 981902372551442484) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1558297154224275530) (lf 1103478677137915946) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 141304358953199) (lf 1071957877122252832) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 2214846491) (lf 8264961083723387158552) (lf 2214846491) (lf 2214846491)) (node (lf 11953940565910645915652) (lf 963886874261880896) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 55531981545509) (lf 7305631303900850290696) (lf 55531981545509) (lf 55531981545509)) (node (lf 3326235) (lf 101166881685552) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 286731) (lf 3211569) (lf 936857586492899398) (lf 286731)) (node (lf 53330676293663) (lf 9371900836136794882072) (lf 53330676293663) (lf 53330676293663)) (node (lf 56630687948871) (lf 1053962166686400576) (lf 56630687948871) (lf 56630687948871)) (node (lf 61029808365607) (lf 936823495592640520) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 81000834017446539126980612) (lf 3318163) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15503581351) (lf 8486529180390187106332) (lf 15503581351) (lf 15503581351)) (node (lf 8707800064226900869260) (lf 9372063002007264231514) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 110621361574202983892762670) (lf 720657311219318804) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 7748434236364146507923) (lf 981868290710913048) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11216124835161333678096) (lf 1117019159478976556) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 186922681647172) (lf 134702523662358) (lf 186922681647172) (lf 186922681647172)) (node (lf 2023543) (lf 936831192174034966) (lf 2023543) (lf 2023543))) (node (node (lf 10268893321) (lf 1080981567373705302) (lf 10268893321) (lf 10268893321)) (node (lf 434221) (lf 1144037459110920244) (lf 434221) (lf 434221)) (node (lf 14832738461) (lf 16443179112) (lf 14832738461) (lf 14832738461)) (node (lf 3252619) (lf 7674701308757696561188) (lf 3252619) (lf 3252619)))) (node (node (node (lf 873787397950718084) (lf 3277119) (lf 891817186803892286) (lf 873787397950718084)) (node (lf 123705863938193) (lf 9150611964845915668504) (lf 123705863938193) (lf 123705863938193)) (node (lf 1712327) (lf 1080990361923141696) (lf 1712327) (lf 1712327)) (node (lf 1108016365720617126) (lf 666609716973174796) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1302673) (lf 3309929) (lf 1302673) (lf 1302673)) (node (lf 101166882275492) (lf 128649974415404) (lf 101166882275492) (lf 101166882275492)) (node (lf 14027448519) (lf 9150666053121420951658) (lf 14027448519) (lf 14027448519)) (node (lf 140203773452463) (lf 891794096388620308) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117108525670547) (lf 9060220972) (lf 117108525670547) (lf 117108525670547)) (node (lf 3557072917) (lf 112155286831156) (lf 3557072917) (lf 3557072917)) (node (lf 12618104419007622332438) (lf 1103473178908606496) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17114783959) (lf 855768597904474138) (lf 17114783959) (lf 17114783959))) (node (node (lf 120407194837147) (lf 702645108243398680) (lf 120407194837147) (lf 120407194837147)) (node (lf 140200551833775) (lf 918834384642506806) (lf 140200551833775) (lf 140200551833775)) (node (lf 105785658223678075989245982) (lf 134703731245130) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3178765) (lf 101166210596902) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11074117765) (lf 3342663) (lf 8781587038866296668234) (lf 11074117765)) (node (lf 12013838499) (lf 963856087936040988) (lf 12013838499) (lf 12013838499)) (node (lf 120410416455883) (lf 9150621000632472748108) (lf 120410416455883) (lf 120410416455883)) (node (lf 13355938164155175485482) (lf 828753600296828940) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 3288473609) (lf 3359091) (lf 3288473609) (lf 3288473609)) (node (lf 24741897609229) (lf 123151745286188) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101206735) (lf 134699301978120) (lf 15101206735) (lf 15101206735)) (node (lf 132507192107217) (lf 828752501456273430) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 84023517438318590189256710) (lf 126450682724363) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101717107859607) (lf 1053954470104891444) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843413) (lf 1103496268921569316) (lf 1843413) (lf 1843413)) (node (lf 2105581) (lf 7674593220167616217120) (lf 2105581) (lf 2105581))) (node (node (lf 88521223397517) (lf 918817891967991832) (lf 88521223397517) (lf 88521223397517)) (node (lf 13624729795) (lf 8855464076158700388406) (lf 13624729795) (lf 13624729795)) (node (lf 6913024035) (lf 666607518621007880) (lf 6913024035) (lf 6913024035)) (node (lf 3227927) (lf 792726999885283370) (lf 3227927) (lf 3227927)))) (node (node (node (lf 9739988966106397196292) (lf 3424597) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15369281699) (lf 1053928081825726492) (lf 15369281699) (lf 15369281699)) (node (lf 42336231399437) (lf 9150566962934502342742) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080994218402152652) (lf 8781541968785162420236) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1204243) (lf 3383707) (lf 1204243) (lf 1204243)) (node (lf 7449600047) (lf 1080980466318344236) (lf 7449600047) (lf 7449600047)) (node (lf 5704933443) (lf 1103473178103300116) (lf 5704933443) (lf 5704933443)) (node (lf 679987) (lf 891813891356016662) (lf 679987) (lf 679987))) (node (node (lf 18143619768341) (lf 119855827861568) (lf 18143619768341) (lf 18143619768341)) (node (lf 16711622839) (lf 1053959967663112244) (lf 16711622839) (lf 16711622839)) (node (lf 121510733373595) (lf 1103512761998884906) (lf 121510733373595) (lf 121510733373595)) (node (lf 140754603131118) (lf 7674737335355692335136) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 2080595991) (lf 954846689523925016) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289283) (lf 1035944469373550656) (lf 117111747289283) (lf 117111747289283)) (node (lf 1603336999258325028) (lf 828752500516749320) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3326241) (lf 891809490222497840) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 548899) (lf 3326257) (lf 936859785516154954) (lf 548899)) (node (lf 53330676293661) (lf 8486466127796380549144) (lf 53330676293661) (lf 53330676293661)) (node (lf 12027736550504854511622) (lf 1026943867054456896) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 108203214782563847118798886) (lf 5682263784414951669772) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 918820095555379332) (lf 3440993) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 8486322024707295297670) (lf 8855473069064303984668) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1695823) (lf 9371981940512506298464) (lf 1695823) (lf 1695823)) (node (lf 132507192090799) (lf 7674593213570546450452) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 46732801122323) (lf 1116976279532273688) (lf 46732801122323) (lf 46732801122323)) (node (lf 1466419) (lf 1144050653250650156) (lf 1466419) (lf 1466419)) (node (lf 186922681532436) (lf 1103492969447112726) (lf 186922681532436) (lf 186922681532436)) (node (lf 8121147447) (lf 828750302701420570) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268876937) (lf 1008926172358901850) (lf 10268876937) (lf 10268876937)) (node (lf 35738356211759) (lf 1117018059967332404) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332690034719) (lf 134702925856830) (lf 53332690034719) (lf 53332690034719)) (node (lf 3350935) (lf 891802893152731172) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 3506497) (lf 7674755369545411149892) (lf 2483101701)) (node (lf 1008894837821505680) (lf 9150638986443679940632) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1613961) (lf 1117021358502264896) (lf 1613961) (lf 1613961)) (node (lf 66528037642343) (lf 6124994649384040972300) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1433735) (lf 3441003) (lf 1433735) (lf 1433735)) (node (lf 101166882259080) (lf 100059853537324) (lf 101166882259080) (lf 101166882259080)) (node (lf 16040714439) (lf 1103463281693196296) (lf 16040714439) (lf 16040714439)) (node (lf 9372026984762365821102) (lf 8781587009179482718228) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 702645114753925252) (lf 128651921014828) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 30239992635415) (lf 123151745286196) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430134423) (lf 1103490771094913056) (lf 14430134423) (lf 14430134423)) (node (lf 16577650871) (lf 8781541976481743814682) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698143899) (lf 7895909108658213191704) (lf 14698143899) (lf 14698143899)) (node (lf 4362592289) (lf 1008906378532094006) (lf 4362592289) (lf 4362592289)) (node (lf 193520556818464) (lf 134706147213416) (lf 193520556818464) (lf 193520556818464)) (node (lf 3326221) (lf 7674728331454972461094) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221798021) (lf 3342667) (lf 13221798021) (lf 13221798021)) (node (lf 15235080355) (lf 1053928081825628188) (lf 15235080355) (lf 15235080355)) (node (lf 120410416439491) (lf 9150548947436481200212) (lf 120410416439491) (lf 120410416439491)) (node (lf 131407411765419) (lf 765688909446594572) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 5436219409) (lf 3252619) (lf 5436219409) (lf 5436219409)) (node (lf 3288702989) (lf 131948912050220) (lf 3288702989) (lf 3288702989)) (node (lf 14027432081) (lf 1103464381473275916) (lf 14027432081) (lf 14027432081)) (node (lf 132507191877809) (lf 828753600967917590) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 118207768879251) (lf 139647037456436) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015642841239) (lf 963886874261880884) (lf 105015642841239) (lf 105015642841239)) (node (lf 1745049) (lf 134702523793446) (lf 1745049) (lf 1745049)) (node (lf 1941725) (lf 7305703374689027883040) (lf 1941725) (lf 1941725))) (node (node (lf 121506840682637) (lf 1035911484024455192) (lf 121506840682637) (lf 121506840682637)) (node (lf 15235375299) (lf 9371981917422762115126) (lf 15235375299) (lf 15235375299)) (node (lf 15369789603) (lf 7305586267904576503816) (lf 15369789603) (lf 15369789603)) (node (lf 3408153) (lf 7674701312056231444522) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1188963496839159814) (lf 3359063) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 30239724199971) (lf 8633995046589074866204) (lf 30239724199971) (lf 30239724199971)) (node (lf 1495237412451287052) (lf 8855464093750886432854) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 62129856929839) (lf 828744804740546580) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1812127763) (lf 3506559) (lf 1812127763) (lf 1812127763)) (node (lf 16040468655) (lf 1053959967663112236) (lf 16040468655) (lf 16040468655)) (node (lf 14430150867) (lf 1103489670777962516) (lf 14430150867) (lf 14430150867)) (node (lf 2007251) (lf 7305766419586253045782) (lf 2007251) (lf 2007251))) (node (node (lf 1261025489527685140) (lf 136348502523968) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12819259563) (lf 1008926169741606964) (lf 12819259563) (lf 12819259563)) (node (lf 120960977551514) (lf 1103490772168654896) (lf 120960977551514) (lf 120960977551514)) (node (lf 140204243271870) (lf 936836689732173856) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 6375596055) (lf 1035911484024553496) (lf 6375596055) (lf 6375596055)) (node (lf 15369609413) (lf 1144030862041055296) (lf 15369609413) (lf 15369609413)) (node (lf 130307497435301) (lf 747672311913824264) (lf 130307497435301) (lf 130307497435301)) (node (lf 3309861) (lf 891817192172601406) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335429) (lf 3506485) (lf 114361558171728) (lf 1335429)) (node (lf 87045020344130017658339344) (lf 9150566928849641881624) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 14430101703) (lf 1117015860944044096) (lf 14430101703) (lf 14430101703)) (node (lf 135805726941383) (lf 6272559594774731063308) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 253969) (lf 3391845) (lf 253969) (lf 253969)) (node (lf 12416589991) (lf 4295393324) (lf 12416589991) (lf 12416589991)) (node (lf 7449747535) (lf 9150666049822886068324) (lf 7449747535) (lf 7449747535)) (node (lf 140203907735759) (lf 891813891221798932) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 46730922074117) (lf 85770967187484) (lf 46730922074117) (lf 46730922074117)) (node (lf 3691405331) (lf 963870381587218484) (lf 3691405331) (lf 3691405331)) (node (lf 14295802005) (lf 1103512760656707606) (lf 14295802005) (lf 14295802005)) (node (lf 7986798679) (lf 7674593216869081333786) (lf 7986798679) (lf 7986798679))) (node (node (lf 12416458905) (lf 1053965467167572064) (lf 12416458905) (lf 12416458905)) (node (lf 11732417495893667069982) (lf 1117019159478976564) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 52232909938767) (lf 134703328591940) (lf 52232909938767) (lf 52232909938767)) (node (lf 3547567) (lf 7305676356389798494246) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630618117) (lf 3195205) (lf 936857580453101638) (lf 4630618117)) (node (lf 2617548835) (lf 954848888547016732) (lf 2617548835) (lf 2617548835)) (node (lf 58829979623499) (lf 1144050653250650176) (lf 58829979623499) (lf 58829979623499)) (node (lf 1621361844068098150) (lf 675616916899020812) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 1695919) (lf 3244399) (lf 1695919) (lf 1695919)) (node (lf 11745452195) (lf 981884780365135916) (lf 11745452195) (lf 11745452195)) (node (lf 62128917192781) (lf 1103472077786349576) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913489) (lf 7305604289999667413014) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 954848892909928580) (lf 4295393291) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11437512784544503578646) (lf 131948912050228) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1108003719927611542) (lf 1103512761327796256) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 206716307161192) (lf 828752502127362080) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 18143888236565) (lf 8855139800492854706200) (lf 18143888236565) (lf 18143888236565)) (node (lf 1597507) (lf 1080963973643763766) (lf 1597507) (lf 1597507)) (node (lf 15101206689) (lf 630578721601978376) (lf 15101206689) (lf 15101206689)) (node (lf 3260687) (lf 891803992664358950) (lf 3260687) (lf 3260687)))) (node (node (node (lf 188423) (lf 3490125) (lf 188423) (lf 188423)) (node (lf 1351717) (lf 819740898383806492) (lf 1351717) (lf 1351717)) (node (lf 981897982156300482) (lf 8855464092651374805076) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1071986469458493610) (lf 891813890684928012) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 14026940557) (lf 3449251) (lf 14026940557) (lf 14026940557)) (node (lf 3288719399) (lf 981896874993221676) (lf 3288719399) (lf 3288719399)) (node (lf 16175079633) (lf 1103478675124649996) (lf 16175079633) (lf 16175079633)) (node (lf 1153054011731837104) (lf 747680008495218710) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 118209782145171) (lf 963870384875814966) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802505322647) (lf 1035944469373550644) (lf 135802505322647) (lf 135802505322647)) (node (lf 2039961) (lf 1103496269055787046) (lf 2039961) (lf 2039961)) (node (lf 1720444884563640414) (lf 909828290536620064) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 990879889489084556) (lf 819738699360550936) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 55531042086981) (lf 1008918473160097856) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772442819) (lf 5903651732698609958920) (lf 15772442819) (lf 15772442819)) (node (lf 3195163) (lf 7674737340853250474026) (lf 3195163) (lf 3195163)))) (node (node (node (lf 106507) (lf 3359067) (lf 106507) (lf 106507)) (node (lf 10847144907794593103878) (lf 9371900838335818137628) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912724082829) (lf 9372062999808240975958) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826572574767) (lf 675621314945531924) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10403094675) (lf 116557292929035) (lf 10403094675) (lf 10403094675)) (node (lf 12819226791) (lf 1053962166686400556) (lf 12819226791) (lf 12819226791)) (node (lf 14698602707) (lf 134700107366420) (lf 14698602707) (lf 14698602707)) (node (lf 2023603) (lf 8781505945485701529622) (lf 2023603) (lf 2023603))) (node (node (lf 88520954929301) (lf 981901276059746388) (lf 88520954929301) (lf 88520954929301)) (node (lf 12752142506) (lf 1080983764853276724) (lf 12752142506) (lf 12752142506)) (node (lf 14832853205) (lf 134701986414640) (lf 14832853205) (lf 14832853205)) (node (lf 17249018097) (lf 7674593222366639472676) (lf 17249018097) (lf 17249018097))) (node (node (lf 12819112095) (lf 1143997876692058136) (lf 12819112095) (lf 12819112095)) (node (lf 15369543813) (lf 1035945568885194816) (lf 15369543813) (lf 15369543813)) (node (lf 9003074083391570215076) (lf 936849886690279432) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260711) (lf 104465953521726) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 548869) (lf 3244331) (lf 107764488405060) (lf 548869)) (node (lf 1318945) (lf 8412670144302153367576) (lf 1318945) (lf 1318945)) (node (lf 8412670172895966150788) (lf 1008926169741606976) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61029942616103) (lf 891787499318853640) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 42334217805837) (lf 3162463) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282290339) (lf 8486511165991677591580) (lf 12282290339) (lf 12282290339)) (node (lf 130305886822541) (lf 8634103167064992415834) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826438291503) (lf 7305631310497920057364) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14161207443) (lf 83571943931928) (lf 14161207443) (lf 14161207443)) (node (lf 62126769446957) (lf 1117018059967332396) (lf 62126769446957) (lf 62126769446957)) (node (lf 8043744303020015894674) (lf 1103473178237517846) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2040053) (lf 8781541974282720559126) (lf 2040053) (lf 2040053))) (node (node (lf 101715631349911) (lf 981902375571374166) (lf 101715631349911) (lf 101715631349911)) (node (lf 532533) (lf 1053965465221333044) (lf 532533) (lf 532533)) (node (lf 15101304989) (lf 134703731900490) (lf 15101304989) (lf 15101304989)) (node (lf 3187075) (lf 891813892295540772) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335443) (lf 3522871) (lf 7674728344649111994430) (lf 1335443)) (node (lf 123705863954589) (lf 9371954879332323426328) (lf 123705863954589) (lf 123705863954589)) (node (lf 14027382981) (lf 1117018059967332416) (lf 14027382981) (lf 14027382981)) (node (lf 1108016365720846502) (lf 7305577262904345001996) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 647215) (lf 3457383) (lf 647215) (lf 647215)) (node (lf 12416491657) (lf 123151745187884) (lf 12416491657) (lf 12416491657)) (node (lf 7449731143) (lf 9150666050922397696102) (lf 7449731143) (lf 7449731143)) (node (lf 140203773485263) (lf 7674701299961603538964) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 83418980732527781374738436) (lf 3490021387) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1466531) (lf 1080963973643681844) (lf 1466531) (lf 1466531)) (node (lf 52232641372183) (lf 134700509937690) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130775) (lf 101165405290522) (lf 16712130775) (lf 16712130775))) (node (node (lf 85232590831888008332066826) (lf 1117024658043895920) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 17114325175) (lf 1117024657037197364) (lf 17114325175) (lf 17114325175)) (node (lf 105784551419033653416149022) (lf 1103512763877933126) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260681) (lf 891813892429758502) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11074084997) (lf 3227975) (lf 1071965570348154950) (lf 11074084997)) (node (lf 6644097059) (lf 85766202359836) (lf 6644097059) (lf 6644097059)) (node (lf 99740291233317385855918090) (lf 9150611993433217990732) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1630363545429098538) (lf 7674566187574735667212) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 3288473613) (lf 3441009) (lf 3288473613) (lf 3288473613)) (node (lf 3288703019) (lf 116553870213164) (lf 3288703019) (lf 3288703019)) (node (lf 14027448525) (lf 1103489669972656136) (lf 14027448525) (lf 14027448525)) (node (lf 1657386792662138928) (lf 7674566193072293806102) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 47830836387863) (lf 123154362794036) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015777091751) (lf 1008918473160097844) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711950551) (lf 1103486373316771876) (lf 16711950551) (lf 16711950551)) (node (lf 17249018041) (lf 828753601639006240) (lf 17249018041) (lf 17249018041))) (node (node (lf 2214830101) (lf 1026904284635430936) (lf 2214830101) (lf 2214830101)) (node (lf 13624713411) (lf 8486466144289054965814) (lf 13624713411) (lf 13624713411)) (node (lf 7181475939) (lf 7305577260705321746440) (lf 7181475939) (lf 7181475939)) (node (lf 3277077) (lf 936839988938145830) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1368199) (lf 3342673) (lf 1368199) (lf 1368199)) (node (lf 10773132750418740527108) (lf 1008892084880932892) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1679437) (lf 9150666041026793046100) (lf 1679437) (lf 1679437)) (node (lf 16175177957) (lf 7453376395475658784780) (lf 16175177957) (lf 16175177957))) (node (node (lf 14027071633) (lf 3219847) (lf 14027071633) (lf 14027071633)) (node (lf 7449468971) (lf 981901273039798316) (lf 7449468971) (lf 7449468971)) (node (lf 1728595) (lf 1103464382010146836) (lf 1728595) (lf 1728595)) (node (lf 974931) (lf 792716004769005590) (lf 974931) (lf 974931))) (node (node (lf 7896026205551489900678) (lf 1144014369970962486) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076653869361651826838) (lf 1008923970718318644) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1558297154224275482) (lf 134702523826218) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 141304358953151) (lf 7674701306558673305632) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 2214846487) (lf 8412535036313332006936) (lf 2214846487) (lf 2214846487)) (node (lf 11953940565911115702276) (lf 981901273039798336) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 57731139018789) (lf 7674566185375712411656) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178785) (lf 101166881767472) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 548875) (lf 3244337) (lf 108863999950918) (lf 548875)) (node (lf 35736342732825) (lf 8043744270026546003992) (lf 35736342732825) (lf 35736342732825)) (node (lf 12027664488512300269574) (lf 1080983764853276736) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 56631493189671) (lf 936823496263729160) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 112710479126669) (lf 3342687) (lf 112710479126669) (lf 112710479126669)) (node (lf 15503646887) (lf 8634103132980131954716) (lf 15503646887) (lf 15503646887)) (node (lf 8707854109071898132620) (lf 8486529217773582450784) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507192090855) (lf 828752501322055700) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1220629) (lf 1035911486239457304) (lf 1220629) (lf 1220629)) (node (lf 16174686383) (lf 1117021358502264876) (lf 16174686383) (lf 16174686383)) (node (lf 186922681647124) (lf 1103486372377247766) (lf 186922681647124) (lf 186922681647124)) (node (lf 8523817079) (lf 936831192845123606) (lf 8523817079) (lf 8523817079))) (node (node (lf 12416393367) (lf 1117010364392734806) (lf 12416393367) (lf 12416393367)) (node (lf 434205) (lf 1035953265466703924) (lf 434205) (lf 434205)) (node (lf 53332690034775) (lf 134706147819630) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260675) (lf 7674728330355460833316) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1089541) (lf 3309887) (lf 936853182406590526) (lf 1089541)) (node (lf 725166411895472272) (lf 9371972893730832941080) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 1630345) (lf 1117019159478976576) (lf 1630345) (lf 1630345)) (node (lf 9076870067985174806694) (lf 666609717644263436) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1433745) (lf 3342697) (lf 1433745) (lf 1433745)) (node (lf 96768164659336) (lf 131948911951916) (lf 96768164659336) (lf 96768164659336)) (node (lf 16040730831) (lf 9372063010803357253738) (lf 16040730831) (lf 16040730831)) (node (lf 9372026984762366017742) (lf 8781541973183208931348) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 86321931657349) (lf 4295327755) (lf 86321931657349) (lf 86321931657349)) (node (lf 1387137825643986964) (lf 116553870213172) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12618104422856248573974) (lf 1103478676466827296) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17114783927) (lf 7674728324857902694426) (lf 17114783927) (lf 17114783927))) (node (node (lf 10537361555) (lf 6715317487938654404632) (lf 10537361555) (lf 10537361555)) (node (lf 140200551833759) (lf 954863182198341686) (lf 140200551833759) (lf 140200551833759)) (node (lf 1843297) (lf 134704133898320) (lf 1843297) (lf 1843297)) (node (lf 3195149) (lf 101166210678822) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221601413) (lf 3162443) (lf 1071967769371328586) (lf 13221601413)) (node (lf 15235063971) (lf 1008892084880834588) (lf 15235063971) (lf 15235063971)) (node (lf 129206509478091) (lf 9150666036628746534988) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407546245323) (lf 7305658327697637818380) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 5435957257) (lf 3391859) (lf 5435957257) (lf 5435957257)) (node (lf 3020251149) (lf 125351036977196) (lf 3020251149) (lf 3020251149)) (node (lf 16174948559) (lf 134699302060040) (lf 16174948559) (lf 16174948559)) (node (lf 132507192107185) (lf 7305649325995941199894) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 84023517546408279848181766) (lf 128651921014836) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 135802102669479) (lf 1080976068271767604) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711950549) (lf 134701181108260) (lf 16711950549) (lf 16711950549)) (node (lf 2105565) (lf 747685505382268960) (lf 2105565) (lf 2105565))) (node (node (lf 86322065875085) (lf 954846689523826712) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161600707) (lf 9150611981338590085174) (lf 14161600707) (lf 14161600707)) (node (lf 15504023779) (lf 6124994647185017716744) (lf 15504023779) (lf 15504023779)) (node (lf 3277079) (lf 891813892698193962) (lf 3277079) (lf 3277079)))) (node (node (node (lf 9739988966106397196292) (lf 3473749) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15369281669) (lf 1080949679992602652) (lf 15369281669) (lf 15369281669)) (node (lf 44535388872717) (lf 8412724221582542372950) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 5903633724897170210836) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 3408255) (lf 1543675923) (lf 1543675923)) (node (lf 11879702699) (lf 1144030862041055276) (lf 11879702699) (lf 11879702699)) (node (lf 5704933395) (lf 1103478675661520916) (lf 5704933395) (lf 5704933395)) (node (lf 1666396739890462770) (lf 936849887629803542) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 13745439023113) (lf 123154362794048) (lf 13745439023113) (lf 13745439023113)) (node (lf 136901614297241) (lf 1080981565829988404) (lf 136901614297241) (lf 136901614297241)) (node (lf 120410684874907) (lf 134702523875376) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153061708850118846) (lf 891800693458386976) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 4228112411) (lf 963853888912883736) (lf 4228112411) (lf 4228112411)) (node (lf 125907840311491) (lf 1053958868151468096) (lf 125907840311491) (lf 125907840311491)) (node (lf 1603338648727093284) (lf 828753600028393480) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3178789) (lf 8781541988576371720240) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195187) (lf 111063023206474) (lf 77978150488493595035746308)) (node (lf 35736342700049) (lf 9150548914451132366872) (lf 35736342700049) (lf 35736342700049)) (node (lf 98531217821735768159698950) (lf 1035951066443415616) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143526599) (lf 5903624713299868942348) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 112159850864772) (lf 3490145) (lf 112159850864772) (lf 112159850864772)) (node (lf 11879637157) (lf 9371981903129110954012) (lf 11879637157) (lf 11879637157)) (node (lf 5436465227) (lf 9372063005305799114848) (lf 5436465227) (lf 5436465227)) (node (lf 140203907735783) (lf 747678908312502292) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 29139004497941) (lf 1143997877296545816) (lf 29139004497941) (lf 29139004497941)) (node (lf 3691421747) (lf 100059853537332) (lf 3691421747) (lf 3691421747)) (node (lf 14295916693) (lf 1103496267982045206) (lf 14295916693) (lf 14295916693)) (node (lf 8523800679) (lf 7674566195271317061658) (lf 8523800679) (lf 8523800679))) (node (node (lf 12416393365) (lf 1035947770123173978) (lf 12416393365) (lf 12416393365)) (node (lf 69823350956087) (lf 1144039658134208564) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825498701911) (lf 134702925938750) (lf 69825498701911) (lf 69825498701911)) (node (lf 3449251) (lf 8781541981979301953572) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630585349) (lf 3522881) (lf 7674755370644922777670) (lf 4630585349)) (node (lf 1008894837821472912) (lf 9150666008041444212760) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1712265) (lf 1144042956669141056) (lf 1712265) (lf 1712265)) (node (lf 66528037642341) (lf 828744804203675660) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1695879) (lf 3457387) (lf 1695879) (lf 1695879)) (node (lf 1400875) (lf 918834384642424876) (lf 1400875) (lf 1400875)) (node (lf 1071971074416656582) (lf 1103464381204840456) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 9372026984762097385646) (lf 6125012669280108625942) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 7822122132367603810436) (lf 100064618266676) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 34638307581975) (lf 125351036977204) (lf 34638307581975) (lf 34638307581975)) (node (lf 16577650887) (lf 1103496268653133856) (lf 16577650887) (lf 16577650887)) (node (lf 9372063017957162926262) (lf 936833391197290522) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 14698111123) (lf 8264843990133075312664) (lf 14698111123) (lf 14698111123)) (node (lf 35738356162593) (lf 1026920777310011446) (lf 35738356162593) (lf 35738356162593)) (node (lf 193520556703776) (lf 5460866824533992112136) (lf 193520556703776) (lf 193520556703776)) (node (lf 3162383) (lf 7453376409769309945894) (lf 3162383) (lf 3162383)))) (node (node (node (lf 7231862348606289805445) (lf 3391821) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12013887651) (lf 1080949679992504348) (lf 12013887651) (lf 12013887651)) (node (lf 129206509461699) (lf 8412697198885266473044) (lf 129206509461699) (lf 129206509461699)) (node (lf 129207851638955) (lf 792710507210866700) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 9731940489) (lf 3375481) (lf 9731940489) (lf 9731940489)) (node (lf 3020201997) (lf 136347495432236) (lf 3020201997) (lf 3020201997)) (node (lf 132506252353741) (lf 1103469879031496716) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057660081) (lf 7305658333195195957270) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 100615985504407) (lf 100059853537287) (lf 100615985504407) (lf 100615985504407)) (node (lf 100617327796375) (lf 981901273039798324) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711852185) (lf 1103486373450989606) (lf 16711852185) (lf 16711852185)) (node (lf 140753864851676) (lf 855785095008075808) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 121506572181645) (lf 1053925882802372632) (lf 121506572181645) (lf 121506572181645)) (node (lf 8338874188302428700867) (lf 9150666024534118629430) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772475619) (lf 7674521149379438624776) (lf 15772475619) (lf 15772475619)) (node (lf 3490073) (lf 7305793452179133595690) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1122437) (lf 3408215) (lf 1122437) (lf 1122437)) (node (lf 56628003266595) (lf 8412670146501176623132) (lf 56628003266595) (lf 56628003266595)) (node (lf 114912724082885) (lf 9371972927815693402198) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826572574823) (lf 7305586274501646270484) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 3422740499) (lf 9060122635) (lf 3422740499) (lf 3422740499)) (node (lf 11745452199) (lf 1144031961552699436) (lf 11745452199) (lf 11745452199)) (node (lf 14698586323) (lf 1103490770289606676) (lf 14698586323) (lf 14698586323)) (node (lf 2007219) (lf 7674701301061115166742) (lf 2007219) (lf 2007219))) (node (node (lf 1261021641035644936) (lf 139646432968711) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12819259547) (lf 1026940568519524404) (lf 12819259547) (lf 12819259547)) (node (lf 990912328639266970) (lf 1103492971191943216) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 17249067257) (lf 936836690403262496) (lf 17249067257) (lf 17249067257))) (node (node (lf 6375858207) (lf 1053925882802470936) (lf 6375858207) (lf 6375858207)) (node (lf 13758931077) (lf 981902372551442496) (lf 13758931077) (lf 13758931077)) (node (lf 1099008066820260036) (lf 855785093397463048) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3162407) (lf 909831590682116158) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 1071971072872398928) (lf 1597573)) (node (lf 87046200935750735069642768) (lf 9371927857734559154200) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15503843527) (lf 1144037459110920256) (lf 15503843527) (lf 15503843527)) (node (lf 135805726941351) (lf 6493920523659648335884) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 385041) (lf 3424613) (lf 385041) (lf 385041)) (node (lf 11879637129) (lf 112155286732844) (lf 11879637129) (lf 11879637129)) (node (lf 5302214727) (lf 9372026978707803340900) (lf 5302214727) (lf 5302214727)) (node (lf 140203907735727) (lf 909828289731313684) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 46732801155093) (lf 954848891969896476) (lf 46732801155093) (lf 46732801155093)) (node (lf 11289650596080848748562) (lf 981884780365135924) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 9003002017000365523092) (lf 1103469879971020826) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986798647) (lf 747682206847385626) (lf 7986798647) (lf 7986798647))) (node (node (lf 12416393353) (lf 1080987064931844192) (lf 12416393353) (lf 12416393353)) (node (lf 11732696719620923834398) (lf 1144040757645852724) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 69825364451415) (lf 1103492972668338246) (lf 69825364451415) (lf 69825364451415)) (node (lf 3383707) (lf 828759099599880230) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630683653) (lf 3227973) (lf 936857581124190278) (lf 4630683653)) (node (lf 2885984291) (lf 1035913683047645212) (lf 2885984291) (lf 2885984291)) (node (lf 58829979639883) (lf 9150548943038434689100) (lf 58829979639883) (lf 58829979639883)) (node (lf 1621361844068098148) (lf 828747003226963980) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 927837191354318982) (lf 3285391) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 15772016811) (lf 1035927976698888236) (lf 15772016811) (lf 15772016811)) (node (lf 62128917192721) (lf 1103473177297993736) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856913457) (lf 693636812295585814) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 954848893111279748) (lf 112159246352436) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 11437512780695877238806) (lf 136347495432244) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1761493) (lf 1103473179177041956) (lf 1761493) (lf 1761493)) (node (lf 25233924214) (lf 7305649331493499338784) (lf 25233924214) (lf 25233924214))) (node (node (lf 18143888236557) (lf 9371648634557661675544) (lf 18143888236557) (lf 18143888236557)) (node (lf 4765294659) (lf 1116992771199598646) (lf 4765294659) (lf 4765294659)) (node (lf 17248821409) (lf 5682263782215928414216) (lf 17248821409) (lf 17248821409)) (node (lf 3293455) (lf 8781541983078813581350) (lf 3293455) (lf 3293455)))) (node (node (node (lf 319495) (lf 3178833) (lf 319495) (lf 319495)) (node (lf 55528357404707) (lf 7822239228152575868956) (lf 55528357404707) (lf 55528357404707)) (node (lf 1053955576194228418) (lf 9150611997831264501844) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1062978719843958954) (lf 909828289194442764) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 10805715081) (lf 3473785) (lf 10805715081) (lf 10805715081)) (node (lf 4228259887) (lf 1053954470104891436) (lf 4228259887) (lf 4228259887)) (node (lf 15101206673) (lf 134702523580428) (lf 15101206673) (lf 15101206673)) (node (lf 1085498367919390896) (lf 7305676347593705472022) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 118209782210711) (lf 981884783385329718) (lf 118209782210711) (lf 118209782210711)) (node (lf 7010591510958326464662) (lf 1053958868151468084) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1117015867253227672) (lf 134701315244070) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 1720444884563640382) (lf 936849888300892192) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 990878240020267148) (lf 7527091320773662916632) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 55531042021381) (lf 1026932871938015296) (lf 55531042021381) (lf 55531042021381)) (node (lf 15772442787) (lf 693629116385280008) (lf 15772442787) (lf 15772442787)) (node (lf 3244315) (lf 8781541985277836836906) (lf 3244315) (lf 3244315)))) (node (node (node (lf 221195) (lf 3391835) (lf 221195) (lf 221195)) (node (lf 10847144912192639614982) (lf 8412679153700431380508) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 112713566560397) (lf 8412724223781565628506) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438324327) (lf 8781325800401094754324) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 12013707411) (lf 117656804573195) (lf 12013707411) (lf 12013707411)) (node (lf 16040452263) (lf 1080983764853276716) (lf 16040452263) (lf 16040452263)) (node (lf 14430134467) (lf 1103512760522489876) (lf 14430134467) (lf 14430134467)) (node (lf 1859795) (lf 7674728322658879438870) (lf 1859795) (lf 1859795))) (node (node (lf 84122774184073) (lf 1008922873824018516) (lf 84122774184073) (lf 84122774184073)) (node (lf 12752142490) (lf 1117012562409111604) (lf 12752142490) (lf 12752142490)) (node (lf 14832853197) (lf 1103512762401538096) (lf 14832853197) (lf 14832853197)) (node (lf 17249018081) (lf 7305676355290286866468) (lf 17249018081) (lf 17249018081))) (node (node (lf 10671579287) (lf 8412634115505134338072) (lf 10671579287) (lf 10671579287)) (node (lf 125908377247941) (lf 1053959967663112256) (lf 125908377247941) (lf 125908377247941)) (node (lf 1099008066820014244) (lf 101164197330952) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3309863) (lf 1071961177267748926) (lf 3309863) (lf 3309863)))))))
set_option maxRecDepth 524288 in
private def p38071 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x235441551d78b2e2bc242ac83110a9475626984888fb723943ed51d380fa031c169803b01114746077816d0295473e0148406a39b07ec05f51cb85f61ae2877c6c3098902a605486c121dd47262f38c9884fb017c13e51c78b7a08c23dec7bd0151471642f84c0a38703a48e0c4ad017d46fe25a80bea37b0c3c05f51bb8a8a08da8dcc0e1017d1f1e45f87c6a36f0edc10e51b590861e828d9c7dd108946c60dd822ea35f0dac1b051ad81ba02628d5c0dd0125445e88b80a8a3530b8c87a51a781d24692428c8e710a1469617780bea34701fc17487b780b602a43db88e50f4201c400290f6a2fb013c04a511981d2467a423c0a9223205323ddc0a90f6e1eec47288d50f42211c8be840ea343036c8cfc06705e202fa8cec1ef00fe46723ffc3370ffd467607a83372269466e1d9830ca333135405f5197806202328cac0cd093e1e32892c49700b644928c9c0cd094a18243c6519181521edc472885f0985463e252878ca31b016c003806e8f831f04054517f80b645fa8c5c75b0741462602d81710299461e2d8907ea30b1e94431478d80b61e328b0c0a90a4e45828c1c791082946063db80a8a1df43bc186517f81521edc47287a100e143de87b827ca2fb001c03848cf91d2233c377517180b645c28bdc7a5101d45e68768074a2ef032c8bac05b00e945ce0cb81daa2e300d4036516f80b6443a8b6c05b006e01ba8b5c3b70619440e2d884c48fff016c88e888d0ffe09ec00880052205447602d87a90fa2447288bd117050145a60dd821e905b22fc41651678f9a1f7a883c0170152441c3c44809911a20228b2c2f50d71457e0f7807f22bd20fe46a883ea2c703ec89e51618f821054426c8311099457e1ce81a5105e22343f147b98f7202a2884c0a92212069283fc0a9098a41fc3db515d85ea1b6a8add1390439456602d80c3011201bc8abc7a50f614556278858f0acd454e2c78c928573020415c515190ce20c43da512f81b644ba419c8db1065453e27590e28f371e6c438514da13a16d28a5c70f0e794526477887f91d221fa46dc8dd11b51efe3df80a8a28f21ec44c88f490d723a443551458e32165c3b0514388621b8a8a0c63320e9232606c88c88907120c04b48eb91da23ac86c513f895e02fa3fbc0d70fed44f6032820306920582401c8e5100544ee46a87faa2731fa43d2c8d50f4944de0b8821ca26b0174054911902a144ce402880d06151ebe47387aea1e343c418551318bd643f637790fd113544be0268092a24f239c4025117a22e1fea889c05f224d2a5e02780968fef010c04947958ce62a5a3c8c84d01521e543e047878fee1ffc3c387910f42212c889512d8f7602a23c6c0a90f6e1eec3c3878d0f42211c889d11300e144ae46a8846a2531ffc446884aa24f090c13e512587861042891c1d1045d44861e18527082d447e07385bd046d4476036800302952036473880ca23712ac05f5115a22a02a23e6c8d50f9944663e6911791aa1eea88ac7bd2126052a409c7911025444e00384109193074446447c991ca1f22888c05d006a032c0b8910f80da43b605490ed0f411f8645f87e0a1ff43fc3fb510d83da052a885c8e50fed1f7647387dc9087239442151098fba441e47387b8a20b034410e80a921da1f9a3e7c7cf117e1ff2881c14b00da44063e490ff91ca1e823e1c8e70f8543f647688cca1f71e443ff50f991de22ce47488b2a1ef1ffc05487910f7d43d6121827aa1e70c24878c0a921df202c876c8e50f6d232602580928f331e6446450eba0ca1cea874c4b9091141a63879068a1cf134436d48278ef21a5c3b7479d8f3a209a872c25304aa1c12871c50f21c321c439f879b8f3623823cfc79f11d5437e10885b4a1bb05641b250db811e124a86cc70f0ec1206e474881a8f3f1e7c46b873ea1af1c1c3be8748a1ab431c2da50d38e1e1cfa868c24f0059433e10d85b4a19b21b428750cb8e361d8240fc8ed103d43262d990c790d623a444950c584524302861c207218304c40ed50bf89e2159a85ec1490679234646886ee90db237443650bb8216042438247d78f361f5a85cc86910fb23b443e50b790fa23b446b47978f2e208c19e50b58dde220446e88d0a16721a443ac8ed10e942c61bf8381064e0b0a857c705004e00a42f050ad8b1a023c11681dca157096417d82c2a1531c84853c1490a55429617b82c2a147162433583ff0911428639d909f8b66427646d88dd1129426e3bb8748a13313a4286424d849a092c1c1507b86fe0e0c627c24b189b0be41614c4b879a41ea623c4b1079a1192622cc45188e18c431b8c4c988f313c3198c4a988b311c62286351885425e18587f711ca202a414c8e5105142564249093917e1f3a848c0b70059093e126824f0e09423e06f81fb211b0614117508b8202141a840d0810985422606f81fb030a08c2443c8e5110d421e0be80fb026d08e62c28492846708e40568232a10b0394189508389824206421907f91ca217a83ec2f50d6d41ee258845ca0f312ac22e50778b1a1d5a324c43d0c9141d639e85eb20e7236444ec8e9113941c62c28756a0df10f42b5506d8c424162835c1010216076a26fc4cd09be02fa834c73d20cf1d7c832c8d720c723b447550618e261cfa82fc7150e7d417627c84fb0059416e18386caa0b3094417b8294a0af163c82ac4f10ac9) (ReplayFast.packedGroup 6 0x224c2d952c38b6e427439f4569a53615a2960c5930ad14afe470873ea57b01fc041856b09d643368668880a577236439f52b98b024ade0d98572a56b224c44a886b11b6143c373873ea567086c2db52b18266147a957c5d50ba600b2956c4b90b654aae287850d021e0f640f08493040e12e42db52a989ee15c2953c6f10ead138e34f869d017e4a9427185c0a54b08b411380be92e717442fc494d929a0e1c4b952a384960b0a94fc08300fa4a7a950c8db11694a7e25e8472a53b455494dc8812533236c39f52978b8e192a2b5c4eb0ad53cb602f884b225643ec896800d04f93be606c80be9d7f118423283c704713aee75d81ed1df13aee75f8ebb03ea3cb275fc1f303de07dc75f4ef983e207bc77c52958f5e2112949c3c325231044947d1b500e14a3602e8527119a42540a8528b838a02221cec2df076e0e72944c037250f033403852858bae1962941c2df076e1efc940c82f073949fe2c381e0a4fb00dc208927ba36a01ba93cc043012949de25786b2a4eb040c8ee527389fa15c2899c3b703d201b2891c1f3066e052a3f9c2c5047e44ca135c0e5224504a63e287f30f1609ac094527183f608da8f0c1fd046d3c2e36a83129e033c2c252842d1e0141262ef91e0a06f412424d84a5206d41268248499207149be01480ff02021094936c6170c3a1c12935c58b0ead49a62128438a4cf0bcc189526583fa08ba931c34506a20f3e1e883cf0e094986426840ea21302041729108a4bf1824039925da1fe09f28fdc00300e5423e8fd908ea4b722dc4408564a4b31a743b652578b1e087a92ad0ff04f544a6894827ea4a7126c44c525180ca080c05f524f8e5a49363bd8770a49700c4237806f2493455c04552478f56219c262524583f6490e0c3822ea4831a9c3b6523f8fde099a8e6c5d10bed1b6603291cc8daf1b6436b8756a47b030c018806ea4770b9c89652398ac206a291bc1ef034948d61d88321070548ce35b86b50bae197a918c3bf081d48be34980bea3cb080c03291e4a45b0d741aa8704a4570b7430386bf0d1109ae1ed826aa25344a420a52298bae18aa913c6610cbd44e689c821ea44b11bc04552238f4201c2242c0dd03ae121404a5221800e103a84bc2dd0c0e1afc84b827ca43f149c0a8521d86021ada90dc02704e1486632f85d10bbe09c290bc3c50849485629086010849484e1278270a4230cc4907c071241b43fc8d4520b806a01c2904d0fb0f5245d2903c70706e548164268410a4071824900c3bf082147fe07d8160a3fb171483a51fb846e161c0ef51f989a61b8a899c2db22660aea8fbc6650ead47d63e4910ca3e707940de803300d9120e06e8482a3e31e948ba51ef83761fda8f6d10100dd4746133838f01110f2e1e583c90e09470e0f88898a33b01bc880910ca32f0c043b483b0a0e31dec8385195819a0b6c01a82c5047e0aec8818806a327225c2d9436786ce058a8c4d103101d46060b8910ca2d70a048acd0fb0f5201c2890c16b22e90d9e39a836086bf0d7c37e8366a22f0a04888d1290821440e3d2807080eb016c03a50f780be43da476c05f222d23a6041919491cf0b748c9478780c21e1a472c1e72221237606784c091ab126c88148d385be45aa468c2e9233923362509120919701f48ac48c383ce4742460c069238522fe0f39188917701f48cb407180b601c2039c05b00e501be02d806e834b01fc0d2427b80be09ea046c07d01190aee04082ba834f01fc0d341a980fe06a2209c061082510460308410811301f4044444581061112207c061081d105e0308416882b018420a427f80be09fa141c05f05050a0602f828082a301740a8414d80ba05320a7c05d029d052e02e814a8887020c22144478106111a045c07d011511c625e84708893020c22448b791ba234243cc8dd10f1208e46e8822913f237444f485791d2215a3c5c8d50f1522ae46a88aa8fe723543f947c591aa1f1244cc8e523011e164728784909f239445d483991ca213a41bc839106d1f6641c87d8912f226444b48859132221243dc89910f521c644c887090bb226442e48b1919622da453c8cb114d216e465885a9143232c450481791da205a457c8ed1161229647688a4906320c4461488f906222ba446c831111d219e4188866908320c4420431f911a0c7a456c88d1181222e44688ac8feb22343fa483d917e222a3f5c8bf0fd51e4e47387928f13239c3c4481991ce20f23f8c8e70fe11bbe46986ee902f2334377431f90320c7a3c9c817063d005e3c980168f1f1e3c00b478b8f16005a3c4c789002d1e163c2801680db032c02d806ca3d707bc172839ca3d3016c0f280cd02e600cc0de806ca353017c8d4510d81ea017488650c58b1643128f1c1e523c5426e383909a8bf31c242fc506d80ce41b214ac06705290586032816082cf01940b3416980ca05a20b2c06502c9058e03281628bef1c242fb45ff8e1217fa2fdc7090bf517f638485fc8a3f1c2c28f47498e0e1d228b1c18122c541660339058a3cf1dec3ab51e5860244fa10ec7e90439456e03281fb030e0582036d15b00d9478e03f80f1037a06928f0c5dd0059477e3c18756a3bb01940fd818502c1203616f80d1076e0c22402c80d100901d60668074884b01a421251db8f9a20aa8ecc69121eb1de43b9482f911a20ba3fdc2e900be07bc1ce90f50ff6)) (q (ReplayFast.packedGroup 6 0x516e33b8612a8b301a403286ff0df214f2a2bc96b28ab0e1c4a15453848643da889c2e322255146475914aa89f0e4ca26c1b327e150163979404a89744e48b85449848e091440b54478e76511640b88d69243173c2fc47ff85d21ffa316c38f124118a631686f90c5136fe05980ab1b7d510e0078416a8831b5c159543f9f9e0b247f1543d8f92052aa1dc7790ead501e0b78e86a6c71c3c3ae4ddd847a4fca6e0c72b280d36fe0ce82369b7707b49b14db99b7237046db81bf1b7d36e66dc8dbb038637726dcc1c5037a36e2a1cc8970b6950de05980ab02d608dca0e54358cd2198422f5291802a00149485433840e0682a18c6670bed50be01b806f285b0f8ca15c8190f4550a62e285e8a83b0194031941ca84f1e84421840ea52b4a540455425a2e21e8413c8898a4fb0efc93e5423a2f60c2aa10c39306d150766f4941d1b8a0194031941f82da3742a0ec0651bd2018c6f14de99bd205c40b98e749bd33a140b78ec29baf0a0c3e781509b93375c0b68dc89bb305c47b04dcb80ca018c6ec8dcb1bd139eea0e816b016602ac2a98e7b046e508273dc16b0042006409d806500c639ec6ec8dcb82da372a73dc065283e39eaa10c06500c637a4764941f82d602cc0558021003205bc0b8823702763a2a829d0532086181c82250538c121844829541d8aba503a980d3011121506e4b88397134950663b09193a32623d2a0bc32106c950562c081b303b5504e6e386091b9950469fd90a89cf705cc73d540f920e50361c38902a81705c40b98e78a8130e1c4a5540780d2019c34b862ca7834efc9e0540580ce01941d3940386420da2a00c52b2166143284dc72321354ffe034806727fb173c31553fb90ea22429fcc4e927ee42cc85453f7823e4bf28c6c7a71092463420753f58caa195c312439d83d20e729f9c2dd21ed1e1e3c3827ca7e30c841bf53ef83fe14e40c68162a7db08f49f5c2eb04f94fa626093e7a206218a429c83f10a549663bc9258a7cb1a8c2eb8624a7c711fc9f0c3c708b94f7e397876ea7bb0b84063912ca7b7024c83b8096a7b3158c0d4518b83ee0bb48c553d783da03d40a853d580ba07d43df53d381b2073404953d187aa1c120bec17d02c54f3e17182828dc3014c28e84068dbf1b7c3a686e0a79b07cc0a853cb8afe113493953c9896619441ea845ea78f13649e2d2a5275d4f0e0b18368940f4f0c50389b9023e29da503c1170242281a9e1c9d314a204645ad53c1920224240908902a77f4efc48c811f123d4efe08c811712814ef603280bea777236444e85e8a7731a5c9dbc72b0ed94ed6388873aa7671cd438253b18b8e17a29d7c5870b814eb60fe932aa757164c9d586eb0dce191487c875ca757164c983939e8bdb1bac28585eca7531d540ee81db274f012c04b53a58b9e17da9d1c85d11454e862e392e70c894e7e2c98564a73b19c42e48644a7370fac1fe802ca39f006c8e7525da4ba01c29ccc8750a554e5e08c92fc904f1cac4135395821e143a9c9c7250e914e461ee938f8dde4e36438850ca717199c3ab5389887a415a740ce851d0206fc71050758e2a41d29c3c68b115a1efa9c2c5c70bd54e0e275850ea17b1c8485e53818e42052408c852b2166143a9bfc8a10bd14df60189293893e4a4a3cec7150f391e5e3cb88f08f3b0cf439f879d11c54dee43888e120bd4de62c98566a6ef22dc4785375a202052a9b9c6e50dd614a29b8c25704b21c129b7c74b064e1c1412c8382a6db415c9b5c58f10fe224c2da536981020b6c3df536781d213929b2c05f047a1e129b1c0f5108d04fe22f84650afe04fa9b0c083094222629afc2e903ee44b29aec23d04cd4d6e0259304a6b31c5c3af535781ca4c7a9aacb09071230a261acc3907122c42475c8eb11ad2c3e587838918694d4e2758566a6a313f495b534f8b8e17b29a6c46b08d238928ddc1fd23752bae5f7838915d54d2e363879911bd4d2646c886b0a1d4d1e1e1849f24f749ec2075149a292159a374c0e701b238aa1a0c499251e105219cc3390dd20d029a2c331033a4ce29a1c2c505714d0632187f2a67f00c4235808aa67b184420a533b8ac6110a99cc54906e54cde028813aa66b188414a53338fc21ecc045533183da03d40d2532f8b5e1302996d15701114cae17c80bea653199432d53278f4e01ba992c033019e01ba991c0ef01ea3852990c7890f454c7e0fe80bea63b00cc037484780ba211a8b3c1ed034a459c0a6531b80aa00b298cc77b0ed94c5e2ec93158e661c12402c2db0612201415c531385b608fc16282baa623129c3028410a61f1b04186530d83fe040c0b4530b8c8e4c261c982b706f94c1e44288f5110622c433986450dca1d72982c0db012d4c0e97e859710d24c06831875ca5ff17142f552fd89d2143a44dc615114a226a97ac4e925e94356274859721aa143a898c5c522614bee2cb914525f316d497bc89711e94bd68a2850f25e721b4478413f89fa15ca09cc13f003604e2978c6730ebd4bbe1fa85f6a5db0be41d852eb8cc21d5a974c0dd09c94b9e2f492e5913e22d2971c77d0ead4b8633386e2a5bf037404b52dd8b2616d296dc86b113a17a4375850ca5b313a4435850ca5af13dc28f52d58366077a969c7350a794b4639a8362a59f1e043ab52cd90da1432965c5d10cb14b261c9837ea58f15fc2298570a58b) (q (ReplayFast.packedGroup 6 0x30463bb94f0980730446178c1d18062efc2759576ab6302f423252c590fe4b12ad7c029003e04eaad6d2ab0e8156ae1c38bf0ab530e1c60755a7870e309aad2c3871871568e18b832eab2b0094aca477f8e0e1dfaad0c38717d5565e2759596a29f047c8a7559f870e3042acecba72ada2e2aacdc225017d5666114813aab2f1cfc46c886b10fe143c2b5810f0346077aacac0b708c9564e1ea8464ab170e9cac552ab8b1a2364470886b112e4aaaac8c88511ea1d72ac7c77b276d56362e48711288d562e3978774ab130f541e385f6ab0f096412585f8ab0b1c44a5b939cab071c3c94d9550ab03294c1c58b3894e329c4ab8550f8c6a558ca8788f0aaff18d49da551391620e4ca89557d87ea4e92abdc1ff020606e2abcc397164955de82b83170b9242d2abac6ed0a1d42e682b90b925f942de85b905e94e30e3c1c38a70aae718dc363557194b20e2c59f556f89661ad2ab6cb7f27562eaaab5c8d90e8155a61ec8512aacf0e4c0d1837eaacb173caae55638e2e19dc3ae55618b1e4fe2a75ca6d29d5557e1d28362aabb1c943124c2b986619dc615555b871e55661c38a6eaaaf0e3c1c38a72aaab048408f89beaaa719cc33f8b9aaaa313ac9cf554f805a0ca4aa6c5010e09552e3919258aa8f13acaa3856aaa93418c8a25547a1721432aa2d2590ef24a9aaa1c50102ba4b4aaa0d2db11b154fe090811f136154f62c99450aa771bf41bf550987565422a9cc0d5232154de1c58a4ea5c71c1c97155358f021702a84c7792a114f1e17c93c72655438e27490e2aa67438428a5531817208da0c8c3b103220d92475c8eb0e7d19362e4867f0c9954be2e48816aa5b19cc31b90eaaa571c6433791cb0eba18ac478840910f214a2a94c24b0bf9549e8a5873b0e262dcaa92c67320d1438e38990e2aa470154249552187ee124aa8fc70f2a3b1e7c8a2551b94ae54661c58b3caa2f23cc8a25515974a45145b6551391e61d7a832d06520bd544626983f50871543e46d914a99e733ec679875b19fd543633b9358aa1707e405f4a67871e0e1c5335509a54e1dc2a83c11f024226daa82c60921d54a8695093b4a5cb4b942f5550391b21ceaa80c21113e553fe17d86dea9fb10d40d054fb87162942a7cd4f5071e53de1c38a62a9eb292ca79c38b165d53ae52a838b16752466a758918935b086c4d654f18e461dc2a77cd3b1b6616c46d754ed997e0cdc65b52cda59a22d2a75c38f070e2472536c387071e29b2a74c2fb0d69539e38787150e1a0da459554e5967e2cec59b8b412296171c950864a923324641c5893aa7d3033c9f4510983de4422a49c4b32925226e318889aa77718cc9dd545b8e2e516a8c6c0cf23194f7603e93dca61f0354987535f80be4d7a981c71926050d060678340a51b07d4946526f896a49baa51c7132945538e0729270a8bf00eca2f546b80be51aa9d5c67327554f660f893d8a6bb00d49ae533d894e4cf2912c0c924494d5e1799356a70313a49c0516781ea459a945c039251547e633491f8a497032492551f382e647ca46ac0d311a9234e06888d2919b018446654cd8b025332a60c57d2981525624b9494a9c316fc6df5469807251a20bec1fb02f94fbe08193eea9bf18c497f533585fe4cd2a6ec39721954d462c0935092e7199c4b9524581ca4912461c05d118522ee06188baa597198c96553b98ef24ee2242c04b090942ae32990aaa9b7198433494d929b602c404c80972996007c23154db8cc219a4a6c846108be532c00f809aa9b3531ca6a8096a9af013413852b788c2117c1e992b6a9ab007400f94d3858602f422f54d18eaa1d343b687730df60de42b954cf8c221e1aa66c1b30ae9532e3aa94c9836615cc3818382a98f02bc05882c30056117aa5dc4bd0b6524be49794baa98b1bf41be479b8f364182a61c71321c24fdaa60c1b3293524be1c68387125d52fe1908360a97b4a6c82b54bb924e0e2449e54b98dca192aa5bd2a10e7d52d6948827ea9671c0431554b18ba2198c2fc54af819a1e1aa56c70306c944ce0b98033226552ae1df8412901b0b1440654a989660bec32a86b28f0f4a443c354a788ce025a9e7c243279d5296028813ca69f0f749a754a389d214b2a50c71d0e261c646554a01945628041ee8a0aa93f036c18948cb8062232aa4ec23d05d209ea93cc0d724f1526e27b8572a9331c141e594978bb600b2875c70f21d61d72a4ac3c108d2110aa49c655027d429612890a4a92301042f383e2a91f040c89e4e9b8cca177422886588d63092414a46af8d5e02f4358489b8b8a4bfc33b889a9d1f3a6c6e282a51d1d41fe16f80d50d8641fa883c07f01ea07b48834129807e04a2a46d12b081d4eee38885c527761cf29f5c61127d51dfe3bf8756a91716340f054898b12147aa43c6f50de214f2a42c1cd0129520e275850ca9031e7c3ae547f838e087aa3ec2230716087aa3dc68f0c514da615c880926d151e605a80ab062520d644b88348b77154411745b98b7616e43ab547783ea51d6293814ca8e308f416e94710f6244ec13d947386620dcaa38c2d3011151be0fa814aa8db0e2418552bf83e61ffa43dc7130a5221ec95f546383ce032ca315469838a51a2a35c08104861e22a34c0c50115519e2fb86ff0a3d519603480670e6218aaa31c17128c344e4037545f85a60232a2ec23d04f5) (ReplayFast.packedGroup 6 0x5866ae89617870e57eab02d235216157ee1c68ad8aba32accae1c389168153de1c9831506f953461c38c14a5ff21f4aa84a9989ae1182547d5e9151e1182524c2b714912a4eac495e708c92a3e2c292e294eb04644ed4a518de21bcc3124a498346217618a838288ab06e4ae18380810f2174334808708aa532ca7c445588aa21743348a51010e2924a7b4a558a4e38b2524c38f08a9227e45a889f25fd115642e866914a253d4043c85d0cd2199c3aa87510e9a10ec22a93b92bf6532c5248087071e2a3c53a8a992ba22a4a043c08714a9292642e866908aa1d543a687512bf6578c524838d2c09532e3aa94cb256e12cca685605ac0a0e1c56b5605a77219a4b028387158a574456856058cce545e1c38ace94931d543a687510cd257ec9dc8667087657f45248b4b87122cfa524d60314920e2416b8a47252e0adca654a4994922d2ca6588d9056e545ab01c389166d57f6b028ab0abf71c8ca78954b0eda117c9e483d30ae60ddc3824949856e4a5a22ac85d0cd22944a758455071a25229d1c88b1095252622a885d0cd22944afd838f08ab21743348a510cce10ec22a89492bfa0f7416b9297059e0b2c9d142d787ba0b5aafec66907222922a79c3891659115642e866914a2115451c54b78b2e1d72528c7550322532a4a4c39114a106d60da83ab0ae61bec3b848a5914a235a42ec85d1292578c2bf87792bda57f28a0c5c50e2245025f9c3170e3e205a5afc3110dc5252642e894916be5854a7c4b5fa9e6252442e857f16be1e04af6960296bf21742bf92e308762524a798b5f17de298ca6482b717d62fcc5fa92970e1e52da5afc43b129253cc42e857f070e2d7aa8bc8b3252d2d7e5af8a4b16c62d6c5ac81b326a253242b98b55056e1c0c94b837f11620e4ca8b54f3871e2524a79515da2ba1b8a4a4d61710ba2524b0a95e310b20e1cb0b5165a2ca1b8ab0bc85d12925854afcd5e32bf158562bf95d5089a06cca6485730dfe1c0c83d837f0bfa0be423f840305860774acc80232759584e380907aac230c84af9c73306c92c3e2e78a438e6657724a4d5e310ba15fc4a48b0f0f0257b45215549817208ba587c94910ba2c3c2bf92e317572b5c52cc38d167d290e52c838d25c6290a52cd2e314b12c3e4a4885d0afe2eac9718b0e97572524af1885d0afe10ecaa495f303664d44a6492e30ae60adc381929706fe22c41c988f3070e2e2c5b89145175557ce1c38389147155269718387172947e61c38a50929325248fc9395870e57c28fcd1f91292578c42e857f2baa113421d94e510b206cca648573056e139c381929706fe22d417c886d058600740119599275a4e540ed552b862202faa72c38d159d47e61c3894992922e66556838916752526af1885d12922e643c095f3148d2e6659b857f089a10ec39c8a4716822cd40d99351299215cc59882b7214a539427386fb0dfe165c319952b0c4e2ce24a4d5e310ba113421d894917320e242bf84d72a6a1e044928a3929924a9417791f897330e245598a3915362e645539351072e235caa48aa2ac1f0e24554494992920e241908925156628e40d9935129920dfc55182b705f20e4c1d29297017e22c485688f3228a2a9a4a4c3210afe57545288949036653241bf82f9074a0b0c05f801d2b33023c0ee959903bd58363be8b4cac17135c2e0560990e61f640bd5607829221cc3ec8174a37b0c448de4b99a0be2a6a5c8c4d30db52d36394836d0e9128ee391876c90b30e3451d4475897219bc36d4087969a2ab45c88b9907ba021c2e2847510b2227c43685e90c662e8c2a4909916d92d2e5a593b5169158165548a9f2ba22aaab01d4f71495026e026809aac031b7c314829f0871217642e94c92bff578cafed5f9071a57ee1c38a3aabf328e41c48a46a9931604a6453d187a64f42a6cc77d0db553564908629052e1b7aa69c5c90cfe1912966c749053a1b7245cc4dd0db511561c58a9c8323534ca6a94d9214a4adc0d9935103ba02f405d8455212215cc0ef90b104ae1bec09d817d03212176966885d117257de1c395f5871a2b1a45cd4d329aa53645258581036607740ef8193027521761c792cd29e50b5e45a88b9113e21749a782d708e957ce2c095ed83661d5c37a8572abd712cc05f55e18e6652fa966d5e329a65784a6c82b7087657b496695eb2be30e3456955eb871a2b1456795eb14754b365239351259957b6af194d32bc2536415b8387087657b4af7c389155957b61c48aa9153e28e4af5c3dd252e16040d981df116a15cc087886d09ce144aaf4c77d2bcf12acaf2c4b30db5578e1c5838f07222a72a69c0270052534aaf0d4d52b12117cac39090abbf2cfc59b8b2d2ba22ce29dac63327695776147862aabb7007c04a53a3a69e4e8c23a55d987aa17825f0c38717c1575e9cd85f6abab14140db85728bdb17b428655d38956117aae8c3dd2775573e1d3872f0ee157361ee9098ab971cc431255c986424c5aabcd57917494b365968b3716622cec1ee929709d24b32ae3c3cd0962117aae2c70306fd570e0dc9234a98b53143b855c189d613a463455b5815a56d2510c215041e2882adfc12d005956f61e3851d005a06bc0ef55bb88ca12ac2495501aa0229a2adcc0bb076142762da909d0e7556de339859f21d556d60dc80b100521192ad9c59718d155de2c484012561)))) (q (q (ReplayFast.packedGroup 6 0x2f4255802b07a60f1c2b492590dfa300c2c195350b76147c0e582c30705300e92c872d0e1a10ec1c38b4b8e7e23641c6887f159a2b2c82b8ac88ad3535444f8463078e0f4c0158461095602ec05e80870ad2160ca9a85bb0a3e072c16196048ad3535444f8463078e0f541e9801f08c212cc05d80b1017a0e3c623808708762d2c601858b0a3e04c411b8387071a162c04b95b115b22b2c56681dd0b26068c2b44c0380521c2c0dc838714e62a6453595c9076254ec3124b4ba9aa227c2318387278e539244fc0870e1619a42c4943b1806021ca6a88592b2e0e1c2c49595188e227c1ec8401078e11fcade846509664eeca6c959e913f10ec6238b4b113d56c638795fa9697171c623843b2bf62a64b108593169619bc26996012b3f0e34568489f8b8e307c5668c0704c6227c60b83f30a7e134c21c8bf90b3e2d2c3378629053e1b7a601c0872b2e1624334870b2876300aacbc5890cd21c2c9674c03a9aa0e1ca72843b1846300cafd96212c4e164c1c684db15a155c6ac495b121f1559e2ed956706fa1bec1d88291852218baab3c027064e52641be87330761552e3fb84928b7702ec2c185ba98df167c63755458e020df2a8bd14d0e7d227e319889f29a554262ea826d0bf153de33393a4a9b70dacaf054d9851218a2a6ac0872982216404394c12bf116ee05884ab0b7654d2a62c0510a3d4b062c9888111e24b049edd56721b14f1e3339588a71b199ca6c52a18e0e0c843948704a1f353dc1614ebf89e22b92611c667095656242324c038cce311c2e794d50bee12cc1f7846495270ec41be408795260e1c0434b4b8c8a43e49b14087810e57d2570c3210709112e05e80bb089600b41d8832906f92a66a69863325412a4e0438a8f965e22d61c48aa089b7534c87c962c810f021c5cc95f1010e0b5e1c38b9884570c5c9c8408784561de404382d7151e136c45a4a8f810e552c2308669151d22d604382d7153208ac3bc88b50cd21614a9a8a931d7d2b7e9d8938d11452a4e2c286692a8922d604382d70456118423180bd016200ac014801f012e0b0c45a4a6d89d231b245ad2590e1a1bf405d93b9087629b445a87550706068c0dc8adf15c2567caa383dd17c122d645a885894db496437e93b9087657f41c181a307122cdc5998c23165922d62c3954489b7199c54942d785ae021c333822b0ef22a4a16bc22b0ef20b5c33484db0e0e41dcaff44db916a021c11582d714da565423283c716961a7c26d8859870e0e3c42c44db8cd21634a8480bf09b6436a5a5c4650056300a536c6690ef2132caf248b5810e08ac16b8a6d0b8e19a49dc87792b2a10ec5a5846500560f1c9e3866f0d3e191416188b5298a236c1d580bf09b64f6c86dc58d21b54f6eab893b52b014f1e0438465005608ac16b8c038cd21de4aca90f50eda0ea41d586fd0de202fc16190772b6a0e0a5a5c22b05ae19a43bc92590de241dcafc4a6d8ef2573c9dc843b17062e545bb8b8f1642172438894bd16d21cb43b6866f20be2364459864485af08ac3bc95cf2772021c21d846108c602f405d92592a9600ac01486fd0e1a1cb416b8a6d0eaa536c1618383034606e456f8b4b15c32b841c386332b2e302a5a5c38718052b861c68b4b11b21cec570959f18470f74aa34b4b90fe15acb1a4adf871a2c1cacb8af894db021c11587791695115660a8bfb2172302216bd5df071257f2115d61f0ab24f1c043866908c212ac3aa961f2a6a118c00f86670052536c21d82d7173229b422a822b27b604ec0ef81a32a8e0f7456f4455870e308a16bc2d7010e4f1c3aa94db0cd2587c23084ab2a6a02f4231802b0586007c01480bb0876545c22a822b0276077c0d1838d2c46551c1ee9637870e2b12a8bc2d7278e199c326c38d2a2d0b5e21d8087278e19a42308463017a00ac16184ab0eaa587ca6d86672a6a0b5c3a883d30176580c2e3801f00521154b0d864d045613acae48a4902760ec438781df06fa068c18a90b50ad5580eb018aa885af10ecb0b82d6ac670e1c56c42d796a62e5c5598b8107ba0b5a56fc38d15bd587e04393c70cd2118c230961f017a00ac161801f005202ec05894db0eaa58cab1ac387159558ce22a855d046e04ec0f0464dac361934b18cb3907122aaaaf4d5c907620df4450c6fd0c490b5e275850d05ae21bc94b88a105964d3aaf3c11f0a1d53de2ea952888eb1d7423a85b2a7b72bf41c68b7aa78f4f1c04393db29ee11e497154f78efa311c36d86e322ba12cc35c84650e4a0f543a4829d0c554f6eaf484608c9b13ac2e4867f0e2e534c32688b511de22dca7b875e953312ac54c4ad7870e2b5a9e3d61f0f02021caf3858509ae54d475f84b30f021b6a75fd59508ca3afc00f80d927b64f4c04986f707060dfc11393c6abcf587c3c080871697579c2304a4996962ac2326c5c909d621fc45988cf0ad62924326562fac362a9caa885932b0622145ce88f52c592a9e5538b34985f0e1c617562d8cfe1c5c3ae562b862e4aee46792baac530f7496d55e1851e5782b12c4eb0b8e1c3caa885931102220c44288b7116223d418a929726124362b0fc08708765864b12961e95af0e3456b5627871a2b32b0fd61b2c3e2cfcac18b34ac4b588c1c3838d159a560c56b5623870e58861c68acaac3f2a9cac1961d87122ac2553c389154d586e59983891549) (q (ReplayFast.packedGroup 6 0xb423083d70812106cb188613a8b6184c3388ba4968f1bfc5a385fb209f068c83d494f929e55b4a9388d720c654545c395252ba12e1e557838916792d1e2a08b8b2c8e24fc2738b472ada590446c81310dfe1bec82785fa968f2dd45b38b47170e2e345c4964d087a167c983564d96ea2d1c8378b86ac8f162c2aa851f0e061bfc5c5893f0a82590c0d196470bf5592e055964989ca10e2b23cc230df6139cb2088d9209f413c9ff936d84da4db2b22d06116dd413e827957f113f227c5cf5643ac4e0dfcadbc1fd03b556765b7915516f955b65d38ba316fe2d4421e956ca6db09bc82e504f84de25449b64c2397462dfc5a8843d2b392e2e2c5866b171617dc2ff87010ba641ec0e795ba971719ac2c59466929f2dd45b38b87171a2e2cadb8b88927f15042c5866729ee308c2fb86ff0baa174c28f8463025a04cc0169091016a25144aa893f129e251c4a586b90b2619fc21e904eac8321fcb20838916762cb48378b32ac832ab454f906f1549308e54c8c228a830fe42a0563fac6a0dfab1ed635005a58ee0d78c02ac73559c0d795672b9206ac0b15635864e0ca401652e7874e313639792e706f91506a60854095ff1cfc372c7150e262ec22a0c6e52b66162ca1d8c4d15fe1504b1a561f846e4ea257fc58b0dca50ec62695292b6614fc1c38aff15ad3136b0f866b0b163132b0fc6e52b66162ca1d84f52c3e58d61c3838d272a2b2c5628ad516962b22b13c1db03be036411b4affac4e1c5457f562797662eb45d88bbd17762d2e25e962695ff0e349ca8b4b15fe2b2ab13c43d15f9587e37f96058cd617daaddd5bb092154a63848321074e1cbc1be9605058654a49b85605874e0c841be82fb2b15580e17782c2abe309bc2fd55c986420e9c39794d306d156a61be9545a1561c12a94c7030dfe573c1d3874d2a520df2626c51f189a12440e795fc989b19ac62685f6a8771c24333943a8dcb5304372530b878e117a956c67326c5428e38483270baa1c12828c43d27551b96372961695fb163c96290568dcb0fe437248c78b9219fc98593588dcb588c46395b320a2164c57e8387071a4e543728ad527562bfe21e8ac48dcb19ac57f8893112222cc8318ad50ce61d743b186e50726191c2fb82b72a892bfe95690a295fb162cb018ad6918f4144ad99605118e56a41c68afd15fe2b7433984bd2be2165c8c99362ab530e1c1c69395158a10f4ae449358e660a3c2e78626918f4144ad996050b1619ac85184910972024449a95a90e1e231caf485f70b9e265cb0049358e1e164c49a838d0e7e235c831962d26c619ccabe8b0a926b0244335838d126a58042fb5605984653dc9ca96052c45584e2cb8bf6ac0b164c1c3838d158a2b4421e84da9847199c2c584910bee17fc37f8701184641eab01c66725c558062c586ff0baa174cadf851eabfb17dcb0985fe918f4a6446355fb8b3e4d8a9a5d34b229557e61c98582abd319dc31a86c4aafb19acabe55b58e1219ac83b5051871a58cc1c695b329824e5454c95e915fe19ccada846115ba12ac25984bd20a2165caf8c53f15e157a621d95c9a7560e1c56a55b58cd60ffcada85f6ab7b167c3ae55b58dfe3132ad9c38d070e2b322c1c72906420df41bf90a5035606bc2c155b1821e565e10381daaae3068cab3c321074e0dfaa9dc321074e0df2964d2c92289544e1ea85f6a9d71604a6481910cd65852a6ac72b29314dbe2cb90de94771ddc51d4c4d8b120ffc28f866b2b2a1c042ea83d51806119407e80bb095631340dc536d84da4172973d0a5235d4a5e59d870f0b2653ac2c5851f026218bc4eb4c7182c214f254cc29117320a449ca48a18cd24b8a2f5c387184116ee2c995b28523021c2a982908b070da4a5f836f02c515a61cb914485230a44524829115ad112e2cf859318e10a46a6a80870ad20a442308463095600ac1e983c708961de49dc92590dfa1cb42f585832a6a16ec28f81cb180517ae231843b1142171cb188633276a2364553889d10fe22cc2f5929705962a9482b8aa291430f1c1e9870b087657e42c5851f0eae04c433389d317062ddc59b8b6904364db244fc70f16722e145bc89d50b2618be10d9516889715a4a6a829108c60f541e9802b08c212cc05d80bd188e021c385843b278e0b0cb0195d1153257a4b184291810e1c2c334858928765354225802b08ca12cc26580bb017a0c9c00e80870ad219a4aca8c470e1610ec44f88a12ba20a441ec862f25ce58c2148c3272ba21c2c83b802b08ca12cc05d80bd0b12311c249951326de1bec37f82912c61534e852837ca6df147c0e790b126de0ec4399963091432284b0152e7aace4294314462f8b8e534c31992e6852318bc14890a51525544e21d8a9885231bfc37d8290914319a41ff85d50bed112e043856929aa19a4aca889f0896134cb0195d10802417445044018b121002450c43b15321c3c2e385892b2a55dc4509630a9b30e2459a48a1914211fcade48a1aaee16243349595188e10ec249851f025a073c01683d5114219bc34d86452a2642c2450c8a1180510060488401092531362c49577005a0f1c2498c23839e147a601c383189a0dfa225c5890cd256541ff8c232b1255c4601849308ca0c84048844a9807162433483ff18465624ab8849308ca0e0c04881af2121227eafc8569a9aa021c44f846108c6) (ReplayFast.packedGroup 6 0x30761ec848896072c0c1c48c1c8bfb13ac435887f0a1a143c82783d9021e068c2fe557f97ee0e24578556f82764bba436c88110da520aa95c435056111d638c859708e90fbe4b0854107de54ac2c081b321362e94638d2b903661604638552b92c20fbc3bb95b52b66150483754eb872630429d5c04f03bd4bb627890b98b1e42a2837c38d070e57dc9ca8acb158a10f42a4855d1592270c08f90b88ad710f483786eb0c8a19bc51d44db8cce1ddc9c686e322ba1a74a9543ef8a8215acad98541071a0e1cb0b95f7272a2b2c2c983ef158a10f4aa893ab09b6220456a8ad110da53dc1ec948287df24b43358b4b07dd4ade445863a87df2f541f75173853218aa87cc38325da0dfa4cfc01d004e267a851c3fd0bf531c63818505180600744cf4ba5833a45ca5bfc7772b9d26863358b7e932b0bbc1be43ef8bee17e41f7899492c311cc4b089a1036616042ba92b7299602dca794a498ce61c6c3ae49a188e6216e2a0856b83661604a75857488e7428cb0d90a3149225848518ba5154e15045cc8a8f09d62dc421e90f90ad62204441887f10da216c449850f29062e1c08783d9097a561423985b72c62021410393a50eaa07822b5c43d21f215ac82b81a31342559c5c395852c621cac5a784210c56152c852838307021c0c19483ab18e154be1c48b16a1f31de487c8881110621b4458948307b250c42e186f90c8a19bc3b650f98cce13ac2b581a32bfa43e49dc83d9062a520cb1888690e2254baab6c1a32b2d2e964b090a30a822a9c5cc8a8f174a1c04ae89529a5fe0f64a189528a5ff520c5b88869087a4bfa5d2c54112c2428c5478ba52a532e1c828d5d120a22dc25d2c66721f2068c5d2888110da520cae88b7107b210f4a7b962eaa4f047c9c155158cce53ce87c95fd064e0ca49cd53078e624c1a851d0a315ad539e144862aa8770564ae4531586d64372851d0a32c454a661259602a147258498a95b3071a0e1c851943b2972539c44092990e2a2ad2a73c387071a4e5421e9057156a2b2438a914f0a96270aa5cc387071a2b12a1dc387071a13acab3953b03460adc9ca8ac5087a41bc4408883253222c4a5c539d8b9e17ea9c4c4212b95217615b885ca6f31ccc983536d8cce17fa98ac5412bed4c1e210862aa1c31c548709482a13f427c39f45fd934241ec60185fd003a1d549774ba5a09e15ac5a9843d17494bbe0ed81df01b2025a962c4eb20dd4a5e33986c4a1f3268483d85f8a16f1c242e79314a147585c1c683872b664e545628acb087a560a827c4eb26f1308e13785fe97ab17542e9963c97472b5c5244b8babee2a3a4b0c66b12c22dfe4d092ee92c319ac4b081b316962d1c9774b4b8b1a19ac00f8091080656ea5a3c5d50ba65164b1e49a18e021754601499f8276590a4b0c54112c219acb0a94cc92c30fd44b0499dac6a0df215ec02304b60af405f499b8b2e4fe24cac26d2c792586335854112c22dfc4cd899d12ff24941c4893a92c316343358541133650ecabe8b7f2b762674048808f004202ccaca940512c2122425c897f0276589c11b837303465074485889f121925fe335858d2b2a122425c806500c6008c5bf95bb12fe06740cb81db034626541c3896a932b227c1c6893292ff26540e6897e933b56d42c6866b2b762d1c04886fd0ece2d2c1be499bab6a1634335854116da1e0a4cac1a1039e25fe2fb8701180525864d0899f12fe26544ce8961133613ac18b86352b192dfe2e985f6968f163433595bb168e0244851963c96db021c8ea4b518e1e1c543888bd4969743e405a82bd2c792d1e37f87030a0e17f4592c1af20f515061fc85530a81275e2c78afd0b6610f444a887913ad227e8aa858f25891506a60853f0a81184e39d88d911be23845cc88570f32225c5b884bd087a1b2c2db847307720b5454e45419716184c2c5943b0a822d445538b4b0b16184ca1d95290a822e845bf889e93af2db44eb8b25168e13c48544b7f8b16147c099812d28761c245bf8635252e5454b1885fb0e56093c016841b0c4a0f5c355846096ff1cec46c8b9910fe2d3cb0d9057087a2dc6a798a9e96a3162c309943b1716308a5a5cba316fe2e9c5a88b4b16e1308e37f929726da17ea5d0c7150e262c725c0c38915352d9605c83ab21612d3e551838916612d1e5bd858f16d9184ea6085530c25253e49f8b810b1e2dca49fc5970b262d92309c53f0c25227e59390b716de2d3c5be93891741184e2a09647026224fc5c58c23026604b42c587090f061d5c5a387030dfa1c041939297005a184c5c38635209e227a309d29718462a9c4a795270726236446f88b3114e2e1c3099641034642c405780b92c3d4a5e0318069015602dcb244613805a184cb18904f883618ac31283d7051a55ba309c6e70dd6413c1eb84090c25413e21d939d174a4a5c5bd4b478a822e2cb23893f18462a9c099812d168e4c1ca8a85fb209e539aa8ac5d50ba6173cb009091084a018cb2554e78e1217ec382907b0356545446c96452afe539aa8ac87f2b3a18d4a73d6310e6609b4a8a837d214a0b0c05a82fb29cd54561d880b506020bf4a73c02d083618a2983d64702622d1c2a08b8b127e308c5538133025a253ca93839311b2237c1bf837d10fe229c0d181ab214a5674b20816329ce1bac98385d52c0202d416153078bf6092c16180b5017a))) (q (ReplayFast.packedGroup 6 0x13c42cf91490ec10aae1558aa6a3af009cb1d506f871a5362585c09129152a9ead98aa69493077c0c981dc927f4be43b048a18652300a442c0512435220e2c688a0910322bc1c6893e8ec74becad892f488ab0e3458542aba69e115415591d729aa15243b188811492164c1c38b99169e10f482b888510fe23d44499145076a16d2440d0e90ec71d8c57e864b153a154c837464b871a2e645a785c7087a1c6427890571102220c44288b7116223d418a864b261245128ebd4d51341432e37385668c9b19345544ac18b8e1b1c16382d125ca53c22c1c38d16810aae2a482ab0346163445094d52aa62b042c18ff1870e2e1a2c1c389115e160c5ed4b65870e2a8a560cac115eb2d9459e4ac1aade2bd45648acb15822b4a57ad56f15760e345a78b9915831c648aa86732b212aee1c68b3294930e24b0b8ab28ec7585c5a045838b062bd4339876311de21fc827855315c91d8ea6e87632bf22aea2c1c71922aa221447a94dd228a1d741c986730b062b024cfc7190ce6217698085b485570aac9a7436f870e2e5a155c99f29aa1634450870705561154a6a899f2aa60dbc2c688a110ba0e4c1bf8315070e55bc1c68ab515922b545658ad30e36292242ec45529aa267caa9836f0b1a22841c3885c915f164c8eb485d96ca4e54ab785c70ce61d8c47788f1116653c415b8383062a0e3455a8ac915961c6c27888b686df1c1c1b783210e52155c457436f929e1634450885d07260dfc1c08315064e0b0c17782fb219655e41b783971fe1432e8628b3316762c5c59e8b311493171c52484f126ed21764a7858d11422e6442e838906dd431638c871b16390dbe2e38aa515362abc551871b06de537242ec5c716662c5c59e8b310e36432c1b7c67309e223bc45988cf10ba53c2155c3210e520dbc2c1838320f622bc1d190a502624314189836503b60614155499fa9aa267c1949546941f164c2cb8a0eaadf164cb094ff1964e19cc1838ff0aaa71154b0c55478b1a154caa38961017207f4858499f8b1a154c4cf54f18b8e191aa72d5530ce22e7aa6ad2b90e0613dc2ae94d4832316040d981910ae953562c081b3133d31c655992f515452dfe1c38c2496f70e1c5b2c38d15a911562ae845516fe15242a98c712bee0e1c5bd838d1592270cab08ab488ab15745b2877726e211541bb94f0a6e31ddcacb445596ca06cc3bb870716fe1524a7283ef08aa41dc2a981af0356068c334919926e2426c2a48553151e0594a6a961b09d655bc5a7858f22aa220443c8389153642a44e0556f962e2ce45988b37167a272c318858f02923c4aa72ce7b128a163c4a154d58d56107caae86290bb2176c150909107ee10e29b8c1b326e206bc3bb870720ee19a4ab794e507d20fdc28394d4a9cb06ac2c6919929ca02fa5b2c55d16c9565e1d494f0aadf1acc51d5529889a15d25b2c4550b1a154c4cf83292a522d94aa3c58d12c2589c11b911f02760744058801f07ee119424555298b1a267ca8ac7032571267e4cf8c02a9e70074013813aa6e31c8c3839370a9cb023c2455371a6e228ea57ccc0907122be2579c38915e54dc625993d108c946662639198a37f01a48df486d90da4d4a9a7c3ef258b4b1497fc3872c1d4b16a728b36a53b4e545cc49a193422dea5edc38715492deeb108b3293ef4e5459d49498366590a451c43d07ba520caa3886f034622c44a4838288ab157445184550aa631c4afb8b56914711545bf854907de142463888a320de2dea451c8a313430e1cb0d48a3934230245ed8acb04c6228a4d0c509165a2cdc58b8b3116660f742e384e90e4206cc2c0938f13420c54601445596fe0fbc22a85530ac227dc83788b493ef15848378b2e8ad757d459744558ac2152428484550ad641bc5cc456ba53a10f42b589f707ba583a4fbd48310d22d3c43e90568ad714242b0906e88ab11545dd89f717fe558459d44558a12158422a906f162d115694e84eb0a12158439187070ad610f40d18455115e0f742e38315271e41bc3908b4ea53b43a4284856120de2cb222ac45513e6047c59b50e9870e2dc257ecac5071a2cb2448c58f0b6915ae21e92c50ad6551c440889107ba21e457e905193e6271e1c489c695fb13ac57e90510b6a0e242c78af2915f300c1c18027115d42e637182a508710f3e1e78424915f00ac28393708ad721f4457856a91470f749a788a310e21434274957ea0cf0f7456f505184362bf65fd90b9176d268600e80272add25860ed81dd10b7012c09d45418e3a13a49c743ef87de06cc4d0896107de216c2c087090eee1d5c2c081b3299615d2239d0670e7d0fbe2a083ef2b6a1ddc23949d78e264a7226dc3d921d10fbe1f78aa707de2e644b0854115fa0fbcb0d8b7f16e2414449285492a2a157455181ab13ae12e426d50518cce10f41c4893b20a253cc25c81ab09b52bf61f78961154e2e64b0d8b8716e210f425e90510712152457e8aa2a0a3152457e8b3097ab041c0b24b4ba82216ca5a3c72b0edd17f607382370176139220cc4ff08320f5a2a0c54107de2e622a0c54107de586a23ac89311de11d22a0c54107de2a9a2a0c3ef0a820fd45a5866b08e617dc5a38bd5129e39ea2a0c54107de57422a0c3ef0a822a3c2fe87012a5117f62c992ff0bfa0f64477962d20a258c4a7b8b86ab2b13fc382558589561182ac1c6732695) (q (ReplayFast.packedGroup 6 0x504a10482783660dfa326c58d104d150e21085d90c5513d62cf8566887f1c640a494dd01f3451c2954087810e4e5407c408781f2021c52c864d11d60e1c2c9952d0ac210fc2a1838d158e13ac2c885670e6a0dac9da90dd051e2b4221fc3870b261c3c8eb838d125a270c56a914f158e1cfc385858b09ea236446b88e111b622cc83188972582231c2d9843b087a2b4425c843f158923ae1c38593071a2b24278856720c11936326853f01f2021c52c88eb0b8e0e343f192e72c3123ae07c808714b2171c1c687e32c7258623f1c7e309e20af41c38ab48fc70e1c564479f8ce64662341c4eb0acf236446b887f20c64f6c2b344bf856e22cca7840f981f22e6221fc7310cd255dca4c848881f303e429f808714b219343878593087e0e24550844107260dfc0d1907488831c3c475443f8b2654b43878b2f127224f459e9625114610fc596858d063e224c47785b30b6a43643ae81e901a61a0c8c8431f965e13ac4358ad30a1903e60438a590882099419885c70ac2253cb0c870f169e2bc427881bb229245140d188ef11e2300c4678879047603e4295831f0fc64cc2220c08714b22e8425f8abd08820e24598879f228a2bc61c9837f0346275a55ec58b15462a6c2c784f120be275c46b88e1034621d444b90a90b6a430c4e04441ab8654bc3858ba107122cc42c784f1297a10f45b88441167a18dc39d88d70aaa21d485489ca897f021c2b08a59037608ac3268a8f129e5894451952d16e22e1c2c68669097e0c7654e831d072e2a6a25fc43b17420e2459884bf0f3e068c964476395ce2af457882ab89d20af2043c08726a22682043c0870556588c52c81b306fe0e4c1c6870f070e54745644087810e1934a60876316020e9c62696388ec70e34155d29b055512069cc88d685574be4b0d8759036616041bf839305562a8c55092fb2b6231c2155c1b306fe0e4c2c08389169e1d8c597408785564c54155932b0eb2021cb1142aba5364cac3ac961b010f0aac0d9858125720dfc1c190f90dea07f42ba819103ba021c24091dea6574be43269315a982588a97cc64d25375304b0d50678436052476150658e660a3c2ec841b0c552db65638ab920ca5372569c3d9104d2ab620f862a904f19a45b647c787621e3e18082fd0c51193611596188c271cd498a43ef8cd2124a115c22b07de19341f7822b0712184a3c5c3871641184e1c68b36845708ac55342cba2a21302115c22b26a206ec5c58a590596184c396878b070e1cb45698acb0b2250eca9d89c3056e453c833871111b22b443a088270c6e2b523c5caa5155a13ac3c58a9b2a760adc83388d9276a1d045558637104e2aba3c5c5c70e2a417c46c88cf062a0df415b90668c270e4c1d3831d070e16465698acb156a171c27582bc863b2a94556892712462a7454d84eb0b8e1c5482f88d911c2238c43588cf112e20dca41850f06360c741ee83db07be1e2c3c788630f8e049410d83bb0b6a16dc2ca859101aa130c182912c85972964115861307120b2a8ccc63711890b2e1c6872d16760b2ca9d82b720ce23649da8741167218dc4138b3c85972cec3968b170e2a0b2c5c386978ef21dc2165c6370e764ddc46c82cb20cd184e1c4838d171608ac9a88a59074e2b5c27583a907560aac1f78613170e466459d95df165a1a5c21088a30e02572a8cccb3b0b1a19a48cc8adf07b22db28ccc633277258c2309cb170e2a2cec49d8ad709d618dc30988c515be4ddc8cc866f0ce20f6416582d12c62108421c8629053e42947e64ad787122aea52cc2ab14b22b5c5584a5985560e2452c510790721eb283ad29b26a52b0613185c720e9231656088c5113a22cc9c282cb29e143a61c4856aa0e741cc3a05067916653c45d5c66f0ee9227e16d936889b7035436082e121e111063bc9308857b1c54b15422b84562a9a12fd44520bd08ae1158387171608ac12f82652bde2e8415e8389154a2a6c551905f297a163c97c88d911c210f4087887f112e43a48aa85b50b1a55b215ec387173206ccab38ba10b8e0e2454d8aa320be13a446c88d7102e21ac18a850d057a0f745b8425f84560aac56b961c845708ac5c58bab04be535422093950b8e0e345648ab50e2613a418b88cf0997236457f444192762cec5d08b31166652f421d843d165a163433484bf0346110225fc58f113e136c43644418ef24c2437b91d70cd216341c1837f18060eac00e959926561a7426586da84bf097c132c3a70e5e58e41b5921a84bf097c1c68ac915a62b54389863725f20cb49bb425f953a24e459d8b3d17422cc4599863709d2163ca5e93770e7610fc22082cb04ca097c16888d911be235c43f88b30f3221d42b394f10d9614ac33a84bf220d08ae0d9956717162eac15583ef20ce534caa3838d15922b4c55a8ac50e2613a42e3822aaa8f4ee4aef54d98622138436f50678366559c833838d15922b4c55a8ad50e2613a42e383170c6e511a833c1b32ace2cec59e8ba11662171c31b84e90e76419c46c8b71119e0c5415e4bab85562eaaa6ac7792b9d534e3bc93090dee0af2a5fc387151d0af60d985812a52475c83d838306fe300c85283ab003a0964acc82bca6ef1cec839d07327094c263349076a60321d446b52f98e7e236443592fd0a1e13acabf46ef8e420c5c37752e58f7a20f42d3521b8642534ca5f51498e32) (ReplayFast.packedGroup 6 0x4b062fb950927354aee073913ea5371f74998524f842a16d28b2d1650db548fe19283230e664ffc2e79065273657c455d5225817202ec35a521b82ba0d928efc36305320da28ebc15306c94756187869b0dbd466637d86fd0219100e33384031845452618786950dbd451e047848e82ab58d4016812b035e14040aa50e981ae025a1f8c5d307e217da86ec0c326f943661af82970bf2435638086f906c5430e0ce952aa15b1f743d150a98c3e1c12853c7330c552c16b1a858b20ba2c140165075815e54c2641c1e103ba03f499b4a1b80a604ea225c44b1436320a839c1fd03b140de01681af2c7d13fe27f83d682ab0554086497f864225fa7f6c7352b291646a508590906720cc1dd4de986a21c126e2cde91bc6507c6e24ee78d1e196a75fc6670bf136ee55e86de8c972aec6dd41b18362192a6ddc4fd276531ee17782f50cb531b60ff816298d701542fb4c59807a489262ac1ff0206058260ec3c700592fde077814c97df128481b43d387a611725d9c36506c2080c0b1431d8e061c0418e4ba182be0d925b6c3010d712d462938dba86cf0d9c1af4a6d8b021e7c2b9845f0362424226cc4d914da316259dc1ad0ae52cce37e93ff2c692c1609681af021a076c0c4964296031ccc55d870495fb0bc43134af789ee1e7a578c36515d7041c3824ae78e6a553255dc3231575120e027848295bf0d143824ac18a7614d43824abd815e02c435c48af957a22bc5534abd960a2c042c78af695770c940164ab38d721b7a552cee70a4e3fb2239c70f08e5287e38794809437165c6364a19a03e1d6c7fc4a0f8e6a1404192870493ef161c967497f8e6a4372499ca0f1436167c5084931943e24a62c78a18924f057c969477f8b0e1dfa491c0ff02021c12475c11f21a9231605880bb046d228e114959a8fc71d3c0ed479f8b0215c23b1c88325c6160422e464b8a0a15ca322cb330b3e2cc22c8c71118f5160e307881689c7140c22f44d787120e3459e44c988f61d5a25fc6330c6e2e6a1efc2d311950f6e05780ad07610c7e1438364863b0f5cb1a42d78b8e1912148c71911d503ce07982658a9a021a12fc59f167506d65a8873a832313ac2748c6a81e74a745c585c701e60c8437b8315063a021c0c88781261254540da83870b8e06d45b883dd07122a9454d84eb0e2a4e3a0dac1b5071a16420dacb33162e2cb42758715272106465c580f306420c5418e8191036a0e1c2e38389154a2a6c275871504bd06d6a8a80f283232e2c0798321062a0c74a8a84bf157613ac1c685c7167a2c5c31b8715288d03ce94e81b501e60c745c5819104ca0b5c5ed88a305220e1c54f4291810e06445ed858709ae5864387873f0cd2236443594830522307216bc38904cb03cc0da831d171606440438265153a2b64565870f229e156c4e14265863a03cc0da8b8b03222aec4518afd010e161cb0c870f0e7e0e3418f88d883232af40c8424185e60ec20dac0f3063a099494e83df0c9a06d404385c70482132427588a307120f6c15e87e312520b5a1edc0870f020f6a264c5c7010e0e24552893305ae1d8a120c3df036a090425fc591153909061ef864d036a090445180870f020e341edcb7112fe0f6a120cb3317660904560426595d606d4079831d0c9a021c2e390e915ce24c455082d704c90f7e04395c90e5e0e9c927921b031e2bc21edd3090de2138a16bc72d09c5090631993b9181503ce57a8bf701e60c7412082d707120e1c31b8b6d1565090625f856b09d627dc31b8241153a2b64387914b26ee0cb49a442418f3e160a079caf517ee0c7426494bf05ae021c1c383890b8e18dc4918927154a13ac56f83df07b6151455187130e764ddc46c886b119e143c12080f31741099632582bd04ca2ae2264c31d17ee2fbc4fb8637010e132454e85910a8a0992264c0870ef623141c6866f276e13225f7c637165e2fbc563826320e52fde18e81b3036a0dfc1c98bf715eb3fc457a4c0d870e2ea25fbcc0d17ee0b5a606c9f717ef18dca929618897f304c6068c0f0ce618dc834914b0726236425f837c97431e1491f4b9989d613a45fb4b6d8ce654941d9934a967713c48534ad79622098c5d34191836606441c1431d863a2e8a569c71901f21d7255ec669010e1e042c395ec951f21444304a59856e53c2226c0870366300c8568023017e1134a66464d875606ac1bf44e38ef6161c271876c8c9713ac75f44c99676132459c44d989d613c462a44c98c6219c4462431d8ab2021a115c4d9099202fa0dac0870ef6161c0d9837f180606d4a6695ed0752008ca6590ad2a5202fa043d34f154e021c9ca8b99010f192c29f80872a2a2964190822b063a1934b1196330b260e1c2c88b6c8c9b0e3418ec22b010e545452c832103761934559831d1541193604395150456296418a8ad70b8e586438785932a5a0e2459e8b2f09d658949c7843d07b219345b8464b951e021c1908a5920ea192c55e8ba10b8e0c5456b8b4f09e24aea55ecabd1549192e3258a8fa0ea29642e380870642588c1c687e28c9708ac83a8a590b8e021c19083150376253c54796192a5a2e1c18e8ad70c962dc42c68ba115ae13ac569938ea0eb54540434c71812e07722ecc5d9292d313633483f323a92bc68eb837d06fe42940d593c28bb7176ca734087810e2a9a475c87520c613c42cf852b0ec2))))) (q (q (q (ReplayFast.packedGroup 6 0x5d448f8207282920ae05980ab277e08dca0a462f9cf624742a989470b1e243405980ab00d2019411b8907282a24049e082151d0e149c737462da81e157c24081150eb205241988947016602ac033806500c608dc1b9941d20ce3b0c6e88ed50a3a0c5c10d820b04323bac4ba80370f3a0ba41cf91031055120608a8481280a2562240c115070e501449b41158b06251c033806511f6515c83088d720c604544aa914507261204a018936890304544a388fb28ae2554240906111ae418c4cc862e8903418446b9063228a165c50f82ed11ee238444b887511b221ac389806700c601640b58555128213a497e90992a2e16cc295852909e6079c0698499225a44543d2848127210456a2b88fb0b06251c4b4811512da25ac0b58197033a0dac3168e1112cd25ae47d94570b0625a44b689470e7225ac6e5837292db251c4b58597143e19bc4b6838712e1372e83088d720c61c4c034806700ca165c8a28a1f072619bc1b4831520a6372a708d3db00ce01940318597143e384476d8f4f1be6376474b4e1180d201943088e111ede3c147568dd98196230c01991ec822b160c47d945712d2251c83088d720c625ac2cb91450ad2287c33781151331372e034806700ca3eec76d860b0a4a205a08ac713022a25b4a0d499991f60cc44bcc73906e525b603480670c5125a64b4896d070e25624b6c94720c2235c831862f12d70e1c4bc462f80ce165c317914492d3019c0329416923b008400c85530aba04ea47dd457128e23ec4a989550b2e39ea47dc91d11f6160c4a3806900ce01944b48721062e05244b58e7b0b2e154c4c284e9023e4fdc73b8e7110d2205c2e1860f0c5626924b5c8fb123a25ac4a34969923a23ec4a3896912d726640b58947016602ac032823712ea372c10d8e8b02de3b224b4c9471cf618b41b69436923b23ec0b589470042006409d891d0aa6266248ece7b12251e5e38c8797228923ee47d855d1227254c1c3897491f7251c48a938f1cf518be9d98fac8b0718bc47d85831cf6243e1c389528e4f1bec95c45838c5e243c2c187270e46251c05980ab004200642a987450aba04ec11b941d271d160e386898f0e6a1cc439689a30a7e160a487c90f0c5e254c1c388fa921f18bc47d855d0e52251c2cb872312ce148405980ab00ca08dc9c7821b02921d1476148fb928e25d473d87230e4e25e42cb896a8c5f008400c873911f6243c483862f12d61cd429f8373027650da317c8fb0c5e251c37d858f122625b2487c8fb0c5e1bec489894712da163c2a5896a91f70e1c47d490592ba152c48248fb8c5e251c39c86fb11f6243c4aa872d1286163c4a28913a5722462487c937128e02d405980ab0eb2165c1cb83b11286152c11b890306e6086c7ab48fb8e6a1cbc9cc894289e703bc279852a8c5f251c386873f11c2225c48788d910d618bc48988fb0aaa2502489c387121e1c344a3862f122615544b449138e7e238444b88d910d623ee034806321324cac2d9411591f6235c43a88d910d605ac033806300b215544b492fd09d2426408a852b0a520efc19b94211be5243e317890b8a96515a317c90f0c5e1cd4a2b462f921e18bc4858441015602cc11b8739004200641b9941d027614fc488c96b072e2572487c90b015602cc11b873900ca018c48783731de237646ff490f8a4218bc3ac80b3240a0cc448580ab046e251c38680690e7e238444b890f1276507c10d93df1edd243e4a3873f11c2225c86f8441143e0bb41c3891d122653044b6490b8c5e251c38686fb120e1cfc22088e1072e225c482924f0e661cd4480890f1216244495c890c8c5f457c317872d28ad18be386862f128d25262c08948a0cf019449d9067126d457e05580b3046e251c39c870d00ca18bc395872f06e6457c49b8ef10292240a8afc06900ce01940318ef1201e3eb46ff8f610a4a05c4487943b120918be4bc862f122d244e83088e1112e437c46b887509e2275c295814322bd244638686f90e7e287c46c866f0cee19fc43f89131222415c330944788761962a22c65508bd481639c855e9c2301a40318e070c22384200bd205002d50ee30782bca84b13a4294542191b2235c470886b112e42642da8037019601bc3d08785063617362e68816a83f251c4a189550b2e019c0328edb00c637cc48181710b694f7e03480672786252c31493db8cde287a9e1c6112a0912062208337090241829d9c065066e3bc29ccc59712a94e468b68df2a71f245c2cb890a933326a42cb898e8c5b25742cb89668b07254c4b28317128e26a44c1806900ce008400c854b122a04ec2c1899926a218b22c1c11f0b26549c2758e971d5a160c43446838b261a0a9c2c25d29bd14f6396806900ca13f429e537d82de05b46f553778e021be41b25223806a4d94911496f819e034c0bc494792de0e1c4a35321a64201c29b4c06900c6149c0b88dc6a6a71de49ef534fa5b223629a4c06900ce019439990a70e020da2995c3d9097210e244dc7171135463624c918ca61f0b8498752e782da4b9a773c6611dcd31362c48c4ca62b031ca2f528b818a4a2a0d8c581036105f607d817ca613030ca3852f980be509288ac05d22294a0e0f49282891b032ca25448b891a1d5424551118c2244449f552e783ce2fda93dc171231a424c45f8013000649ea967c9f7010d4b263bd857b0b81) (ReplayFast.packedGroup 6 0x3882a29c08128a559be30884a7225644ec208966d802a4faab35c0d52cd30baca2f56679c4a4c2e23b930aaccb0cc41d856638d7e181cb2e9661810201fcb2fce1d06f23852b2ec2dd00be43dc3df823b048622b470e868906f219041ba8c02ac67181c92e9632acb70a9c7105651acb65944711565b83ee38b2b28ce2b0d7e0b74b288607014a38b41bc8e1d222620044338831098a166c345525d8002003492e54978106125c3db546da92e43fc944530f9c5e213e427930f109e0b8436080d528d9213e30282e10d82035424c880f10162054895884f10ce105434584c50b2e38b2b2bce1f05c20354a2f8e1b2cae596614c8e20acaf387c17086c101aa386401a80710f52204c185838906195956b268e1722b6594e08196519c2a593e0f88e2cac9b07ac716564b8d7a1afc7158e1f05e62302110c3b703d208829d4c66927513a0618886e301c60ad271fce3f1d0144de29b85330e0926c64e5838f136128f635882b49473032c89b4a0d94ea28324e2c9c52c9628f408f8a38ac97045c08c8aa0938b27144d5812113812cee2c08b3aa9e31de4a7856498b1a1222b23c2df22fd4f9e06793e721e559160b8814eac830efc988563d9b6a36943088d60ac7714e40b78d0cac73015420355b1809e1c2438595b0ac6f014c09e55b1878e56c2879c46921e558ce17587b6a4af07b484987e10fd6053492b81a6ac5f58bc30386091b4d58be6b186051ab158b60cb8cc2a2a34544261562b8e4a3b263478ec8ac4b004c2075555870608041be4a79937629e408f8a5294eb555453a8a5aac471c043298382a19b13ac8668564ac431984971413182624bbab0fc28f0565587625e85b6a3cf161c8f34b0f88422c3ab0ac77909a619a436d5613806246d4914560f8dfa1c043125609806218fc914888f0f551976919865ca87f50fc72e5601854218aaa59c6fd296557f670c85e71c4957e62bd8576aa5323348d9d1b327b1278639585d72a51272601681b72c7d26be4e489e1024226baafac1191499577637986f108425772af8c74b0ea21b8aaf7c4bf171e18d45c955ed81de07d40a655df819e03346bc55d1a33e189aae5c23d04fd572603991b5121927ee1c389faab87035418455bb870e27b28afc32d22bd43f687e85e8ab6b08f416e827cab6746d403954d1a9a22e0aad8c47f080d5676064890d08d64a52acdcb67070e2fe2accc0cf22d9565e1258e7aab2b11ac9f44c658e121c1c3858c5e945718d45154c5f98be319c3188c64ab2305840138294aaff17ac5c74bbf870e2efaab6c7090e1655b4abcc6350c6e316aab6c7090e16318e62e863318c52d7e3a5875109c22d7aaa9c30f05160acaaa6c4e10dc524ce06d81e0926324cc4988a268153035405455478e660da2a97c691147554b6350865aa4d71c2c9355503a5b6540aa95c5d708421a84ae555298d421892a8ec0df046154563508a3aaa0b114ca6654f18e5a1dc2a74c6670db5539e15682af00f60dcaa6ec72b0d42189a27ec4fd07a5534e3848969090f121c54b4ad995b22b44a868ad4a2f745ec8b84a8d8c6e2a32850c59326c51d86389858f214103e638c80f90ec152662748719228a165c07c545787120222429c3c1088a214c1f150e9808643a2773c5d71dcd38fea4c94571c7d533e33585fea99711f402592dea97f03f40808572a97b162c28f54af8d1e4a12a50c2fb2575526e3a981daa933071471f549785d20a02a40c6092765445e30482e9222d150e39885db0a8600b2a38c6550585517e25394cea85b00dc1e0846d285a48a60618070a1971dc4357487d8b26418c43e90cb0eb91ad635a92290d6d4446253823d077e444271fce43037a38faa2bc1c31e29204618086b4844308843f58810a89703d40a6543b81ea069aa10c1e702e201b28bdd17b0611507e3048786a83b0f0c24f8410a61712ac98540a985c202a2402c23f058a2012a0dc16d1c41210642087b4950f2a1c4dd821b14d5505e06f9270a81f589ca01c1fb03b531b60818c6ca7bf011409d53db81be08da9e0c4b1079a10929dfc60727da20044478638a7673cb42089399801e4e4600a90f6a71f4e3c10d821513694e3e4f7821114c92a2e5458c1f13fa08445394a8ba71e2a2c1078a26a71f086c10a89bea69f12a424e85b29057198c415468d89521a32974c05d00be0cfa33dc57b0ae5166633d85990eb906060c0921f81f60592902c20302cd47f643593f6a2bf1c448fe5103819a508c038479b8f364262879c497098542b602a8270a0cf248c09d4a9fac6e2a7a829c39708e5413637f85729edf582428a4f578e663b262eb862691e7229c4794ead88b615c2745c0d5093643ca73dc0551839384623e92e89b974d3c869499980ca58fc081802c92fb128424d84a9209925d62b18f1892e3184430390108bdf0b74a574513913a21ac2f7832d0a2525b615f808692d707e4073911a92d307543ab4959839e06e248fc03301e206f4065891d834e42b4037490d893e0f0c207490783f6061c118490183ea487a47dc65529d120ae2e8865a904b1a4436e462f8d22196a316c57d29350cf619e945689030cb4a6f433d890204544a3862d1cf6163c19e8945123a02cc0558237282a246219ec62f02921ddc2c18e7b0ee20e4c4a3858f0e420c5c19e8821104a21ac3eb93f7123a154c4be882b071e)) (q (ReplayFast.packedGroup 6 0x38b43d2805b2cea0a6470c96c90fb61f24b58911d1c62385c0fc839526460c24a3b82c51c4e41b470e459dad921f24b3a81e304060804a3a8e132646389cb58814d1c625aac99a439583c607ec0fc81fd221a384c70a93231c460e540a6807f03521674896547583c6080c1008e13264651d471656c98f425b1cb5f430d85c20c32b63c0752d7959d6b2c8e192cea5af2886c1fb03f2384c8868e14aceb4efc6db80350662033403787a10f925ae4710834d1c5e384c8ce911d2cea3852b5cc1fd0406080470b96b91c255b16b388e22ad87033cb59c49b22fd57f6b608e2f03c657f470d82eb0c0e5acc70981711c2e07e40fe8e15264638b4711807f066e0a0447687fd019e424c71589012d6b10b471356b385d6078c0fd8e17019658caafec05b00d6078cb5895fd2d66384c71181ff03f6385470b807f01962264710880b2d695b06253849d2d36389ab5dc52708295ac6b5d81fd1c2e5ac40b896bfa77e36dab5dd3bf1b6e5afc03f8e1503f2385c0b896baad7f36dc71182ed03c6388414e82991c3e386471680cd006a12a48bf56bdad6e387ab5dd11d1c5d5ac69df8e2d0952080470a807f03c636dc06596b12bfa38ba88ed6b722395ae68c08e14a23b5ae47188db70196388c0f180b91c3e45ec198911d073b20bc1ce517b9b6e388c1db82df0196596470c803522f60b1470e825120da41641618e270c0219549498e28ad7336dc0658e232d6e387c35f88d3101e59643d291711c315ade14e8e20ad6b0a7470f83b7061b1afc18656b383c607f410182011c2e384c70a8e2d019605c403f96b196a25ac471355fd817602b405c80b31b6e027c17382ed05c238747118e1f04a24eb410182011c2e384c70a93231c5a05c414b8e19006a01bc8ce87a10f520cc43e4888b052a51dc3008e27085257f431c842d0d7a38aab58c07f22de5abe01b84291c49166e1758495095a12c43458e2d1c5638a406794970b361312b56c0cf22fd5aaeb5686212d555ab6290802b04aa5aae52a8e26ad53188412ac4b50849053e1738e3105b6387c12a814ead43029c04f82d907865aa430082950d62009c70c803500e21e84421840f0a425a841018168ad53027c94980352d3152d630494b4a8fb12f4a3e56a790ce1f4ab52c0e50db15a8e03383570e0a0f2c083905d0a0d59de24b83c10889595e17f84b50d65593671283bf2ced54e614f930f1c3d4fce00893bf85423882008c0111baf10bc71340119c5a10d471293bf1c3638bc06f80630c120efc2528411109644ac87d88632226387417d80111c2607ec36c92bb096638ac714967d1c3e09fe06a86c321e5004670d8e2f0c1210d471283bf1c5a1294208884b21f6444c70e884921264efc00883371c42388c15382a903fa38646eb8e1e802309fc0088900a77f10d47178e1b1c624fccb2d93bea7e738bc35f967ea77f3864afe93bea7474e8c31e4dd785f6037c03194a11c56595c05f428383e6017419b8dd7225a44d489d80110505375e005800d1bad2bae040824327e51f3e14187cf27ad0d4e360953884475a7c111430b9c260d6471142558102188471380611c5e030405880ad015e09546db80e301be46e47158e171c3e126436182db058a59348784255847e09743108e271c5e180406080b1006a01c494987a10f461ea4714880304aa1fc44098e1f05b60b14989826906161904afe86c3078e38ac23b845e84ab03a471582550932127471386211c6109560728e1701d238ac06080ad006a18040408cd304aa389c1a0852106a60b941738e231c62186430f8aeb2d4329547094aeb86b205a4472c10515d50d4e02d88e51132384c0f281e91c2a388c1ac930c84ab03a471580352d06180412e87a10f52442c44582551c3618847188e2f0d7a18e421495fc84ab08fc171827c829f03a4715968f018203846db80e91c56039470b96a11c3605c40f38035010202c40578cd32d46389c12a8295066201bc47287a105ca1f24711814f06a60d6c29083cead47039470b80e11b6e03a471580c114aa49ea12ac0e11b6e03a471580e51c2e5a8470d825304aa00ac0588cd3226e1092b50c08105c65a3c472569f82d605c4ac8c1611c254d0e16d9342a4eb07d40f881eb1c26385470b92752b2236dab4ec8432ce241b482c8e270c0210528c3c49b230d5a6e2168e2aad33388414c8e18ad2f596c70c56959092212c84990fb029a004413e51b980c646e2b49c1e905be2262b48c08105ca44b20c3c1871c415a3e24d8e2cad1b063c710568ba1fe0a028d3c2dd05c6387c8d38e1ca6370f2c98d566b9c420d347095657847a0b7424c80d5096638b471480832cae385c0f5964727e5595e041849900c2595c425912b21f644b413d81f503e20cc470992751c29595e1e184112c8f1824717559180c2387c06a803500e21e84421910b2b22386c16e823d2cd609ec7188331096638b47149361121a07d40f885211c264c3470a55919c3e035401a80710f42210c24a968b0c02595c71884b31c5a38a4041890d0a42149c70981892b2231b41ac8e151c4607bcb23568ba24a38a4259930f1c615a2606f86e91b6e5a1e01a9682ad0b12947165683819e01c2b40c2df1c4559fe70f967d85523882877c0d521dd59ee162830aacf30d3471056778c0a57f498893a30c7159d60fc8e16ace7055c1b15671868e) (q (ReplayFast.packedGroup 6 0x12c471386112cda1254208564f8206385403f82e3092a111c70d805f0f7a1f8407691ecac6703b425991ecaa73119422f857f0ae54e46010801101820e5405f84af1c5548e69c88416a407040c1c991b3820a0dfa223d679088d194e01a917e8c4736dc3c6861b8c0a38ba223c107020a009c6698295088e389c30cc61b0c461c12223ccd3020e041401382950c3238c430081031c2a0b8c22391b32c9e194a8d9c4a701da0e5471584ab1c5238b41e191b30821194e6698619277e36dc71884a70c0201fc3c6444799a6041c0828027052a18647188021002202fc2238db72a72038c71544478042004405f80c119a6041c0828027052a186471884a70c02040c70a807f05c6593c3c642e3804e334c16c82e3240638c491c8295088e384c08281070c31111e16c80210022111c9018e31004e0b8c91c82950d4602fc30086531c4e029c07696332cea01e46db967d029205c420a8e211c2e213414c87ab2d123862b3ed4771c5959d64808e2cac670b6401382e324720a5430086531c4e029c3e995fd909a4f9eb5d8e2ca66b38ac37480e31c2e36dc0b89174a4730b8cb5b8e1f05be5b12329c44705c6334c3298e2915ce480c7184ae78052009c99a86210ca20c945735203a4060b8a329c2e324725b14192844705c600a466982ed05ca38c470e86210ca62b9e5738254a647008407191c0a47310ec22382e305b200a400d8021004e00446698295266a175c94286231c624b2c3328e2f05da0b847118e1f2c6a592c4608297053e1c147158e191b6e417401a93e7080e3892223c2e3088e38c4901c2e12d7947b671691a7a7b238a284ad09502a1111e17182d901da009c22384b50966389c7168e29234e0a5419891ed1c26149c4809095a12a24328f6c02705c60b648d3829502060d649f851a7888e12d471384b31c520f0c71682e3014e03b4014801b0042334c3008411108a1f74b1a93d90c32042c70a50a986221aca223c2d90042004405f82e30052006c0138cd32c6a111c30c82950d661ae418883a72d02387a30cc6192151111e01482e305b203b401381070a0a042c70984651c2a38a422386010c42389ca948e2c888f0a54ab386b885c70b640138e1b05c638741618e2d1c360b8c70e82eb1c621954714864105d2388c1bc8e150042463c71580a701da158c9ec87e510aa112422383c3269a468e2148e26a31f0bac7188011095e469a280c76d0df2196209fc01119a6523c1a4913d1c2a059c07681050a02148429c853b1c4e1c1409f8e292366243209fd13d005200441a48167291e463c70f813f1c620bac14e8e1a827f12cc328813ea31f0b8416d8e31292638728c3c1f72caa0d24711483183d6461a2cdc60705d609f440088671062166a3e7c2eb0a4e18443e75123893a129c71588c11c4d445e0f9805d072a1e84005889905d20b7cb5e8e1aa1e300d46f4c2971c31375e19281071bd1234617a91b886130bd489f42838312447a0e0ce1d01020b148784011a22e38acb4780111b6e0a0c6eb40118022385c88b8e2b072a0c2470d81c100fe00040058e1503fe08047098e2302e247b489141c18022385c88b8e2b072a23441848e1b03c61edc71682e91c46080c100918f1c26385499191750f4e070492b4011a22e38ac1ca88d10612386c0f1801103f207f46db8e152346388a1cac0cf01a60e52468c2831c4e23448c1c42f1b6d234646883091c360ba413c8e23231e48e4b5c48d18c020a0c71383091c36078c05d80b9085238bc7129189006e38c48bf8081010601fc70e8e291c2a4f04a548655040253c435c42838612386c1418e130406388c17491171c5607ec70b80d311a236dc24c87870c2238c488b8e2b0506384c0fd8e1701a612640ff8e1500fe078c1848e1b00be080c71182e91132217c71685b111a236dc2608467230e1aec3de883d017602e430086b70eb216a42b085631c5245fc9f080371c49234688b8e2b09320a0c70981ff1c2a01fc0f183091c36017c0fd8e1701a6080c71182e9225a44ac468428394aa0a0a468c4351c5e480c7124283a22e38ac4688e1701a612641848e1b00be078c1418e230402385403f963323060c2470d82dd1c3e445c71588d11c2e1264069927b2bf958ce18496471c350a0e88b8e2b11a2385c24c80d30612386c17496470505234688b8e2b09320c2470d801103f207f46db8e151c5a388c067852711a157f6b3e8db6a22f445c21b8db6a8eb0cdca4e5117a22e38baa38c7a700e5445e1848e1b223a51c40658e1703f6384c71681fd1c465ad419b86090a4e445c00a9128a8e344741848e1b03c610b4713860927660ba4711918f28ea48e68809174a31f07f41018e1702e2384a8c4c2eb2c65447671684a52d69443691c84648613078c1848e1727e607e40fe8db71c2a38b4711807f1c420a7414c8e1f1c32033416f80352d664432184c3092d7d4436715842d1c4e12948bf4309861205c47098e21069a0a6470c803503fe385403f829d1c3e080c71182df1c5a57f471880cb03c646244068e1d20b241b4300918f1c4d0c26b5e83090b3b034406683959c2e4fcc6db4309ad92078c05c8e2105420a646db8e2f1c32016cb6387a91c5a204c2ce8e2305be4d8471483091c2607ec70b83b7101a0c3470e8e3104a251c2184ce210542167471182df1b6e5b1c3d488131c5e) (ReplayFast.packedGroup 6 0x1a2c7188e210542188a345c07f0426384c0f682e300ba054418687bd2126053471380ed004e0bfc14a83312ce90c360a696851c4d05460d18213029a05443c68e2b03460c3417e868b0426384c0a68e2701da008400884af257602fc70b933501c61e846db87c902e259f23c6c1a3061a0bf434586010426384c0f6807f029a389c02e82e3093257f43e0468b829a084c9c881508d13053471382131c2601fc0f680ed05c6295489a430d8346053471382131c260084008815105fe4e441868495093202fc71586e9266a03a40718e170f42387c6db87c9230205c4198917a861b084c0a681a302a20bfc9c886010426384c0f6807f029a389c1718e2105421e346db4151a332583c31286ff021905361098e1300ba0b8c6698151029a180489187b71c3618847188e2f15d6385403f81ed24061efc40988ad0d12388cb5b8e1f0d7e0c341cb868a8d13084c709805d2246334c0a687b71c362bac70a81ed05c601fc90187bf115a1ee43ee8e2f0c4238c430080ed0052006c01080112c9658d430c85050d12190462391eca40705343db8e1b051a008400880c1072a02fc2568e2a95d7042408586188f6f2bac6db814d0c0205441098e13066e1edc711809d03da051470a83791c3a482488947b78426384c0a883371c460b8c0a6860122462bac6db90bb00221edc70f88c11c560e54a2992031c391ede5758db72246053430082e30b3a49743db520386f2385403f87b6a1770bcc17c8e1f1c3a1674a294aeb82a2084c7099203230600440a691230426384c9f98e1703ce2bac9918e2b072a18046698e2105520a9c70f8e191c5e3774b31807f1c62385430e861721752bae30082f3051a0be470f8e1b1c3a167457552039c460cdc8c1d3bf1c35448e21690a9ad1e38aa0a6c14d2d35111e8499470829b38b41ca82131c2607d424d91830052111c21285210426384c17180ed224605348548846a24700a4223842502a2084c70981711c424d1470b511586f238723b5c2e320b23874040917e888f054419882131c26009c05e8495095a12d414a8e2d1c5638c470d81f5072a10bc2238db682a3084c709805d05c6054424a84b1095a12d47168e291c5638c40fa8083072a1f0443384291c4a38bc35e90f282a3054484987a7085e36dc88a8e1b0ed6387c2148ae7a51238923b5c01119a61dac178919f1182448c5738e2aa22b10bc6db815121261e9c3e890fb05c6462488a8e1f01421daa88ac2e3222a01c28c4d287222b001413d41518426384c0a8896383ea38b20a8d1891c46084c70982e301da00a401081510296148421784251b6e18040b88429085a385c7108e251c5638bc9ab8037072a5a3c70f91150d86386c8bf8621068e1b7c4b151898426384c17180ed005207cc9e68521084a18042178db7085210b47128e2b1c5e5a3c01b83950ed6445470f8e1b0d8618848bf86df051e258a88ad25d11d91dae1098e1300ba0b8c0768029222a0bc417982ef1c36388c70e81f301021dac89683952d3544561098e1305c603b40108011017e46e406080e51b6e385c0b881e702964454854d09300024c9a5b6d6b71c352b9e24b8e311c52188457390a88ed71f3489d8151242a4f3a266c33704f5084e10984cd1c620bec18081030ed5133610984cd1c3e040c17982ef0ed704141c244cd8ed6389c2668e1b042602f4014828d0a7210923b5c4cd1c361dac6db805b0206385410982fd1c460bdc70e859d2ca602bc03f82e301da004425387bf2212204c0dd8b6d076e385c9218e2096db16741868e2e8ed7084c2668e1b05fa0bdc70e8e2327e6385c1db859d100a0a6c70c44cd8b3a594c0818e1500fe38b425484cd1b6e4ecc2ce876a95071674308876b9bba5a5a266d653088f46247174213804200442238e1b042602fc06084cd1c622a0c70b80e72d4a387c3b596511c5d1dae0108011042602fc5418e170dd2133471896a51c3e1b0424e80c12406388c2238e1b0206385403f876b2cb92a0e2668e312d822db23b5ca831c4e1dac71486010a724f025b6c1031c2a07942238e1b099a38c45b693b38c0e38ba5b6c4471c36017c0818e1500fe0b8c0108011042602fc06087bf115a1ef43f08a831c4e1dac71484cd1c62480c71180ed005206a42b084650c821a24b258e2e9507133471880210022084c05f80c1088e386c0818e1505c618442538a831c2e07949d94a8381824fcca2f8db68ed7133471884a30042004410980bf0182111c70d81031c2a0b8c076876b1c5913360818107020a334c54184cd2c461c12266c4cd0022480c711835d07612a0e26682132406388c0838105020600a46698b6d0c0249b47138a832a7238a2541c0210022084c05f80c1088e386c0818e1505c6127c9d981e51c2e4fcc3c38db68ed7017c03f8a82899b00840088213017e03049018e23088e386c02f81031c2a01fc083810505c603b40148cd30ed61c1471681f1190238a425084cc99031944a9c4213842658ca541c1f1099b1ef43f093d88427111c081810700220e549c88e2b095615e41098db701960a0c70b42139c2a0e5471584ab1c5238b42b184ad1c624fcc0ec862927e6385c70d83951c5612b471386111506084c2668c80ac67480c71196331c420d24b2a5633892a111c70d805f0206385403f82e30f7a1efc89687e121f644acb198e312c9e)))) (q (q (ReplayFast.packedGroup 6 0x442c13e80a727cd0e56ae58243806a45620c3cb6d072a38c40c58db700220bac12191a5017e38740c3911322161e842568e27094e1e1a256c18b1b6e5abc038424385d6062c6db8011017a125425687871c4e23042588e2b1c5a38a435e94970b3607c40fb82431c2a445471144ad83160b8c6db4395831636dc008815105ea38ac05f8395092a12d42598e271c5238b48928083109644ac87d9293006a386414b8e1b26be444c2568e231c3a1a9c62744ad831636dc008935f296a59947114433805a0f141e68e2521e638a20c5d67f2cb61ef47188063031638ac0718011086612b405f8e19230638bc35f82d90b3a4fcc70b8607047a09f484b913b058a203c70e88d305f2388a3dec063031638ac0718011086612b405f859d27e6385c17d83011c3a388c1db965b100a3862219c18b1c56038c9f98e1700c6004471387bd086638c425780bf05fe0bec1808e1b1c3a388c889913b101e2034b4b44339c4e062c7158e2f0d7e596c219964c8f7b038c7178063002218243028e1b1c620bfc89f418ba30638bc36193f31c2e1ef4709818b102a219c46a8e2c83174fcc70b800f11a6388c710818b22791ef616e859d1c5e4fcc70b81e7085e389c24c94808f6f12cc468478d893248023b5c3031c5a08ec0308395092a09241288e191c3a0b1444f80bd00220c2c93a468b9c3e1b0c2ce84b5096238c4714868b0492094470c93411c391a2e2588e291c5a12d4718859d001e0a5418586232d7d0c2e0fa81f70615188e02d808305c212541a9917f269a00bc1e290908c37030403845ada216210c9f5801526210c360c7816302c214d429d8ade861306240b142e38196385c171819d1c410b8e1ca8e2b0022032c88f8e16830f36dc2ce8e1f05e2386c17a8e310c0e0bbc70e91130ffa20b41798e230196385c1718187001e00440b08331231638b2171c0cb1c2e0e5471580111c260b8c0b5911e85c7167470f82f11c360bcc711833705ea38c430382ef1c3a444c88587a10ffa424c04e91fb0295084e0f5936082a303a4184414d8ffe386a007c14d1c4e5a14716830d1c36003c2ce96bc801f054470a800f0b5a0cc4013830d1c360bf414a83791c3a020430082131c2607d40a68e2700ba0b8c8b045ad861a386c00782fd0426384c0fa814d1c4e149c0a88e1505c603b42d69135010244522d6c14d1c4e4e442d6400f861a386c0a68e2700420044345800f01820e542ce8e2b1c3e0c2417885ad9c62186c311400f9c461dac0a68e2701da084c709868b12021f4c42687cd061a386c0fa852702a23854084805d05c6009c89a9691001e387420b82f70c0216b414a8e3106c64b44397875b13251dae345814d1c4e03b41098e1312021f4c426830d1c3607d429382e3053a387c207859d001e44d2345c30d1c36084c70981f5029a389c29382e306625adc70f8e210b3a0a8414c8db71c3200d403887ab0ed645fc426860128850c363458e170f1a387c0a68e270f7a38c430882131c260b8c710830d01961eda186c1f50a4e0c32345c7bd1c621e3470f81511c2a053471382131c2603b40d7868b05e6388c19b918b23b62402345c78d1c3e03940a68e270f7a38c430882131c2607d429381511c2a0b8c01080110d160e54715896b1c522334117816b2d291ef63c68e1f0426384c0fa814d1c4e149c0a88e1505c603b400882f5272216b442387bd02d6385c07281af045d16b60a88e15005216b23dec78d1c3e0bd49c882131c2607d40a68e270a4e0b8c076884702e2506c3dbc2a91b6d1e362ce868b8426384c0fa814d1c4e149c1718689ac8e0c322d6c0810106387471484b30caa06dc232430d9e5a4e6420b4151829a389c1098e1300ba0b8c03f81ed02a2386c2d68e1f061a16743008e2d0a4e12943e0884d247116b63458e310426384c03f814d1c4e0b8c010801105ea4e442d680bf237203940748db71c2e38ac0b8849916a238b22d6c68b1c62084c70981ed00fe0534713805d05c6125425987c11c5238b44268688861b1a2c71882131c2607b403f814d1c4e01741718e1f0b3a0c343e0884d0b5a12cc7148e2d0d130f0c293840e8b5b068c014801b00421e340a68e270426384c008868b1c62387c3448e2d0a4e008405f859d03da0b8c03f805d061a1f0444687b90fba03b401487b70eb216b42b085631c52195423247b7957a19548d3478dac6a0e0a344c59d0d1638c40a88e1b0426384c0a68e270602388c19b96850d111a2e0a88e1b0426384c0f6814d1c4e0b8c30884a70f1a1edc70f859d0d160cdc85d8e228f6f1e340a68e2702a2386c1098e1305de0bcc70e8e2304860cdc3e78e2c8f1b053471381511c3618441098e1301da0084008878d01820e5405f8e2b095638b4a948e288f1b053471384a702a2386c30882131c2607b403f805d05c61efc3e090fb109a1a2c3c68e1f15064fac6db8015000a105c0a4910e8f1b084c70981511c3638840a68e27094e07b4171807f00ba1efc87d861105464fb470c468b829a389c25382131c2607b4171807f02a2386c30888ec8c47053471382131c2603b4010801101820e5405f8e2b095638b49468e2882a3053471382131c2603b401080270022054431180c1072a16747158e1f05e2467c1848295095638c471683311c5238bc302928c8c470c341098e1303da01fc0a68e2705c6) (q (ReplayFast.packedGroup 6 0xf6c14c8e190dd205ac060805b06e628ec717906d0d8607020a2c23f2685003e0c58db7001e386411e81870182002c11187a1221609ec0a28803029a387c9a18e1d04fa04fc709966106f24be40f68e14828b003c70c823d04461e84885827b0016061c060818b1b6e016c0a296611131088e0078e19031636dc01a839c801f04fc70981870156062c6db800f002205c470b86e904461e843c38e250686200489d884d061602040418e1d2b2e38a2185c18b1b6e061c09f8e1302e2385c37487871c4a030402d912d061610a471392212d050d0e0c3813f1c26062c6db801102e2385c37482230f421e1c712834304f605140a4864323450d0e0c58db7000a5a0a111c00b031636dc09f8e130022061c060805b2216598444c814503da46a4b2f4011801604fc709966112c600440c3414d8016598409f8e13030e039470b81e7002303040c58db700b645e2005c13f1c26061c060818b1b6e388c0f9800b1c3e039470b8171029a5af4005c1870182062c6db805b027e384c71181f3001644b489d88990f42004470d8337231100461a1813f1c26388c0f9818b1b6e016c0c380c1001622643d080111c4a088c01780351c3209240c380af0156062c6db800f052a18040168c1d078a38a44748e26844704fc7098e2303e6062c6db805b030e030400588990f421672008c18b1b6e00dc008400b8686388c09f8e13030e02ac0078081010600040068e1d1c52002c70c824b1cf6389400887a122161334b2c8e1a8023061c060818b1b6e003c008878700de1ba42cd400b830e388c1a1800b1c2e1ba40c58db70002030471786c300e21ea4409919a8017062c6db800b027e384c0f981870182003c0088171076e45c43d087a710521f243f58e2d117e088c2cb839e8687388c2098e1b08660d0c712800b00020cc409f8e130b3a1e843e484292cea389a2cec18b1b6e0e7630d8186869f052c8809170868710cc0058001066204fc70981f3030e03040c58db70686387c0728e1702e24dd403743438866020c71480811c3a002c198813f1c2607cc0c3818b1b6e0d0c3748e1702e2052c1ce87d086870c0c198813f1c26061c06080b10316334c25c80eb0b3a1f240a5816b1c420d0c1a785ab0f56219c71786c321de130c2d784670466531c4a4865707a61c122d5c18b0f0e36da2cec18b1b6e1e843c34433866204fc70981f3030e03040c58db700b622643d0859d08661e1c712459d830e03040c58db700b638ac37480e91c2e4a0c70f4433827e384c0f9818b1b6e061c06080ab001e334c7108343069e10cc3298e188867092498d4413827e384c71181f3030e03040c58db70ffe0cc409f8e131c4607cc0c380c1031636dc0b88e170dd2039470f84131c4a10a471384330002003492a9286882700dc3c3917f0f420034885827a857316c42d5413f88262db42ce82b9027e210c0c3841301d238ac2ce85210932591c20a413f88262db43d081870826039470b80e91c56167429080c1031636dc29c8e271c5a12640f591750c8605ac1748e21027e388a209c59d0572387c3118e1b05ba167429086890f42210c885964704fa00542094689831636dc0c380c1001e0044344912102c11a2670f86231c36167429083311c5a0b740c58db7030e129432181eb1c2e1ba4b419189000e49844004643830e03043444623801e0044b46967902c1167600780110d15061e0c38423884638b215cc5391c4d061e3de8e1d0c86188c7138069030e0ae470d82dd031636dc2ce805b00221dac89680831c5212c405f82fb1c621f34300925c8f9b0ae470d93b312991ef632181870572386c16e818b1b6e167402d8081225a1dae0c58db70ed638ac3d287871c4a188c8d14787806e5a0a3b5c6232d69190e31191231c4d188e32180a50c451a2eb4681628c870ae470d9647030e0b740c58db70b3a1e1a0a2c331001e00440b581452b210c2e0b5800f002214840a3830a8c47061c15c8e1b05ba062c6db859d0c461804b4287868c47061c15c8e1b031636dc7178609129a239c716443380b62264896917f0f761e8489d800522ea052413d430b82c6384a15cc30b05fe38c40c386231c561b0424e82f71c3a020417e8e2305b2019c2ce818b1b6e0ae470c8249261e389c716818b1b6e016c00781f72d662264017885f08650ae601a82c5047e01c43d088030571188e18582f71c3a0bfc71881870b3a062c6db8e2f0d7e596470c87f30f9e1904321880f1c521e949858ae68617019c008830b1c56446c714868b0c46389a345c30b1c56019c00891c08c4738b41858e2b00ce38bc0c3818b1b6e004405f84af1c62181417088e908471f34710430b80ce061c181818b1b6e004471780bf08461a2c713884f1c621dac25982951c5a38a4198830b2cd6149c84a890d000621343d596828847062c6db8e2f030e167400780110fea389c31084b1084638c47168e29051e0a240b487bd0c451fd63008495031636dc0c386c30b3a00444278e31096638b471491252256213443187ab21de23548ba85af1c2e05ac11b47cf85b659ea3e6d1870f7b07d470941879c3e061c717459bad3e385a256d2472d050b8e11e80352d0609a43fa87a8830f2db40c380110c0e18247188e2705ea46fa0c3c18b1b6e061c032806700d2384c1718e1b1c4e38841518e19047a00d403887a11086) (ReplayFast.packedGroup 6 0x3e76061945e971b2e342cf8b6698df31bc6494cb183d607d47654971a04a25c47d74cab88b24492650c653137a04844ec4353893a0d4a588ccab196218c46504b0d9c9e3e841648f9c960f2c345888631160d44962bd8574a24700cc065817300dd4486252911c995f020416d912c9947328c657511da46200dcad951178196030c72248258ef2209288ac6fd0e02189a53ec4bd0d9529d63509284941b29d45068a7d022e2d8a09ec029003e04f2887c0cb257d3b367798ecd0bce3baa879d06326b143c6746937d1d95434638083252bad0b9617482e51f35289651289f9042a26f285dd059052a0bfc41550a989e2167c2944c8d88963232851ca63010d247e0f2891e899b0ba42665097894a5aea84ac1e72c8941ce38c94b69473079c51c506d88d259da7f6c49924611f463bc87d09f9b1884b2b414f81d2053a141c1fb05050c260fd83089f0b175ca6e4c65aada31927c0c03124513cb60c294169c2312ac70848fb896623ea317c6610c5d164639c8590972319a45c848e98ef623a2785c57d255120560e888149caf198c8e64e558e5a4962725c661295d2bc61928af08ec750d43b144db893a136a12fc71904bd38c606692928b231c3c2c84b918efa2e4251eca3d056538be06c917c9c5b0364a424e2b80a24342714c1ed2895166e25084690b62525454788dc86eb019412580fb00a200b417c820325460dd48ff859b02c5389e17d86552545389637d94ac9c4707dc3ad93869c4304cc09685d89c3f0fd42444e1d87ba540a2b2c5b30aca12e421d96489c371c4439f4e19aa821d02182c3050cf21b1a70bc5972831208e33583ff07e250c437f85d5297a55dcadf433b90460cea70ac6672a99384e384938a9bd345348304db78e36164ca0c4cd38e4a248414c93fc843b13a4389873f2a2e236446b88e110d621d444b92fd213214ac27985b3007e079c0b6812501a61f1410e4cad8232438a653c7810b0a582a110c0d10441328e6518ca70cfe32b2651c6730cee328a657ccab196219c4657436786ce058264bc58103664bba627c4dd0abd308e2e88b6d87ea50c25a8c65f0cb22bde17d86b695d7039411b48f38cee5434479861495cf052419f4adf8366300a55ecf471daa05c46f74a8385fa0a5253cc5c50f79298e332907694ab12642614841807a0f84420808a947710ec57b479180c21e424c9c4230c4d088611088d28dc31b8421c4963893249ea4acc1e7043d1b3e36986cf0ead247e0b9891e9293179cb0449018e020c94191939b286123b608b811f14c523a639586ab0ed9239e1fa94ce91a300740138136919b02bcaa448bf94f222fc08c812113a922fe504811716b9227e249857f08ca122a20bc4a50a4e105a446c72b0ee10f962f3807328560f9242ec2e92d592156250933a909f5a0c24c94269097077402581da908f014402681de90534a3c48641b981fa06e240ac0d9012b012c04a480f8f024baa402c59310b91ffe33083128feb112c64b4791ac82129c3c840c5807a03140df9333034d1fce38c94b715a64c0c47a816d28711f9695785fa8fc312f436247d18d221dba3e7c661295e3b9c62593f48f9b4b04a8492af2736308a0abc1570642557a34ac695245d1ef61ee85e88f67173c851476b8e9e124a3b3c4210dd30a3c314468b8ef6573a344c029003e04d2329c6530232047c52b465394f6045c5b0464380ce0bfcaf541c18382395c72582c51ca908e626882388c473bbc750816f1bf916ae0fc951c8b3b1bec38183628b3717747f644f589e213d2219c39308e50d2e1a587670761108e38086f906c1104e24d81f711310e7602693d286870c0498f430b82d604e46e2423f81fa2562111c49b019211ac2b181a70fca1f8442a87b30886001c04541c183823f341668f8483830b4c1648f8083171d3c0f04187840241ca0a7c2f51e15053623e92df003e574a09fc0d324a503ae35786b70966197a008c47d0131003e33292848017002c0a68e1b001e388c16f96bc801f053470d96b7029e0cc40a68e1b027e384c0c58db70022385c0b8800b014e061c0608e1f01d60b8416d800f1c62387471390592d42180430f8e2924fa4fd4b33414f827e384c0c58db70022385c0b8800b030e03040a78e1f05b60b7c70e8e2322ea0de43d091f51c29053e0a68e1b001604fc7098187038238740a78de883830704711814d1c3604fc709818b1b6e004470b8171030e03041bc8e1521e246720e0c18701d238ac0a68e1b027e384c0c58db70022385c0b8800b014e028c06090f100de1e8488b943c829b388400581870156463c715813f1c26062c6db80111c2e05c405380a30182053470c803522e21e9c3d587eb10ce38b42d888d528fa4fa20a6c00b05ba0a8c70f40118016061c0728e1f05be388c16d8e1d05c238c416e8e1b014e04fc709800f1c4e00443d08a552d3900460c380e51c3e002c16e8e1b2d125a62007c00b05be388c16d8e1d05c238c416e8e1b2ce241b2005c1870016003cb4786e8801f002c0c5800f030e4474075400f8016061c07490a88017003c70d800b027e384c0c380c1031636dc02d801102d605c47108e17068e0a6437480e51c320f6c70f84231c5a0dcc0a68a3b1c4e38bcb4485270d861e84b4e81c0829b002c0078e1b0022108c0c3813f1c26062c6db81711c2e039470f8e21068e))) (q (ReplayFast.packedGroup 6 0x99e011806900ca008400c826684ef008c0348065004200643048267827639da006c9470a9a24b448c81bb0046008400c800d04ce09dc09d800a84ef01c43d187af28ad099e0118065004200d4018800b266e38ca006c9470a9a1b2449687110e7e2364435800d006e0e1c28a8940801b251c2a689190b0e241430486110a8a1b2449687110e7e235c43a80710f421e8c88588870fe2099c8bf800d11fa23fc95e827b09d2414c2d4852a84cf251c2a68903125a008c032802105ba09dc1c3838904ce3b4c99b82a31ce5241648c8023016a02ac03480650042344c73b9337039e3b3c75e803500fe45fc16e82eb1dc63c1c367831282f31b2449687110e7e23843eb88df0f3224640dd8023016602ac034806500b200640ba8179006624147628237223e16bc7818f05019e126cb4193e90f421e8c3d584670f5e219c2628635071202241828e39227e38b475e490592061b2449687110e7e23843eb817502f200cc48c81bb004602cc055806900ca018c01280190c1224144848237223e53842d78f0f0872033c24c968327d21e8c23387af080e534c1c480891c7924260328eca920b008c8ed46c98046476c01189030672242448589150d9224144c1490ba386240a484d1c313451b2648191c31212008c034806700c6008400c89150d9205c409d94131b851b264c1892d1212008c48a821b128e15144c784e90e3a019c032890b097213744d392fd10de21a43cc88750a5a1b2430886051db91b261dc86c8921724b44848023122a086c4a389190b0e081c19c80b7016a019401080192a6a4ebc4d3877b13521adc33b813b1cfd2426484890b128d244609d9414921302cc01180ab0b5e08dc03380210032242409d8e829213008c05980ab0b5e08dc03480210032242409d8e86921f0e249ae49098166008c05585af046e008400c860902763a3219cc9090b060ce4485c5591225241608f89528b07008c19e43398672160c6e0890512135164a32490580ce01a4314866f132211cc1c993491221160e0338069125a2414395862b0b864ffc2c194591311241603380690c5219bc05b80b50d6a1ccc398895d20a626422c1c06700d218a4337872b0c56160ca2c898c8b0718dc3a088d911be22743cc890486730ce4a028582920b01a403186370bd24cac36245ef843637a219cc33907264d242c1c02312f2240a19cc06700d218a4337892d20c2238c41b88d710ea207c46c886b0e261ce43008023016a02cc032806308e6245c2c183b112ce052485e8dd306723bd4376852b094a17bc1dd821b02e6251c97e854d1309160e011891700ce01a43148521016e02d4031873323b6255435a8c4f130a047c21c84e92ad1008e481836b004504562c794ba8047374448c811523da24b40118951060e2492011c023123204562ad8583022a021c3bc88f98d221db208ac54b0229008e481892d06e2008c487420d87ea395a011c90b0ab613a4034806320c22364435850d07b210e4481894706e20834390892d016e02ac034806700ca006401184b909ca427ca3c94e7154a09c41c3957d12a218d44a5483590de18c449d47cb906a0eea04ec09d00dd17363bd8b4689e74dec28a420d8ab623e40b58903125a01644a38909120a14842ae8555032e25944ad90610e2613a449b88d911ae23844358875112e426401f891b1d4614a4295924f0b6613cc10683bf02961f2c3e987c30f12213409283190b9a1e3248dc9470b1e257c6df9415123536fe1c5892c926f241448192fd10e22384830837112c924160b58904921336fc481c9371c6e240c484854d126e240c71b89090a7e0cf471bc9031ba324b42aa91cc927717149bf49039276244c8f68937120637442ad89469ba347b449b89031ba216bc2a59405022937466e891ed126e250c2a589029ba316bc284893b00ca018c290906109d22364435850f021e374410381a10abd3746274906111b221ac2879099007e043c47088970a4216bc8f68509126e24ec05980ab00ca018c75185b71ba256643d1855f0f86068411a81bb2496049407780f11c6e073475c4ea3a34e545a73ac1eb043d3746034806500c637442938dfa926f24ec49680b3015601a40328063004200640b591f50a1204ec6e29437045e447c2a2893712a6263c08f8e751d3a149c75149378a8a47ec1c3806500ce24dc4a18e2520c2501419092b912aa13d44a251fb80ca018c00c816b0042142409d86230a8a01a403380590e2a417c46c88d711c221ac3eb838711ee250c27481491dda374476a8e7512de512408e811321320efc99051f5925a47340b591daa3db0e1c49651db8a7e153419e51cd870e250249dc5590a92426c08a492d925a0e3449d51c587f2395a8e1c54906e2156419e51c18e0645ec8dfc2c1070546a602993aa948329041c78aaea34f1c4c38a895ca34710ec82b45898cd60ffc2c49466a33f0fd4b02519d8baa09242fc519b875e53c23e8c3a70fa12e363a8874b0db5253e4a78b8d16e902a624e80a886af3d8c3618f5282b30d5c0ac91832d45463e06a80d31ea544962d89124a317129c20a51898f9620641f15187a0ba147a5f3c4f117cd460e382917b8a0a140c0165179893a1b042625171a0b2196a8b0c0711f0200cc005514d8966511289fc07f238544d601a93e8a24b125c069821323893e8606694232511) (q (ReplayFast.packedGroup 6 0x148de47e5800a1f92480c0051201249600293c48bb300142ec4695800a1a5248dc00522352466002931a922f001473d4151800a05421a1c005068524560028b00922700144e44911800a4aba487c0052a9d150e002854292170014a504909800a2672482c00512d51f3600287cc9207001481b4155800a0552451c00511450c76002831c91ff001458248fd800a3072325c0050c9508ae002822a91ef001455d48e5800a58d246dc0052c7d22e6002939a904b00149d647f9800a46923f7c00526ad1ef60028ef88f27001495240bf800a02fa26fc00509bd00b6002802c8daf001482e46c988d2427a2e5c587101e03ca2c1c1b32acd15f663683628a7b163c6f4450194c603ca271c67b09c615d20bcc691263205e48ec86fb0c5e0de433d44f3869248121e9c63704ed0e8637587bc869f1994a96433d851e3e1219cc6610d221de428043058e5e1db213dc105227909deb14956a84cf1bec92083d2842f31eca4f4209a99a1954a6441d7800a45ec756802c82f315ec37f86f90ae2194498c4147874e536a0a1c705023b001482441138cc2209205bc6a1276d02ce0fc81cb045d02ae066834e80d3418461e40678f0222e2032c0fb02c5018e472816280b30bac7ce4025877e0f82011d093231900869758086803319ac70f400d8afa4b5a002c92d0046503436489190672003400285450a9a019446c886b00b2081c0b6802512f64e0c4c38023004200644884025801a01640b8816d000a153401286c90672008c0348063004200640a480671302256c09d8dc726d250149e1898480cf1b2419c80050a8a019446c886b001a01640b692fc80b324b4002854d239a24b43648025067200142a2806511ae2364471883700ce00340a490e3023a047c27481430e2601644a588f701560eec16e944904f61fe43c487930b96233a055c6c9004a0ce4002854500ca235c033800d0292438c08f88f7129604742748143028e1c4c43a805907260ba40558945289213343fc87fd0f1220b420590a9074102ae01189030d921ce41b9944d1231019e49680050a8a5152032c73f20c21c444c54005804a003449686c90672008c05980ab128e08dc10d80050972160c29f8065021e16dc44a92b511b6386c4c0406580ca16dc449889510d6236c3a090d30c1226944c0853d132e549c4a5406580d2018ca038de4800b160c032892d128e086c0598023015608dc012833900d2018c29f80051bca37ac304898102f23dba002c52100ca24b44a3821b0166008c0558237001a24640dd80b700d205bc8f680050fde1fc442187db0f463e040338e891eda3da4723890d039e3dcc78b93e303da03d408940678a7e1484011806900425a0c0038035002a3a1c99b8f3e802b12642074005801a05bc29f8521125a251c10d80b3004602ac11b80250042019c0eb8015000a08f44278e89266e3d020ebc025128e02cc01180ab046e24b410d80650a7e00340b780670042075c10b93371d12126410486091d19085e7a08499041218247a142098a7e14843648339225213cc4c041d7804a243c4964067804624b403480211d0e4cdc4878f3e80cb018c03483d9087100960068023125a02cc055806900ce018c0128947046e086c7a58de102de3a0c0328f4d03ae3d2401b83bf109e148419e41d78046008405ac51d143501960598023015608dc03380691e96251c36484b908623d2403287a1108602d438892c2816b52ac84b8de880cb02cc01180ab046e019c2188f4900c637846968919016a3e049448e411e8a075c36b8312804b00343648339004602cc03480670a8a009488f84dd00ca05c47a582771e9d0196034806700c637c46fa8df30a4e262c31a898c804b018c033800d004a05c401180210a9a05b41048dc2804b0034032891900ce099c13b830502de3d3c2d781bb016e019c0128fc51d2e072c0e88f1f1ca207b407a80311f024fa43d0846708d61f6c10b8fc28a47158422e430580ce018c6f94277801a01942a685450b5e1b2419c81f50a4e262c4bd87110e7e23644358277023e250a13bd3830b4e22248959231081e13b428842678b5e06ec05b806900ce018c0128fb91be23d2c0b78e931f76072c0e881f51e36393c07a80311f02088c9f487a11f6e119c3ed821788ba044e2b081a680cb01a403380650226126424d8fba822701a40338fb9094a3f12032c023016601a4033911f00ca05c47a584a51e9d0196034806700c637cc2528df0801b019c0328063001a373c49682170225082600c813a82271b2449681130e221cfc47087d711be1e64033806500c600346e780691dae24640dd8023016602ac02c80191d8205d411b911f006616bc76c8edb2d06033c24c87a10f461eac9f487af10ce119c2628635071202241828e35227e38b475b411380ce0194031800d1b9e01a476b8339004602cc0558059129a099c1048ec111b2238411b911f10d61f5c2a2854d1db23b6c0ba898b1302033c24c85230066044c9489321077e1432133c06700ca018c0068dcf125a085e01180210032086c0b989471ce2153409d420986721b2401180b301560194010801920c2262c29f8545130208dc09d894b023e39ba006c00d125a0ce4a044179823e252a006c06900ca018c0068dd50c12376a006c92d02f2086c104821702e600344a3854d00ca09dc13384a51e25) (ReplayFast.packedGroup 6 0xdbc4e4854b126e1c441da838729f6274c10d95170b264d445bb4a3ba89a315a4e4c54b126e1c441da8beb166e27cc8a7838f18124d445344937876a01a4abf43b580d218cc4e4863300d20ed449b8c16876b0ed43198069147629644ea821b070e1c3ca8b859716d529664ea821b21a6238444b92dd070e56049a88b7893ab0e1c4ea4a3b8c6601a451d8bed0a7e2ff459c83210c6601a41c790d32a3e29ac1c9944d09ea302a51dc0690c660ed44fa8a3b149b2ff4a618b38947718cc0348b390e1e18cc8a7838f18164d4453543b5876a18cc03489c9986226f61c38b9e90f7250c2bc43b580d221ec1da8633126f0e1c5c243b590f6152c387863300d222c42cb8441076a545a458c38716d521f610a8de890f718cc0348b390c66567a437c60510f51d9e6378c7e8dd3198434786da85271ccc1b083630526056c9de46e7875e0eb4309469b8e1613dc38246998e161b5c48a4647853610e2309c4cf09c202fa2bed2d911dd150e2b887530e0914be1d183a5017d10ce77781711bf90cf6190857d06fd0b5e29c94b2856f1e0433490e682af250428f4069828e01a43b3869b13061bfc14781570842550c4938543017e24b403b84e1055e0a4602a843880d357fc0a393b900d20a3c0ab84dd23aa1e0449241578d32107c314406980d2055c1488b35051e14bc598429182ae01a45a0415780d2055c5b380692c32055ca9b9065067a1ccc1478b5921a61ba449b88d70cde0a44239944f16e9055e19e80692c32055c15b82d70716293216bcb550dd2184c3378432856f0adcb0c415782ae051a034c387067a051c399828f1d9201a43238bfb17f22ffc5f290d3071e236453288b30dd219bc50f82d7147655ba323c069070e0cf40a38733051e3b2415b8c1518322fa486988d911ae22cc5339065051e1ccc37489370cde0a4416b8a3b180d0ade147852e80d341941c38739067a051c399828f1d922fd461b8c051852171c03488d9071e22cc53986e9126e19bc32382d7056e10ec6268be3087a304c0d983828a5f434c46b887520c61c3ca8f90730b2e0e4c33791150a5e18a2309c28f0e6621f2297c4092a8e0504297433d8e7214240a3855f02af0dac03d95532c3e0c44aff873302ae021c05f866112f5051e0a3833d097f18dc31989c91859051e0a3833d0c6e546c31b955a828f0cf431b8b87067a18dc1478147084252cc30987670cde260c2eb86ff0a7e56ac19e8637097e1b9c387898d137a0e1caf38c3310de54ec4588a58937b18dc55244bf8c6e1cfc46c88b3154a0e1c8a78c33181e0b5c21d879e828f0cf40a384bf067a18dc0a3898b8c6611520a3c33d0c6e29ec5b781470a9a298c53d89bd067a18dc4c54a7b871e26f619e8637137a300431b89a4937b051c19e863714c62a0452b8637137a530c2a68a7a95030a3c19e86371502418446b90630e261ccc190897f10fa2ea41c982910ebe2df433786270dfe4ae2540c14715020cf2552c38713f12a062a68637070e27e4a618bf094c7156c0a3c33d0c6618dc0a38c2d067a27261c384be93530e3c54a49a7a78210e20a3c147067a18dc1c7951893172d8465689d8843b165c10e49378b161c0c47b83fb2561051e4c5833d0c6e051c49b8a89150226f453785ef8b2e17ba49bc28f0e6626a4374866f134d1ba614787330dd2189c37f8937085252f24d4c33d0c6e434c470889713522cf45c48b6f13b2165c86749a9867a18dc86988d910d60e1c4fc8c0127ee2fc24d3c473072621f24c5c14713151aae14786ab0561262e19e8637051e1ccc4bf898c828f0cf431b81472ab2295a0a3c14706d60a3c39980872bc2175c1c9898b0c4d051e19e8637028e26324d2c38716dd26366068c3a867b26342a2833c9347167c389906310ea4d8c30290a893271ccc17982f51325267619291d6932f56845ad498d867a263497f854d17d526461c389f2931b263497f8b3729862fea43ec32110fa0dfa4c6c33d131a156c4f9498d938e156c19ec33d182a0cf41c38b8292ff0c84ab383a710fb31b41b4433d867a2e4c19e8b7e906704b4016433d8c6a55fc4c3833d130e25fc1b5887d06de0a3c4c3832121a6236446b88b320c620cc1c9944d06fe0df4aa38c6d056e260c3b385c30bae19bc32390a1190d20ce419821b132d21f643e833d867a021a43ec28f064230a44c4898d11ae0e4ca26837f2a8e30240d18c6d132221f24bfc6352afe25fcaf083a7072626344cb821b06de20ce23990d30d7e20ca4cbca2f2a3e11cc50989918cde1d9a4c6cc29131a263a4bfd5e107260e9c147897f131e4d54a8f8af2931f30a4a8f8bfa930f261c8fc8a68931b1d9c4c5c66f08e526268698c28930f0e2c1c78b368d571aac832828f0e6601dc03c88f706c20d941d692508d57107c35586e8930b2bc45d94983851e4de24c0c597143d1e5e2cb8de88d4b05243cb46a38d461a9405f497b8d464f94258928480431c2c2c5802092f31a4436d496b82923bca4b3d0cb0edd2596067929292bf07ec0b3495d816202ec117495b92b6257423584691cb52576800846f1cbd256e730901508da400a4aacc6d281d254e62a940e82b30804adb409981b60262002c00502b1254600291c0929700148c34947800a542a4a2c0052305250e002917a92830014715493b800a434249bc0051c41208e0028822925b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x326a4b3ca2f13ce0e5c4f94901954a2762450c9a518011e2e5b4838717f51d9e21b82b28b7716ec3b347759ff23fdc7fd8f2304463962373c7150e222f2a1e2c4d307891a763198a1282b71c440ad46998cce4b3a2c4c55b010d147e0db88a0880b57fc1f885870f02384caff83ff81e64b121f8c0872bfd0f161f4841b08710eb62548e2286ef0144016430587ba2f8a0adc7130e2a2f1a0abc3ff02ad024e1bb924c80d31e2c5db400580d21c24049872f000a056c2e886631cae0fc420288f70e0a542436b415b82b601a40498005075a09b413783c50dae1dd418283f90e5e1624380891123be03ec28f874f12cd16260348093000a0eb4136826f0dae1cbc38483210e090f162e790650d310eb6034800507f2024c3ba830502b64e744c7430587f21cbc33393b90ef20c149b683f104aa42e43738770800b024c39780690e1200142e886632962395ca8483ad064a1c140838a56875b1c2451d400582b6024c397924d0009056e1d38092800b1dd439c80050abd054e0588312800b024c00283250e5e0dac0a983a706c50016034809302b60dac002826f04da0eb43e6874d075f0e9c2c443ad8e5e199c3bc890110de054c4ce8363052e1b9c970400580d2024c3978775075a00140ad807b10fa0dac158828b050e174c1d78153074e43521d7c8b9062602c40749268800b01ec1b582b1050e2904145887d0e1217ec38283fd000a0f2c4a1908b210a53f21d6c667060a1a741d6877906d61cbc75f8e810e0202fc1d7967282b7024c034872f051e173c3ba8709078a09b451f8a490bea24ec3e6898502b6295e1d391de94931dd40498069078a09b413785cf0e5e1c242fb96050eaa48fc83290b7128a283c845810b25de57fa51fc3c5012601a4397828f0b9e1c241b586ab95e2419450743c5812601a449a86ad0e5e0a3c9fe93b90b9e1c24490939d0eaa19ac1e2842b0d561ecc48a82af06d64c1418980e502020784aff4981924604da408c04d00a20782182c77906091dd604983a700d2024c3ba872f147d1dd60348093102226044c48a4907fa0fac47b872f0b120da43a687cd0eea3f34aa14a4980d2024c4c08811074e2922529c2b5068e0aba524c72f149228fe0ae8a3f0f9929264c4872f131e09b48ef893b147f1d343b8498f8bfe1d342c44981812601a43bc919b1caa0eb405f83111c29204658780688b131cbc4b343ad875a1a7c9a9409380d2024c4c7898107f2395c29f881114a5055e2c5866b0b12533c0968156931f024c51f8981149205ac4c78a5916c22d8c31a8b5d00d252c41378e570cc617443848733051e24d452b93fd0cde0f1423989c911ee0e4c0ad954694932604034898f149218d452c8b5d139e0dac52b4a5980d2263c72b83d9130228fcb0c8dcb169d295e72b86630ba21c24399828f27fa2bc41e289c8931f26044c78a53949218d4b184a49812626045c3498f947e024c40880689303292431a8a3f00d20e341c3898f15a2260472b498f8c6a024c0348811070e567a408c9350e660a3c9fe84b5102248fc8d7898e949b047c1974a4981262dea520c701064a22e42fd4a3f8a8a01a44c48093161e28fc5248635149928fe034898901262c3c5208635147d29365558391010e294a51fc38d071e021c51f4a49955e021c1c88a5694830e340438a4093131cd438486632962395c4c4950914770c8448c4a2388aa2e6a507c26f04da00b24e4c9212a1209bc016432f8e7e2364435881b2aea0cba4c7c5cf0e661c249fe8627083e263a080c1011435056e1a8815b00c5268e05780bd09c9263e39992251022018caa346478c8e17ea049c0690cce024c38489f72bfd055e1f887090bee1bfc37c8156812701a433395090f9a006c04983f90dae57fc09694bc90fb01ec1b582b481271ce4049855f00d2199c3e680292bfe542400d873510f9262638485d1141d21f638480870ba2243a049d5ff0e7201a433387cd0036024c03d836b02a604acaa981a1044a08a43098097010e06bc34a887d14912606399828f08524ff249bc2c305de53fa437c8b9122217da411c69327c1122e12a86da880710ac14d93fc81270fd433384d32afa239c72b840316da174c24580932c92208c3e6886f0abe550c0d88c468917199c245889f092612cc43ec74f29d121be5b685d30df2134c473807b06d654444ce854b052e5aa436f4093812644bc6dd4797950e083c10a8a228bdf163c64a4235816202ec11a40f98e5e0ebc3b8406980d2153407c406980d24b120a3c387169101a603481470c660ed20a3c0f900d215142ad863317da29344fa40f9828e535407c43b5870e58c21b7d59f167103e61da94d1076a03e49aa41a981e206a207cc0f9076a0dbc3cb853f070e2da42f789d28f2f0dbc07c8937076a1e5c29f8bfb131e26241c988d7289a268c604479793e629a4108853f0f2e2fea1b7c55501f30ed4a68873906de157c1da9355076a0dbc49b898101f2314c43790612a3e235c1c989a3147521be2cb887d14ed03e6190836b126e1c441da886f070e2da403d80f907260dfca2681a313ae2dda437c937076a0e2c4378a7e93030c841b5871117d62fec03d8b37071e29a407c839306fe51340d189d7181103e62cb84e901f24bd449f810f028250ca437c59709d221bc4c04603919e21e4301937286df0ed4a6883b51392) (ReplayFast.packedGroup 6 0x31d263ec7131c391f4639787d09307175c4c14c798ac2312a63ac69100cd1156319863708aa57ba5dbc005176d276e4ed838f137d31be147807b05610d3e2eb834e92c712cc4b14293864a0a4a633c63322bd11862c38460875b0bb41d6483181a620c262bc7191c2d24ee191893a818b07940624bc7a76250a465245cd8d4217321d0c89d07ba0e821d7cbc7075e231e39985cf273a0a3c214862a875f0ebca5883f0875f231ca588c37075e2f1a629c77b0eda49dc9d743af8ef60eba616c587015a089c0d58a9703b9231ea588bc7185a0c84b0c874111ae418c46c88b3253a231c18e4c5191b221ac6284c37986e57fa628c50d171520ae337944690471744331865f104620aa488c6ff122252f2626c3fd07d6240a620c12b03b523fe16088fe987f198c38491e6986f199c38489f688e3237c3cc88d910ae11c43f0843b186d30f61698e5c986f19bc9654c2da96201a260ec6610d1e019a60cd26d0871304e3a7904c981b113c05f4c0b807e214a604c84725dd1a9e35486a7017d301e026930497ff18cc84e4bf99cae01a25f8c4d120f12fb6259876c9507502c6e44513852a2a0c2894beba0f21b6a5f3c77925d52f961fd800c97a744f43b84bc7a962096a5dbcbcd0c6a2f2a5d8c25b0cc2019a5d7c66520e12e7e0d7964297371a3c2eb93889733315487c8b0f84060dfa02bc07700ad16e662a81da88f716e423d857095e72c3c5798dcc971331ec1894b87805254e23bacebb1dd23c8c07a8774970b0fa4332845109a259225c1c1b30b02140c22d857696ff07f49ed4b7d817a56e25bdd0f310d12de621a85c887af1c0c1eb4965806a2592588c0af01621ada3afc2f506250cee38d875f067623c2524cc6318cd172615a85c90561282e5248b108af315cc2bc875514165794a9c4a378c6228da0a9c0bd02a52dd605c80ad06252dae3cb89f49493292431a863719352d9e8a98c8a96c307d4793498f8ce2263a5acc43505652d1e03c82b2966b28cc50a92f514111fd63638c5c8897112c3fa8c8d0b1e31f2599c4af26cd2cc66e68e0f1b7a377c6dc8e0b164b03c41114b0fa1e205cc0b88e7c960b44045fb4b018cc21b8a579d37d1bb52b4661f8c510b3e310255dcabb0c0e18248094abb9f4e18147d84aaf8d460a349428457017d2aae075865a951b047432d4a858186032c7214a659ef639341668f9a941711e4ae949d99ff63bc419b8fac8cdb16e4115866c922b00cc018800a87af1c041eb44e38af6138a3cac6710f2922969fd92ec8edf229439e45d9a62e176448a46978e5e1a5a289c2ff0edd0e861d0851293ab12f43f0961d29761b2c9a782e103d644121dacb990769096e12d855b07e127062c7856493630e241c389c0935726ac4d849d3870e2d62107c20f144127465038e8491db54fc47689ec922304cc0968910938f1a644dcc9b9162d194e65086531415096e532825b253925be46687bc8dcb0e1c58e425b84b61b9434cc3871701172617882948b8f0e1c4e8425b84b61b9419ac387169d0af630986e284b71b94527873906e62a3427482bd0b8e0cd4aff855f04b60e1c07989d2866b417c46f88a700d21a645498ef313aa1c542e486712b1a0cd430a46999462276418b958c8b8f1ce41b9814900d22a4c77942bd951a1ce41b986e5149e01a46c68c4f203a25bc15e85c72bfe1a644e342bd89d20af41c489c092df417c47087d711ae21d40348cad0292528c779896f00c212640b2930d240a2a140768f291ffa44247e94a8d949e2e2a372c6e500d21cec46c886b149e2a345d789dd17624fdc58b4aa5871a2b2254ac167261a487ca014a9382ca4c3490291b2951b1ce41b9806915222a345444a9193960e344e14a8d82923bcc0b2930d240a0414542838493570e2c1c489aa95132b241c68b30950b05940b3802701720b0a510ca6f04362a224d6c9ad1442540460a499385e2264a52bc0d522f10ae624d82b892c71bfc52b45198196258a049c6fd0125040628c81009503160496a4a7b85e6421207cc77b01f11eee03087ba90bb00d442e4a7780b64c82539c03126110f9601a83e494d703d492b435385c20d4a534c0d12d2504fe0f5813e857307ac15c422383e2088a52bc3d51901293e2a683f093730e3455a49ad94d226e410d8a848f671ecc52389cb04222cd23d9c38b135a293a323d5551525024e38180930cf51626029840688c31e4c0ed40578122015a202c3ab075202fa1dacbe717c90dbeb00843880d3101457a95ff0b1218d4aff8069080a001439c837307e2153412d831d876a0dba12dd57d0f66096c1948b3302760fac20d8c9708c20c7212dd57d0b9e096c9ce907b14ae06ac0d9841b08c20f5c37d862b051a137c323425b8b9e0fac52b825b180606bc45c425b85120ab4158825b05de01e41894a57964a283a034c40515ea18d431b840514c60fc4532855b000a18dc034878b07e257fc2c3905120c22364435854d132e530c97e929d166e043c52b8b972b1e1cac52086ad249a056426f4a658a8a0fc2531c5eb2bdd296603582b088c3173cac284610c8e12cc3144a578ce6414a524cc9f0c6632a2520c8e90ef6563c3568924947f49fc0ee80fd027528ee63a863318f127ce4f9863515191ece13787b293e72a543198a9093cf00145e6863317a526761ee879a83230644286498f8ce6)) (q (ReplayFast.packedGroup 6 0x1af47a98f5f052e120c7a38a852cd116b630284a71152223c42187ab0822001c2d68f4705360a5c6f192871ea532a624b846911b9329606a919108ce43a2624c7c91086149c252962528ed2f0e62a854b26192d9e6248bc3072e2f7a264c5bb16cd11e623c84c8994307f46084b11918a2c44a9886b6993f289c4f2839713e132569c78a10990f4f44ae948f383c223cc0ef4c839d12379c0b78ec69883016c0308dfa981b37b42f38df8980312bc35b4be5864a42ba5d3c60921b9252e21a894a97131d3c4b04b859bfe3d847d69023201e032cb3445ed8df617b2585c027003609c2546cfa7094a3eb251fc00520d124462e2809a87f30fe448885f6947b164c864938291e707e457547378e6a1cda04dc71711e502663fb809901360ad24d3c613110125e6859938292671c5c49f49258b664bdcab1490984e242b4a6244518e661142440c6610d2a1b6a427d36b22a91f1e60092f518751e0e97e90c726dd1da629a922c8ecb01944aa44bf851e12fc99b93df05611cde192921a8da70f0c42746a98b1604cc8d494bc8d47113cb2443fb82660feca5e46a182662f922f6c6ff0e0626122efcc6d0c5912fe19280fb097d17365d38631173915f62be90728a231ccc1478ec889f721c428844d596221d7a25fc28f2be51156028827088a357cc07d8bb2880b1a0cb0d44018626421449943f7817202ec35c4057804e0c8c1438bb2801f003c269805687db03944a343e98cca10041f688ac856f199422883e92c91015e007825b2bfe015c3c082b722921a4c4924057801e096c33295ff00ae10041f69149078a0fda1f6c66507da1144b2443f791ca23fc32343c58ef225e21a9d18522e9015e02b873906a6003c12d86652bfe242408e91490abe1064462825b2bfe2394456864707b6209202bc73900ae0d4c2af825b001e18cc5cd831c80af1ce41a98373001e1aec12d86652bfe163423385e3023a45247b18d8d203a157c069852117360f1402b92ea878b10d42179007202212648408fec80af1aec332846700ae380451e86d3204a127426188630f4a3e043c38e6308fe401a1a9d5ff04b6003c1a98229044a1994484811d22921a5474d840486a7003c12d95ff06a618cc332811d063a175c3478e4b0dbe113c49681ab0b1a076c0958c8680af015c15885c920b2177c9134353801e096c484854b229257fc332811d00f605ac2c6846706a62e941fb8ee7078a0de445643f7abfe096c332811d07ee0fa40d58405876222b21fbc9a72c910d4e35d8e01203a033c8ba87ab10ce130c24e8499092e409480890190d1e4f021a7c58d0122548a08ec58d0122548202bc27104964862007c0570a9a096c08e85d700ae57fc1a78227045a1a8c0079329089e0afe15f8792869f015c08e825b0bae1344aff8b850e7213ec1b986650b1a119c2f1840507ee08e4b248091042e0d3c47288ad085e2e643e381e30356555447d82c119063b3402e84d5203a3f9c794902500fe0d4a1fbc6650b1a0fdc21a8a3f069f175c10b834f0569101633285cd11d2278464a8404823b12fc02b873909f60dcc12d95ff0b1a04742df8d8d23ed047639c80570a8a1a8439b85ed04b657fc5c284fb0cca163422a874b0d52024445688e516fa1c14835811c8d5308e493f83f720cd1156aff825b0e720dcc332858d08aa1d5a350c05704b613ecaff873906e619948f384558bc611546c645ed80ae096c26895ff170a19942e187010bbe12fc3a088d9113a17a41ec82392c92024432b802d0acb06bc1c144fb8ab6015a08ec11d190e487445644f988a200b202bc05709ab18dc57a434f8bae085ca6b828905650556127802c825f455c7c0405782aa1c2c39c812f06e6096caff858d0e82236444e91f70f0619942c683f309aa015c2eb8a75069e2c2c5c489e108a206ac21788ff108e0ad202bcaf5063a4e141f984f90266015a27cc66524d6159437f84fb09f2321c3b488ac8acb19941f984d524d61c2ca44812d023a2e2464386a90ed21d94ad48327052a0ab20aac25b2bfe541439c812f0e82238444b88d910fe21ac1b9825b0cca57fc2c68aa7138e2e2c38a92db07b20554b0d84eb27061594955810f0b26163c0489619169e17b420c88e5115a590c1bc8769035e2a320aac38d193e0e1c197811f138504be12d81550bae199439c812f0f0657fc2c690771b1a065c5d2819d0356522c0478b0a82ab096caff9505025e152c553961915ea0c74440950e825f155412d95ff2a0a57fc12d812f02aa0a368a0831c825f19942c685d70e561a847c2897b051a228c0978c41190d0556aff874111c2225c46c887f11ae096c3328aa7138e2e2c18e871525b6327c2e283d92c3613542758565102e56b42c7831501222d3c32684190d4e05542ef8c0c993f1d0446c886b070e0e34196938315953256216842921b517b66c685008bbb0f742f6851483af16040d881d6883311441f485dd083132361ec8e1889ab135486d4c8b8bce568a620c1af18812d866458b611d71322e0f681f11de1321e74d9329058200b2585c6a3181904be0978b0a9907535c6414c0d8cca4ca432c896d1819320607d896090af238444b88df0f32236442b929f13a925460d985812572212c4a848ad915a240a63fd163291e076a484c6912c2922b6160890890574284415939e8d1b22b43464c758cc2) (q (ReplayFast.packedGroup 6 0x3740718e4d1bde096491e80e71e8e037472680e91f3e1b7c16a8e91085a057216ac7a30f5e0b54945415d9f4e09640ae8fb101c637bc02d80dd1c9a03a47cf80ad151a1e8442187a5018e3e6c23b85211f5a312476a818300c911de2079231121a0ef47d28fa908ee453212cc0e31bde016c06e8e4d006201f40738f4701d23e7c0568d5502d62af40b986b11d22019407d85210a723e9c5468fad03d6186c3d087a5108629a40639231081e3e8c7cd8fa5077a1da412c8053005905767d6815d1f4a03a47cf80e31bde016c06e8e4d01ce3d1c25481eb27ba1ba63d29288884f023416483791f3505762138fa7094e03a47cf82e101c637bc02d80dd1c9a00c403e80e71e8e0304056815d0dd24f743d2916f224605ac55e876b80ca3a42374c0e70dbe3d1a0aec0e71e8e057436fc1eb1f5905762138fa7094e03a47cf82e101c637bc02d80dd1c9a00c403e80e71e8e030405693dd0f4a45bc891816b157a1ac4748815d01691ac67a38def157a05cc8ff8e90842b281410a89b28d2733f43ab46818e0e1ddc851464baa0a021a2eacca1046d17364ae88cd128e1b6408641d983b228922ddc28d16d516b661188231cad15f66178b9c8af31c6433995bc8adb1abc17f90591555145624d84a1209514462cb919320e513264f289df097a27a2231c3c108da2154883808a84a70a14129864688bb0d1c82c44038b9a2e521fec70b0abd0fb639c800506e50206040923a86f71a04222435b8d7a130a18fc02d11ee0c7a136c1871d7d02ae07780aa846b01a483441b9887619bc965929c8343086c475405980d2560a010c35b0cce0dec136958907da312c231845d1cae52c405d84b300aa208c36f9587054a4c14010829711b6266411a82a3037243646e281a10b5a01645c28a8b193e16c450c43ed87fa0fb42b686672b12100a245c0ef28dd115e48a806e8807575450743fd8cce3afcac485d50bfe0ff448943ed8cce100c2fc83ed0807199cac486ff0ba2304c2bc43ed8cce56241f6943087f7058c325816087db015446d43b5936e26d44df857d136509b61bd86670f024b8436d915d09664f24a1885f927c20154136857b07da54d2136c67b04da250a1bdc66706f60ed21fcc4a511790ed6ae9930b2a250dee2188e5686b747649e3845f096643d21a7c34f2862174c2e895d308710d3eae385d128610d2e0308083093e44b217cc2dd28b90af63a6876a83c318c41f141dd83c2077407e93de851b05ac54387970422305a112cb0115650766510821103b1083e20193a483b3083c60d41ab8a720592096c22500d20014773812d1d9209440d5800f0f9d06ae27b83fb03ad04b637d92b9044a01a43478661000a0764007812d02661bf47258ee70b16312c3148251005a115ca6c8aaf1dce06ac04b837f104a07720ecc22500d21a3c0ec86fb1c963b9ca5e83c707f623fa112ca4f0a224ee43478e4b1dce30745cd800f0e72175c11286250df6155495c8373115e4082112c3cd18961a8447f41d9800a2ec20c3c24b004219a4269834f0b6a2db42e88936825713242dd8c76804304ac2da804700aa007c12580210f02137449b86e90cc215141144021825616d4028804d1502011c02a808712da061c385853f004252f42aa858b03161bec3818847118a1f3c1e781f90c2610e20c3c12b0b6a01440268a81010e25b400f85150cc2011c02a82250efa152447a8e4b045212e430981ab030e07641bf8207062a0c8418e92c5154e586445789c70b8a24cc2db8717072e224c1da88ce8453122c21c4225825616d4028804d1502007c043851512da011c02a8ba3044a1d2c3a7818b108e07e41bd8613087208a4575835a84532a046258e4b040e152c2c8831d258a2a9c4578bfe844b021c4b6812b0b6a014402682f912da021c11283f9051908961148224851b021c09585b500a20134540801f11ea392c28a8ba30cc225b4023805503760974358834b05660c4411288c5057a5a944a3837f0e0219640a7895b0eea0a345b3422591460894267c4cf110114563bc88f506710fe609583f90642021c330896d0b6a011c02a88c5057a0dfc0fc89470c262bac5af835a857b04ac2da804d00a22b4c0c387ef0e9e0af21adc55f08720d6c36f43f9810e25b409585b500a2013417c435ba15644da1a5c19d06e50be6330818b03b206ac30982bd06222202095c7090cce27dc0438e570862021c72b824b189a021c33383c50496395c45c83d907f20e4c17c8379025619bc347869306961d3c3718c070fde0764087831d17161454b0c434b9cae22e402a85d10e124bac60486cf12460d2c05681fd18e10d2e8cb869506960d6c5a3412b8db61b7c3a78c071812077409581fd15d501667d18df71fea396402c8ffe95a70de46044a91908e16d247ac6610caa2faa28acb7b0a2922be4a7838d115d18be4d88a908b6b092c13845298d221de4330833902260f1407484ab0a5218bc37c876c8a531fe41d591d8881713a438b859720e615f456988ef11e223d44358879112e4bf429485b5007e230c20591888fe7165c27487f29653098c5944a8588de420c3c6482b91b2235c43f90631055031e0638cae917b033416e941e8b5b52c472b86410bc63d9445e85ad1eb522f62148e568b5b129c7b185ad1bc60a6c7a382a51ea648acb3788bc8b5b18142d686390d7e) (ReplayFast.packedGroup 6 0x3a4421a8fa5086e10bc7d58fa705720b6a173cfa71f622aec98886bd27450b6e173801b085e3e9c03084371f5612640698faf020e00a401384351f4a3c6474881bd03ca01fc1038d551f5a16c412c8e4d06ea3e8c902835d245a0ddc7cf86c3194a0b6c1708f9b21563ec21bbcfaf086a3e9474882a51ef6179c1bb92792912239c5034377a97a076c3a785870e92157a1bac39312061fda173c4351f4a3c6474881bd03ca01fc1038d551f5a10dc2178fab1f5e3e9c54680d30b62018412c8e4d00860ae40b18165040617b47d1907f1f3e0a943fb93051ef61f945ba8b3b0b1a179c34b953502550ae62908fed108a1f748f142579f5a03ec0b5823f1bde4f7c29f81650aa615347d78437000a3eac2d88b02847f081c0b5806b02e62af474880fb1f5a095c11f85390356058c636845101763c6490b93c11f4a3ea421685630b363eaa11fc25700d6081c55e823f161e01ac1038a8d1f4e05cc7488abd01f6032c0b581630a4202d47d28037251e48c211fc06b040e2a3412b8fad03d605cc7488abd01f6032c02d816b000207fc62a8c6d06ce148411f8e4d00fa0ae40dd82112af60de42b0852f1f364b942d382e7107a3ec443291e509663eac7d4846b098108fe0e7823f0a5e4f2c04a42b998da14847d380fb00620ae47d480b51f4a24342369294857301f4636852103fe03ec02d8001016a3e94918884522561ebc8968c5905b2246c7d542578642095c726806b040e05cc7488abd01f605ac90f81ab0a423e9c54682b906b70efcb09840e84af1c0437e806b040e3eb40f581731d222af407d80cb00b605ac6aa804b06b6080c0ff8f190642487c0d582570a7e260212bca8d1f4e148403f8fa30172012c0dd837504ae00b41de840f225644b416f8f9f26b6106416143759f4e3e6c8849691002652321adc16b06421ac2167c0f103490b2e0b78e908577041429c830884b311bc1658c58839310bc7d3413f923e3c62071d1771bdd035e24b8fa8818f14847f640a3893a0d6a000c00101c63eac7d685b11e8e037c07282b280033eb40008fa701ae393409f8f4701be028c3b48fa88147037c6f7803104b2038c7d5849b27d203947cf80df1bde01f403080e31f56126c06080b1015a3554233846f059e4f247d28f9b078e4f8416d845f0c82031c403912710121e943dc93d5247a028c0f88ed502d6015478c810307f5031e16482db00c20aec989823b1ef6245c3cb80c703e207d478c81031da904fe03e806101c63eac24d80c103d60724418912d06ea37bc070813f1f3d072612c80e31f56126c0e48def01c23e7c16f82db1f463e6c30d886110a21ebc1bb8fa9078611ac42a877486ef038c7d580af0caa0b3c98a92a31ef50b3e233846f229a0f1c7d241c984b2038c7d5849b018200c41ba87b110c61304233846b08de3ea47d283c7229a3e6c16781c901110dd6035820701c63eac056912b0f4a48f40b58abd02e63a4407d80650a423fb415cc0b51f49096603080e31f56126c0608fb104b23e7c07280e11e8e37bc15c8fa9078611ac260912510c621841bb885106f50ae67d882591f3e03846f780e51e8e01840718fab015a0dd421388d510c6217c3d28377110e48f434382b902d62af40b985210ed5109e12c8f9f01ca3d1c0f580e11bde038c7d5849b018202c433c867d150a3e941bb8863111213042d484670ac24f821bbc0ad22561e948c59097247a148476a816b02e61daa1bacf471f6201f40718fab10621af47d7425980fa01840718fab0936030405880ad1aaa0b843608a571062218c430885f1e8e1e943d78899082644fc06f80a303ea3e8c78c8def0ed23b54018923d1f52040c213816b08ce11bc0b08c6d1f4a0d7427e824f122d04fe3618fae81af036c06b82b2814737bcb438f7a8003038c7d58fad0936000409f8fa9079a028c72680d701b637bc7cf82e105b6186c7d88f9b10c645343d2847f04b1028e7d680e31f56126c05187b10f6a1e94433861b1f3e03940708f471bde48f41ba81731d21028e7d68001027e3ea41e680a31bde038406f8f9f1e8e0b8416d8fb11f36453432a8467188e4c54a34857f1ef63a44a5f824b06ed028e05180e31f56126c06087cf1f3e03947a384771d2205cc0e28825a27248f23e7c61b10c61e5e3d28f8088ef038c7d5849b01820dd43d5886708ed0dd603580ad0f2e48f209fc0e31f56126c056813f10c621843d288510f5e0dd47cf80db01ca03847268f471bde11aca34923d1d221e5e0b58abd0a7201921bac0e31f560b7c16d8fa31f360dd472687971f4a3e042158dee8f2f52542b1877586f23c621bacf9b01c63eac6aa80d701b237bc7a380752d0e448c0b58abd1ef60dd474842598f0e3e9209fc0e31f560304260846b1c9a036c3ba8f9e8003038c7d58fad0936096472680d701b603647cf87751bde016c7a380e31f56126c060885f000244fc0b58abd1e3214e4636400180b6218c42f87a5027e0004037461b81c61dd47d5425981c63eac7d6849b018201f412c8ed500ba07d444c861a84b3038c7d58fad0936030405880af04b23d1c06f96a51bde3e7c01880710f56219c3bad0ef1f5d1da66f7803101c63eac24d959484b301f40718fab1f5a126c3b48259027d1da60718fab0182186e42f8477898211bc16ac4291f49096602d80791bdd05760c68ed481c7)))) (q (q (ReplayFast.packedGroup 6 0x154c2aa8a030a3a3e940878faf00d200144e68e5713be322c4ff41d58a3a3e94000846f274e3932062c51d1f4a07547d483c1018a142402384370aaa14fc2a98def1f5e0f947bd82550672395c19143399f52011c0348a03146a10f47858a1c86473ebc7d483391f0a3114159846d180e393212acf0b03a5075628e80c5008e000425584e5086e155429f842d0aa60d3c7d78fa704aa41e4ae9947b03aa0b9e2ef8ed50527149c7d64255886e37bc02385090a3a3e94062800109563ebc2168fa7077e0f947bd84e5069e146c28b802b1211074e02389311f59031623380c503a63d1a0eaca150d3a285a0e9c509086e14746f78fa5019600dc023842d00de3e9c3d18819004903162338509008e0fcc29f8fa502fa3b5421b842d1bde3e9c01b8025107602366248fac808f0754726808d1bde011c7d580c51e8e05ac00085bd03a608c40fd8fad1daa10b42188fa7151a3e94293835a83a706ec0628f47008e3eac2de81d51c9a02346f780310186355412a81d308623e94a20842d1f023ebc1598fa70f421e8c1df88430f5e4c440458fb108ce2cca12ac0c51e8e02346f78e9102de3b5402382831f5507560238fab018a3d1c0ea81d11d2202346f7816f05063b520eac0471f5603147a3816b0002471c0468def018a3d1c0fd8ed502de0952046c35d008f02340628f4702d600040ea822f011a011c3fb80c51e8e07ec76a808d02d637bc0b78e910a9a04e20eac08d018a3d1c0b58232811b011c0628f4702d600040e88e91052637bc0b78ed503f608dc02380c51e8e07540008d550b7e1d5c04684871f49023602380c51e8e073478c81d11d220a4c6f78fad03e216bc0b78ed503f600cc04680f100fe3e9c1df80cf093201c48bf93e914ee1eac16c84692522219c3de8fa9098a12cc33c8fb0852702347d38047018a3d1c1498ed5086a3e940e68f1903763eb42938fed05ab4a6c4224293818a3d1c0fd804702d6010c0e88e91039a3c6407881d5037602347d384990002355479684350a8a3e947d781671f5a0efc00281f105ce0dec1498f9f01aa0dda149c6cf0ebd02362178047018a3d1c046825591923a42059c2e52d8502366f784291f4a033c0628f4702d605bc76a8539061231b40148f191f5e02349e082551f5a3ea47d8856308d2525454780a2811b05ac0628f471bde05bc76a81fb0a72059c1848001083e0a4c024c7ef0565011e0238fa5085239340628f47011a3eb416a80491daa011c7d28def02de3a4428e81fd1f460dd402e80c900fa05ac6aa8faf016604e40e986cf16e90b5602382cb886a3e92059cfb115761af41d6408d808e3e941ba8049011a3b5472680c51e8e05ac0008d55086a37bc0b78e9100a60b2c11780b303763c647d680f504463ea41e388da85970bcc1d8822f15d602cc05a91e7004e03fc3ff96030705023676a816b1aaa4ddc046872f15e210d405a82cb1bdd02361af8ed502d600040628f47045e2bac2c38d5505e610d42df8def0eae05bc3ff8e91016602d491a80272c05012602482d5011a37ba16ac16b018a3d1c0fd8c6d02fa0004847408d85aa03147a380491c9a05ac1ba81fb04ae059c0008faf000a02347d48477157618a42be855929c50236235808c85ab011c16a40498a7239340628f4703f605ac02491ff1d2200e462a8f1903860dd42908fa7064656747d44323818a3d1c0fd816b18aa0584014801b11b61fbca718b7d0e5a1dec5f640498a420dd40238fa51c9a03147a3816b0e6a1cdc2138e91007211440dd8faf000a0c8c3f794e30a8e10747d380490bb656742be8fa909662aea191ce4d008e3e941ba842708a206ec74880390e6e14840628f4703f605ac1b38323057601267d780011f4e56747d488fd009237bc1a08abb08ef0bd425986d888a303147a381fb02d600041174427808e3e940b5841981f602d21fdc0c922a2022a1bac04716b23e92046c0312d061e8c3d780c901164fa40dd85af0461011e72680471bde11bc3c387a30f5e31641c888ba808f3934046801b008e3dec7d785e7039211bc01e80c51e8e0efc1f1883b10863eb47f685270a4208fe1848ed4811b3ebc11f8e4d054a3dec237808d107e52441df81c8811b11bc01e80c90f6231641c8808c847f3ebc726846f019203147a3816b00023e7c15686c3047e3c640fc8257098621843d791b118b108fe361846f019205ac11f84c304af126c7d6423f88de00f4064886310c220fc3d78c59011a06ec0e182c91d223e6c09c85b50a12178c1f340c582d608fc6f782571daa05b4748842f086a011421b8fa71f4a3eac1df849901a63ebc1ba8f1901ea106472681bf08de096462c82b9018a0fec2d887b5219a3e7c433827e8833095c76a816b02da3a4411f8def008a10d47d284371f5610bc7d383bf01a60dd478c80f50932079c1bd83fb23de0dda1fdc2571daa05ac0b68e91047e37bc02284351f4a10dc7d5842f1f4e0efc06983751e3203d47d7849903ce0a947bd9491107620fc3ed8863098208440d2437b8002529a1bbcfaf1f3e1b0c26188610fba06921bac0fd026a04ec0dd81cf0a12393415cc46f1081095e7d7816b04ae08fc6f782b906bb10dc7d542b981a631b429081ff27de10d47d38fa51f5a2a347f685b12256218c87788d509823e7c35e84691f621edc7d44257847e37bc0b58f1904ae) (q (ReplayFast.packedGroup 6 0xc646f7804711950c661d88def00463a4415c80ef1daa03c478c81ff002603b47d580c900720214023800114ca1fe403787a10f46210c3d7933f1f5212c47d38fad002a065429083091e8d0ae61308def1f5603240118e910072021402384570672232a130c435024f3eac7d28c590f621f148958047249637bc0118e910072049c28580c7024a072462c87b1107e44ac3d6846f00fa01841ef83bf1fda1e341f187850e3a098431883192261031e0118e9101de03c476a8f19031a4fbc63680c71f4d049e62c87b10f8a032401c82b90026049a1efc49907c10d3e1a781c90d763eac0118e91007212641ef8fa507c311bc1fd43df886a0d3e35d8fab00463a4401c80471bde492c7d2923d026e1e843d5846b10ce3ea41ba84291f4e3eb40648499098a011c46a8c491e8e3b541848103069d0ef60118e91008e148429c95ed1da90ec66f78f7b008e0f7c7cf43ad88fe000454b43758a42011c000807d085210d42188fa71bde31047d58faf019e48f424c87a11086103c20a801315760dd42598ed51f5a06547a383ad0db106560118e91038a16c40ca43ad86860b642098fa286eb011c8c68367a1260d76a3b8fac86b7008c7488f19038637bc0788047247a1e843ed81a506a707c47d6434f8192008c7488f19038603c401c80470b5e3cb46f788cb00de0ce63d187c3071a0492165c77d272500960df83391f4e008c74880cb069e1e843d388430fd600940dd81c5235a3932012c4ab008e00042188fa506a613947d796411f621b5436f82cb1f3e246c12c802486a7011c2d786df043d0d3e01191231d210ce621b8def0196008c74880331e32011c03787a500463a443ef91e28597011c17a83011f3e3e8c12cc0d1236d0786290852702ba31b476a415d8a4e0572071c9930565035eacc9185195100961008fa28047008c2a6802500a3156c09c4025804616bc02381bb00a2393402581d1039e3d1c78c81e501ae3e940718fab01a6087c3f487a52b3237bc21780251f4e3b5424c81e081c7035c7d280511c9a07447a381cf1e32079401181bb0b5e011c21b8def006e032ca3040d780a2393424180511c9a07447a381cf1e3207940dd80230b5e011c7d580d3043e1fa43d2843501c50256233847f01ae1302028c023037616bc0288def012a3d1c0cac0c3008e48f43d38fad0fd639d204ac0510376008c0e58f19012a3b542a2817c812b02546f780470f4248f204ac7db2661014616580510192030c0df8faa80a306ec01185af012a3b540288437085e3eac7d3849904b101460dd85af008e37bc9258fab0b7a3d1c0288958812b008c0dd85af008e3eb40128def24963eac2de8f4703d62092028c7e90f4a48f2012c54d02ad008e0238023032a3e94028802503760254233847d1c9a00f4173c137037f10dc6f74137a47a030c92440959f5e008c02884ab0002139404a8e4d004a06ec0ca8fa5008e10b47d383bf086e37bc91e88cb0f42210c9888fb10daa3e7c16982c91ef6061c7cd40958046532c028402580a2008c000802508fa0252012c025026e37bc03d8138826f3934035802300a212ac0ca8025000204dc013801b01fa3c6452c8139037e13941a78270837f011c91e87a30f5e030c0ca8fa5007a119c04581bf03263d1a09bc025294a2962028c1951f4a00947d482e701f6055c6f781831f5e0d4c09b804b00a20ce47264353832a3e9401282e702ae37bc01b8fa9008e06ec1a98e4d247a030c236924886a70b9c07d8183004a216a173ced505ce3ea219ccf7b0bce50b2173c1951f4a008c0238437085a37bc7d3849f223a008c21682931f4d07566f7804700e50656218802282ff034c023835282af03ec022817f0275008e7d58023032606540c18f471bde3b540ab8fa708523e947d680472b321eac43387a70fd6034c2d8849b12b223740dd81d482af008c0c98f4703063b540ca8def02ae3eaa0e9c8cb071201b2029cdef008e47c2011cfab004a011c0118f4700a637bc2178fa702724f7c0dd80fb1daa074c7d641e181a6011c4ac82590fda3934433837b0981074e06985b118921f9c4ac405383a6014a0eac00108ce11bc04a8e4c83a7011c0e98fa52b321e9c3f58f4701a606ec9258e4d039e3c640f2821f0b623eb20e9cf4703a6106476a41d388523e9c21a8def02af0a4c28c4053804a04e2011cfab004a011c0ab8fa500a610d42148def1f4e074c09b90871f5a03b476a8527004651da0e9cdef1f4e011c0e88e4d247a1e8420c808d811a3b520abc02502ae37bc2178fa71f5e0efc24c813903760744726803d08de31641fd83230f621e3441f81e082af08cc02381bb03a2492c72640c5a7524b8a012c0c51f5614240238d550a3a145c28d8fa50aaa14fc2a981d508ce00946f7842f1f4e3ebc0ab83230f1a2aec12a81d30d9e0ab20e9c509018a3eac28b851d1f4a14fc0ea8467004a37bc217851b1f5e3e9c2aa83230f1a011c2a9815704aa19a47f690b90ef20b9c0e94323877e2114895881910c652447bd82a51f3e03543618a5484ab09545158a2c82af19ac0ab954a84ab18cc51b4025808e355406780372b321e8c3d5881910ce00941f083e71f4e0ef41e08fa91f5e4f0405185e71f623dec937861d128107560ea80470aaa14fc2e389ee83ab03147d580470aaa154c0ea8a030e261cfc46c881b008e) (ReplayFast.packedGroup 6 0x2fa2021cc5517aa15ca012c79300474c64180924c802748347c04009815e0bd4ae8400180463a440218def006600240098f47004a3ea40418047000210b42148fab1f5e3e94067959901ae11a41e0942f0f421eac2f3883910ce3dec836949504fe028c3208f9f1f624a6425a83431f5a3e8c2ca80b2808710bc004c009086e37bc0118e910066014c0128fa91f4e011cae4400980a63e9c0128fa900463a440238fab121a21343d58009264a37ba004c0430376002472680531f4e3eac21a81951f5d010e02980431f4e004c7a380251f52008c748804700fa3eac03790891bde00cc067934680df004c7a3804303f600042d7908d00fa3eac0128fa91f4e127c0378dee80fb004c7a385bd00263d1c02181fb00020624118406f80263d1c0128fa900463a440238033019e035c0378fa50f56219c260846708d638bc726405380a614840098f470086008c00083090312041c08285cc80a714840098f47008607ec0128fa900463a4402381bb00a637bc0198189018e020478c807d0b7a3eb47d581f10ac6033c48e407d80263d1c000823680a714840098f47008607ec0128d55030a059c63685ed1e323cb42ac95f9004a3ea40238fad1f5e158c0028a1c80873e9c76a82931daa00947d48fa7121a008c74880ef008e0d9c4244015807e48c4424884d21261eac04e8bf680273eb40098fab0b6200947d48047002a3e9c0218fa501ae10bc6f74015802a010c7d24015804a3ea41e18fad00263eac2d880d30942011c23480d7098237bc431807d22560052021c013008639347d68fab0b62034c0f58047000210d402987e910c601fc10f40139f5a07ac0128fa900463a4402384311f4a00fc0098437085a37bc7d380cb00de1e941a54013802606fa03ec5211f5a008c0f0852702ba01f2009c09f00463a442188fa5007e00947d48fad0942011c03787a1085a3e9c93e8c491daa02240098faf1f3e054455d4013804a3ea40ff89750025022600082df05c23e8c8f28fb080ff06ec04a917c8093234c534880a8087008c74881c5001100960118e9100863d1c0248e4d038a002421680491c9a010c7a380231d22071400480891f4a00fc023802508ce0b9a024c04908fa3eac0218f471f5a16c424d807f1f4e034c23384c1085e05fc6f7407f809211f47d580891f4a12640218f4701a6119c0118e91008e3eb403f81eb0b62087c26081bd10c605fc78c912b1bde07847f6404980863d1c0248fab01a6008c74880471f5a07ac2d8947f00ff02247d280470fd21e94acc8def03921f9c09f804701123e943f487a52b3237bc8958fad00863d1c0118fed03c20574624807d85b63b52024c0431e8e10b4012404380463a440448fa5007e00046aa807d1c9a010c255847d0b7a10b42728fa7086e3ebc02480b9011a3ec403f9640811b11f425586d10d9a1a544b495db08bd01fe6f780472b65012602184ab085a3e9c0448fa500463a440238001120a1b647d68a8d1e323b5429380f1011a51da021c0891f4a011c0008fab024e010c6f7805b019e56643d087db018e01fc7d384b1079a012405f894703c607f47d68f191f46126c89f82ed05ca3ec432a910c809300040238fab024e010c03f8fa709624f040718ed501123e946f795990f4a02e47d58def019e016c00080491f4607cc15982570ff25a447cd40e3831207ec0b380e30db101fe02380891f4a010c6f795990f56219c3d088430f4a033c02d812700fa39343c6819b1daa0c2404081fb00363c6403f83530932000489682d9017e12cc7d8867905c229547cf84672609066e09380c7008e02247d280431bde56643d087c906b9031e0118e9101da03bc11f404380fa39340448fa50002010c2178fa71f5e0efc24c819b0646031c2088abb09660d0c0e18fa30f9207547cf80d527a61fdc78c81bb03de0dda0eac047000211dc1ae8ed483870efc0118e91007e20ec42f949107c63dec31882a514aa03547cf419b80fa3934021837a832b00040218fa51fda529c191412781123e94023813f0f4256640938dee827f14840448fa510861f247f68fa7077a3eb2093c52100fa39340448fa5008610bc7d38faf1fda0dec191407d81123e940118e9100fa1484093819b027e3e9c21b8fab001203242378fed093206ec0e1912b1e32218c99785aa827f10bc093c07d010a02247d280471bde030c0938fad077a424c3d3916c824f37bc29080891f4a008c0238fa708ae1e844218a8d246101f60118e9100fa3c640e18009086e0d6a03ec0891f4a008c748804701023b540778fad00fa10b47d38a8d024d01f60408ed51f5a07d40118e9101de017403e80891f4a00fc02380011f56032409f849b1f4e12c44a3842f05b243b40ea413f8932049ea3b8527011b1f4c42692308113008c7488047075a39341ba84291f4e10c47d58009019207140e18f471e3210d46f784570f420234040c1030611015647283828027008c74881fb03fe04fc7a3400984c20acc1308def024e004c02a80231d220ae40778ed5001203b41a78fab019200e40238001026e48f423587a51f5223f41258fad1f36126c0ca8f4708ee29ec7d88fa303ee0202009c34f010a00047bd801314ca0b4c7cf82ef0625004e18c80231d220ae40788f1901de3b5400981271f56032401c80890f6244ac215807b1f4e31b429080148633))) (q (ReplayFast.packedGroup 6 0x8745fa82770c6618dc6188b9b187508760488ac70e1e082c12d83dd27760f4c86988d92a66227443585dd065a2bd45cd8b388417003c0488ac5154e04b404895ff001e2b8c55b83970882164c9a88adc82630e1c5d6412d825a02440078a9e825b096ca95831d0c6609dc29f8b8a81f31a845c181b311fe0152048c0f90122586207cd5ff01f214fc09886370c6603e457a812d063904c604880f92982162c39c838d129e51441c9820b043a0dfc38183210d52003c0988372843b03e41c68aa72982068c5a789d72c35082e048838d01f253044a7902081f30244b0c80f907220e345538389169e08745c540f984160e240028091071a2a9c1c88a4716822cbc07c83f106ce541419084048417082c26b8637001e0e341b3cb8b04ee2dc2105c25b1736003c1c6831d0c664ed446c889d16e229e45c54091871a024403486370a522bd2048d5ff20de1d04470889711be1e643ac839107120fc449e89390c8202445b88277165e1c2c2c58be715ea1f844ea94bb14fa5874170934f0416086416887bf22821a32048c74111be1e64007872f0fa20e9ca9d956715ea0b040d7836709720fa40488c8d17150d9e5d586c48123163433296490926024427c435d99f233bc3608cfe86b719dc3f943539c7e3a147af8f611c863c545928f5c869f2a0c64143439eb23d8c2f38f3c867f3f8c7fa83b71eb50ce62e984fe86471d3c423431999e21d5a177cbd503121c12046c9af011a297c08f8a4485cf0e0c13dc27b07010b962cb95630cee249447784bd113a120420541118fde1dc2006c00d02210b6ead3806e822301bcad3857d002f18c461a400d802e0954037811f05b6043c29f81170222003408dc9e70c6e2eda006c53f0236003451d863518e5003608d806f001a18d42f5400d8a7e046c037831704aa045c002815b19320dcc002895f0a9a324439f853d11ae322440f800d067e10a43048eec823701bc31b898a822f046c31b811713cd046e08d8bb7029231ca08dc6330c6a2edc08bc14914750446087825500de047c16d8005022e27cc172801707da3b0a00bc25500de047c16d811b0222045c087816d0a9a07844f98207000a0b9429f815b04aa0b9c00680170c6618d45db8c911476322439f930125d9005e00282e50b1609544a683ed1b8a3bac03b842f086e252c7768eef047601841df8499002d0b9e103843507da3712172c58b0b710b6e524957918bd095612a8a31145218dc2be42d9839604e215cc21507ba26b210ac21513d90a4e28b894084ff4adc3d44261a37613ca125c24b039a257212cc8710ddd014e333877d29ee014c9c940b78d1e02da125c1f9049508fe0b78dd8826f00c409b422d83d2096202cc64100b1083e10789208193032499f422b86d631ba008c0dd002106260828188840b07b4a1d41d78cc20f120c9c58508f505e60eb8a6c827b17141ee90fc826b1a94376843e81f300148a540518a92014447340b78e4a1df4b1586612599024e1f593a480ff1d3c20040518efa0fd4abe84d300fd011633b863526950096a7286c680471dec01180b7004a573c12d40258ab229c402280230e5623a40129414808b008cac786ad0ef622342bd94bf008a014478585750402024c26f8a40812758dca52939c80a3156c011805101f22902028c023008a173c39580930d3604e2022c57b297e008cac7813d016a05e40c98093026a04e4022870b09ee014460c419382f21dec01180b70e56290402886f50e0613446434179827a15ec7858575036604e209ec57b0046563c356877b016e22349dc8193259204f42ba857104021bd4336413d8046064c96480f98ef602dc39580510dea1c0c23c8c8680a3008cac786ad0ef602dc446867b040208ac95c813c804715642ad822d2592014407c872f0046137a028c17900a208b4964857b040a0bfc26f95ff035a076a102c22d00a215ec11f85450086081410081db2bfd081610281ad2bfd08fe0bc822d259205441b9822d0ece4b220bcc77b0ee60ea43bd877326321bec33d822d047e4b22028c1790a9a014209ed5d30d12154409e41798e4e08b4964802302f22cec26f4179845a4b24011877b0ee205e411fc20109bd05e637a822d25924c6425780230af615d40bc8c530c9e479a0bcc179194e138a117c00500de08bc11f857c84af030c9969160847f047c12a422f800a317a116c23f045a493437d867b03f2156c0d9822e847f08fc116c22d2bfd08fe0fe823f04ae0d0a11fc1fd07524c6437d867b017e156c11f4257896653342ad822e849707344b7423f83662572114c8ed148d07c612d8ba283df229444841e18aa62e8a059c0b3158507568d18658839327ec04041c3936227d20dfc5550c5d066e1c68387138506560ca84a1095240ea0cad039094641120c4c34502c90616add89ce830727ac1c389cc82ff31ac2fc415d80163a947478e9f174e3a72057c0af0f02192caff413f804e147a093cabb12e1038e2978ae081af060c20c40c78eae1bdc1be40b396522f3a057c0af08a62a62057c6690afe1d5c2bf86f50ae1028e477860311e1027e2cb899e813b395c043409597ae18c45e7408d8232045c58d4089a1d20772041c4eb1055012e02580fd039e04d2040c9b1139501fe97082a50cce50c485c83d1045101f6388876f0c2901beaf7840280a710a4669404793a6) (q (ReplayFast.packedGroup 6 0x1ba43ef4155885a3fac6cf818f227a40a40b181ab02aa31b40c4830902ca3cc47b58331069a0d447db91e90ff63aa47ed933721563e4438282d32116399c242857482ab10b47f58d9f0a6a14ec13f8fdb05920b147338f91009a055213fc18f085a367c855830d02be4ce20e2c961027106ae216853f031e44f48148d9f18da062418481651e623dac198834d06a23edc8f487fb1d523f6c28b954482c7063c89e842d1b3e00ac00f81ab0dae14fc0c4816302ca02e41a885d902861acc34b83f6835710b40d585350a7607147ed90ab086213fa0e2c01f1b3e0b241628e671f22120c19c92128357007c0c78c6d06123cc47b591e902763aa20cac1fb121502960c08043094a12a40ca81ab014a1294254842d2026063c1418f7107ca07140e9c3730a9205920e2c4a9094a10b4809818f05063dc47f783e500d60d341a2835127a2071473683e1055d071625484a500720b4c7578f9705264cda052c4a9094a010c0c08195071212540529013038a1aec82382831ee2074c75794cb1cda0a8c06b8f972066252400283e683a747cc79a81ff125907160c080a5008612a42529013031e03a4050849516ea447c3fc81c505463dc47ef8f9707ca00d49088160832b10b40ca41ab885a369a0b4c6fb0e621ccc9869539005600a416180b902d1060602184a5095206042168f068303010c2508f010086129405283e3029e3b8a052c42d008501b6442933680870e2425084a5093612a405080a7092a010c7778f091e223c0c0368e79014a06ac01b84291dfd02960cb83cd1a2e4f0421485370a6614fc052892312823b4442d813b1c76007416682d31dc23b9432a9602814b345c9e4865112c6564c07e8941299e57640d988d080db126c2548f11094a3c0c2508f091e1e345c05080a7092a00cc03680a51d8e06740d583cd278210a489b8549279219444b195930afe060447385f1073a227a0c0d5d9001a00749e983ee814b3c247878d1702e6074c9e091370a92152c3288069039101b6019810f093612a478884a51e061284784806b0142029405381811d8e0d3caf1806c83a718043108ed9224643fc1e84181806606040d5c6010c423b648ac83d0830306749e0854906420dca021c4a50936028424a83e9008640345f7818f0356074c2798c6d20563ccc0c08331069a0f4c7dc87fb1fb9060663681811e65074e5f7818f0936129424a854906e63684198834d06920d141e98fb915823f740e993c884fb00dc90741d380d610e423f80131cd106ae0c78da100d618040d5853503a63ee413e8331068a550c2ec839505223e4a13ecda103a60e9c4b194b31581074e0c7806b075a10e41e3949305cd06ae6d08c6d12c606ac7dc834d0c3e0bba0d5c27318da3ccc85381818302257c75591f31ed9010e1f484a10936028405385390852010c80a9003079a4f0401b96a90c02000403887a1221609f4889823d1fa2389c7c44043885214e4250849b0142029c24a818f0356180430e86170c42010c6d490351f820bbc01b833122d5010e24a849b094206ac20d86210c2e18743008539031e31b427984290142029c1c28c472b8e54e42b0857f0c5a010c37a810700c60c2413f82811eee074c99b8eb3123e3ce2140c0b90662180414088012216223c3d083c5077a389c1f9427f9f8e3ed47a68f1d000a247c74a93371efa179c13f83bc870b19541c243f386620fcc7978f21006e45649e743f3815a0cc418983f31f963f54a368fd887e74f3c3fe910b105a1e848f58fe92512409a1c2c539031e13cc636818907090fa625084a5093612a424a8db1203e25f4820818f035614e41e68c6d03120fa479d95390c323d5c0c0895f1d6a47cc7bc43e98df61bfc5ea834d0c4d0f9e0c7933903010f9625281950952006c07d81bf1d5e00e473643e387c63b7c32a8e27029a3b3c1698e3887c70b241628e391d9e0f8602681be807305cc01c43dfa1563d447b58f5505924f2423e8e4487a752a432a869723950f4613e9113047a3b847138ed0835714e40c793c1084a36a4014926303550f1635d86010d1e01a431e43bd80e2482c01b8f8e83a731b424d80a10a2a36bc7e38f992782258c300861d05de0cc41ca41c5a23210b47df4039838a00e40f581d28763040c0ff818f061a31b429c8d74875b0d341d3c18f18a90e468108609201d0e0610d804686f703e4aff85af22d10dde17890590c8d0dd64978609093237721b3c393067901563338c370366021c5c185d102fe09b402a42fd9bae0dca10ec36505fa0d8a105c0050e8106fe23e92de825b046404040f9837e03e4105800f01222b144ce8ac681f306fc0968aff01222b3446b88752bfe162c10581bf04b6024407c8ab51596275c29e92ed0346081c86089c2841704b40df8091159106fe09681bf0dca06fcaff825b041603e45538555043a0e1c58f421d8a7a0e1c10d8080837f2a9c10e906111ae21d4aff825b0416024407c81bf25da2f6a10ec12d01222d92105c12d001e02441058a9f0c6e08741ee83870f362d3a10ec25b0122011c572906111ae418c10e8aef0a522bb210ecab90ad22b92105c387001e0d9a096c091041604b429f821d070e09dc550421d841604b429f825b06ea08745cd86371fe10dd69dd83dd1715087629f820b2bfe02445748abf07ba43849a88afa825b14fc105812d04b6) (ReplayFast.packedGroup 6 0x2a9c12d826d04822dc2136c6350639090623883d91cad08ae01f80530e1a1cac0ea873f11ae207c46c886b0e5e096c396822b0a1a143caf383d902422fe41c3838d06562b1412092e910ae2b32120c38712ae215c5da422b875e097427482f9065e18d4285959b070e11c45ec41d5807e1cbc02980f904b61cb40ea8241045613a41368209114109b639684e90f150906397825b15ea08245bb8b370e4e53ea115c0530e5e03e401f81d5070e1cbc39684cb0e5e096c435850f024208ac2948c2484571cbc12d8209181e1c9c53741d58e5e096c12084eb0e5e096c396870d0e7e2364435887f0a1a53440c281d50cc22bd20eac72d0df20e1c57a8b690d2207520c2cbdf17f6163c3649056807f1cbc02980f90e5a1c340c284eb007e1cfc46c88e110d621fc44b850d07b25344275825b0cca08aa01fc0530e5e00fc12d824184122bd20c2c72f04b604344d0403f8e5e014c12d8665021a03e4396870d154e1cfc46c88e110d621fc44b803f2b8214341ec818504571e2c4e08986830b1cbc02980f915f100fe38680530e7e2364435872f04b6043401f83d92906268201fcaa70e5e014c12d810d08ce190407c872d0e1a2fe439d88d910d621fc0bf92fd213200fc4d0876120ae12ec429417f969e05e61c38aa482bb44c4434832d0a1d043637d92c6812f20d484c40538e462e8a005d4d708aa002a028c26d0b59006e2a4801a8043231436c401b8cce0d44b06830f2a121ce461b85e30d76014c14a802100a21574115815d12e63afc2ff8429086a10c49c6809727922fbc00d810d07ee2df4462816702f240fc8168e091f7a32c417e8f948037006c60841798c7e22ac43181791bca235470241798c7e223c3d59609222e482c724415d86a2199c028822b00421df439c85e30d760a8c15287490df250c42148dfb2022582472e4097a086381cb048e6a8043199ca848351061e58340298295062230dc04b80210bfe430c46285d502190086333877d06a2025cb068053186e0a8c3a4909b0df61be4a18815d00a215742188021046623140c3879f104645920aec1fd0481025e04b801bac1a014c61b855d240a006ca9783f08037157402885532c1a0d443338b7d048208043e6810d0052006c333950906a21df438482a30e921bec37c9199286204e40c3817910464b3a086c77d0cce25cc2ff843122c9025e1a88c37012e0a8c4b983f0812f199ca84877d0e921be40bf855310de1df43a486f928620f641a88ebf054a0974333817f0dfa1bec6089509061e5834029829506220c0c61b855d00a210c404b8021271a19bc1a78c4d027210240868c6d1c7e0ed4000835302ba0a340b983910c122cc2086c10d1b8a068c0c2893113b221b44f14351986e0d441c2ce5707e10d46333877d22850d3e0db887a836b082c0da42f991622ff203ec0d509360552022c6770c621714198820b00fa543c0229141147e237c17c88a70f3244eca2d95e9093203540e94345903e53ac85e43398b1e2d2a115cc0701b62a5c2ff42098ba250c421881d6827f04fc41395fe827f04fcaff828f04123d5a09fd5ff07460e940d98adf089a41ec09f801d192e08ac09d41b98b3e57ec2bc81b920a90c365b98387180901264978048860b24bc65242fd925e217217dc92f0f210bbe49787ba85cf24bc20942cd925e5ab2161c92f10610a4e49796c2815324bc0544291925e29da140c92f22fd09fe4978e8a84fb24bc911427b925e136a094c92f025108c6497936483a724bc9af41bd925e46420d5c92f0f11064e49787c0830324bc3dc4169925e22620b1c92f2259055649787be829b24bc87b41078b9e1c2439988c7051e1aaa081c1bd14d5038e614830517e902be9c9874d124102b61008c10814b174472b919f27c1028605084a909364102050d03d093a4112021c53517a900ae01582cd05a63592015cd410592350a009c38900860604052814f0942129424a8155085a00ac0098d691aea02bc16283e11a95004e2528495094205542168163020e0d140c7802b00261944050810315820c3463680ad01c5041e2528495094205542168163031e00ac00986510142074c081c01b020a041c0df80af0e0902860c7874506a20dca009c4a5092a12840aa842d02c6063c00986fb06a214ec1d38b8702c9004e252849509420554216816300560534057818f00260eb41a6896305de09ec5604013892a12942508155085a058c015814d015e063c009862b01421b4408182ef158204141868bd307ed040e1a48dd70d2e0fdc18640a1831e1acc35780b926e20bf41864013894a12542508155085a058c015814d161a4c2c0508963074e0cc40b4810300263f220b4ce5304fa3992081c495094a12840aa896303fe040c9e4846707aa1bfc216816300560534057930b031e028401882d305923dfc7eb894125123a643d1803902d21ebc1ef808b01ce06ec1184169894a12542508155085a564c9e486ff005605340c980af99c235a41648d74805710b485582fb0caa0b0c852802b08ca453405781692951058e7f181630caa389c0a68c3d1f0d05a60b4862a82c73f8c7e7943f058a0f847c3415582aa10b48054155831e10b47f58155003603b40828107020603ec7988ea902c60d4429d895f23e63daa0b1cd9f0e0a42ac7ed82c91cce037424191ab23ca40c40dd9029246e))))) (q (q (q (ReplayFast.packedGroup 6 0x1484319815f1b6a300435b84b5096636bc24a8da51b5a0f0c0c3884510a2111423580b319c9061e4868da482bf1c2c00b8027004a057c57a867716c60e34577415f8c661c4470e86330e16005c0af88d90369057e44e86331b1a02cc6728af529be00ec31982a9199e030c03887a30f5e578c04540b38de61d4410b4025804e1c2c00b80690d5e36d418180b3253a1c2c00b8709004a263c64c40258e16005c034825b0416237c3cc80f302be009457a415f93520e3c3ca40b38e16005c94e867f0ce22632013c0b3004e0c3c4968241290d009e059815f01c2009c379874b0e0e1d4418782a90a7236346c280010c1215f403486951102061648d86588167057c01387090552061405992c5029f151407c40b3804e057c1548185054a02ec383857d0d761c243838d450002363402f86090c0e36146c7814f1b1202cc13c85391a1a0cdc6c087ef1b160b0c69841858de21bdc5d0415f804e1bc437b87070a9606142be81c9030e0974158920703aa35846678035041202ec0af8d1b06d205c43f78d3a8413333c18786f5125a12546d982411b4a4b4c30883491b6a365c0a782e903ee0b346d741d58a96009c38381850afa07240c3825d0562481c18781d5197e00d4104822b125a090646084b5171908ae37886f70176057c1b48d070fde05c469642098a421bd46ac962f029e357406788291ab612cc493892c83ab152c0138707030a15f40e4818704ba0ac490386090c0e07540af8349125a07c401a85391b4e364c6d1814f05d207dc1498da083e3332425a8cd083ab1c1c0c2857d0c0e009c2a581c9030e0974158920706621aec29086f10dee0da4a4381d519a232dc0a784b51996333449687ef040232ec65c88d52d4e4f5a0eac0270dee1bc42a58707030a15f40e4818704ba0ac490383690d76075468e814f096a345c68c87ef2d0e340c3d5886711a9075601386f70de2152c38381850afa07240c3825d0562481c1b4830f0e961d440b881d50db634f40fe88c083ab009c37b86f10a961c1c0c2857d0392061c12e82b1240e0da418884b50a5d061e37886f70322061c90382a3197a34fc30486071a96354425a892d02be34141b4817103fa34aa0c3c7530e121d2c38587510562330c0008b0b0c124cdc6c2963b0631061601387070a961bcc3a881850322075400280690daa0dcc32d82b1030e57fa0eac70b06221c1c3a987090e961d445c68191000a01a41b9869505622c2c99b95ff030e056406341919a9e0a8c6c641858a96009c12e82b1240e00146b083310a42061436a8db505d65174400884d085a4cf46d24185999e1c2c00b8b8d1b5e19bc067920b0f42442ca4e90692c31056e3838ba2804f152c14e829f05e21d4c37b874b0e0e1c2c3a88cc302b60a5400e802702760c64aff81851a1a05bc0e4801706ed06163a9816118aa254c05d846082b70a7414f870719860a5c6a280351b1a0c442908287000a15f40ad815f0a7236143028d8f029e190c6c486d31b0d056e3838d8d000a07243a986f70e961c2c3a892d11a1a05bc0b883191a6204e40fe81cb223e2204601414782321e0a011c77f010d006613783ae802f57fc011825b002e006407c820d2589014e19391be802f008c12d80530cc6005c086c0290f99005e00b802304b6051c086824d00a61c242e8826f030a198c50788e5121e248c38292ef09ce1d3c1338a7502b6395c1ec8c510e7d06165c188e51289051e011801901f20ebc962413d81f21b9c39f410d8046096c0d78053011f198c3e640538046006401fc0f92589008e5c58583134200fc029808f0cca0c843268019000a13ac553958b004656b2047c019000a2e2c962809104ee2a7a029c03f2a760b04ab381af0642005c38483af1232395a023c14717bd00fe1f880198a8a1a2c12d80192bfe30fc5c5803f15ea18dc0bf8c7d001e52e409e403fabfe1a2c12d8c3f2589008e04786a68033005c00c877b11f2096a00ccc372bfe1f441ff40178032011c378810d00a6006400b803f008e2e2c395872d004604f69628b7118fa2d3a011cc752bdd005e02380190de22ebc09e92c50032005c37885cb2bfd005e09e801717160064011872f0e561cb43868185258a1cfc46c886b03aa18dc2f3819083ab098c70e8e1915b62adc2f282aa830b0cbc9628c67063904f602380190de2043633191e72bfd005e3918019008e005c33186f123ce29c200bc047002e19843488067003100fe01f8046802f1c8c3978bbf1716006401187230e5a1364395857d008e1c343788baf062e2f84ad380170279011e391872f03e100fe00c86f1175d006601f856b070e014c01f870d0e7e238444b88d910fe1cbc2b5804701f2096c395872d16aa2d6c5ae820915ea18d40c28b43021a2d5c2c790570ec2493c21d84b91496163400c418591be1e6425e905b154100fe397805301f21cac386803f03aa1aec39f88df0f3208ac0c295ef154e2cdc5a48a7d060e2aa20c2c0530e5e03e411594d100a61cbc07c803f04561c3439f88d910fe21ac396824129060e1c0c2424180a61cbc07c822b071e1cb41208c690e4e29fa120c0530e5e03e4115838f03aa1c3439f803f04821aeca6189a1051a09b43938a6084db235c40f831725d209b2146c72b0e4e27ca136c38710ad09061c38bde84571c34395805303aa1cfc01f872f0456) (ReplayFast.packedGroup 6 0x38607a81ed01c6482a05ec0250e0e1c2c2af80831a0608f43a9874b039e335c7c087a1221613342e08d3301d2137493340b38ea633a40ed816f18da340a053c12b0042002403280250ea605c40b980a703b631b467340a782560084004806502e2032c0dd82a900760a8c01287070e161d44ad780831a0a157c90587a10f461f6c3d780a701fa073c05a8cd5047234442f38c59285a345c68a95d3016325445f840a783761d4c38589611a0203b40f281a481071d4c3858c6d190100ee01287530e961c2c3a88d3b199e00ec0b98d1b0d2631b40414065855200940408065032234ec667838f02be16bc01a9463091a346c0f28c6d1a51019638381c9004f0014903400980421c1c09580250e121c2c6c68d310012078c0328cc30196009c0e49177002e00143d395ff0fd606ec1bd821f12ce284ca8f8a2e804f330c69887530e961c2c3a8802702e607fc18c808381f60712032c7071b1a009438486f30de21c2c14f82a5000235142178d850c1218ac2be82f900ca005c5148a091466179c6e540658ea61c24383857d05f20014aff8a95086a34346c181490bce2f2a004c7070256363401080250012020c03280e1053e0004053857d016602c2053c025025600846c680090106019438486f30e961d44002806902ce31ec68691b9029e045a041c12b0e121d2c38381c904aa01a41878311134d00260108707025634c46c680250012330c03280cb039245d400287a702ce57fc3f58d0d037626c451c400980121bcc378829f155a46e2032cd310ea61d2c3a88cc3004e05cc032831880431bcc37880e50042029c05880830c02107c6c2862b14a20a5c14f84af096635146618d8912ca361a041c0e5004204ac38380a71b1a020c03480b1092a02f42be80b300020a5c14f8d451986044430982371b1216bcb4380cf230a0612088c0250ea61c243a587070e161d44006831904d60b640be813919be348c68681bb03da03d47c080e38f421f6c0d240b38c12181c6c284b51b1d02c605980be814f00943a986f10dee1d2c37a80bb03fa07ec0fc811106c6362c2b995ff044e036a041c6f30ea231ec383812b0042363407280250ea61c24378874b0e1602fc0a7897b016204f400682551b16362418c826b05b205f409c95af19be348c68681bb01ea045c1118d87089e2fb4568858908de360a010c0e502561bcc3a587070ea20a741b981870042020c63d81508043039437886f715d641d401081fd06d1020e095829d030e1bcc378822701060024315841f0f25020e095829d0e0e0dcc01286f112fe1c1c071857d02560a740c382270b5e0dcc19882a90546020c2de81d5036a029c65f86090c0e07c4668892d20f906d669f86090c0e352c0da8d50814f033cb4387a10f56442c43380a683ab357430486071b4236c40dac2f5096a1ae2053c185092a029c24e892d20fa51746b141858e0e15f438484c50d7618c416d40838322333c04180350d7624b41878613092a36bc06784ac81c704ac14e81870e0e0dcc19882a9040e009418187090e16005c002820b0322358466788d911c6227441b815f0b5e089c0c2911f1b5e36cc0ea849b019e44d417482eb072a119c1dd84730c02038c5e38c28830f1c1c1b980e50de21bdc922926506d10616379875118f60094095815f01ca1d2c0a8c1510f25057e38383fc82a3053c18940b1817602c405e86f30ea205440c2414f817602c4267413d8de61bc437b86f508b2150a095c55b0e0e04ac5d180250e16005c37a88af257257fa095c70902b600fc1b58d8a81b71c24383844b01f204aa013c0271a1900ee0b882a9199d0096012813d0076056c5cd825a80772dd401286010a421bcc0a780090626038406d8421260e0a7414b8d891986337c6a28d8500760d02004c6f30de202f4004414f96ea1bcc37880e902a22bf4189413dabba0092059c6f705e62652041c7070d5e328c6da4027998605c469840258e0e2e8c01380b3027a00942a28af501f2082c46f8799030e358418195730d960bac10480f8804b009c01280b3027a1c2c00b83030e121bcc3a886f51936316c64c81b511be1e642a28c8f010629f464292c7188504f63848027000a053c53140b38de61c2c00b8027004a1d4463d8aab0e121c1c059815f0c6a046c0028a0b20b204f432c962f0962085c6b180010d0e1a1415182a91a7e32fc01a822b059a10b46ae422b83c60e6c05f83db1aad085e0138607042e08aa09ec709004e1c2c00b87071416001463186f30ea231ec3a986b7096649cc2a28c891922020c09e422b8e1257bc6c78db105460aa46a88cd1071a0b8a10bc6f30e16005c013875118f62aac0029059180210b4b17415f81661bcc3858017004e00943a88c7b1556057c47d8db5030e35843088da5085a36bc385801711f636d417587090e22363439e88d7042e08ac0c8860d0e121c2c11e82410cee2e4c62e8bf3055213b42778ccf019e09f2120c7090e162e5c63082a917e6333c27684ef019e00d4148422b97a219dc5e642179b5e082619881d59b1a0644154945d199e442c01a87a12d05061e14e8d8c82bf1c243858017004e02cc38886f30ea2009463d86410a420c0c5a88dad0cb212543378c01096a36bc6d283c3030e1cec42288d911be21444358799089241b4a4187f481671bcc3858017004e00943a88c7b0c82)) (q (ReplayFast.packedGroup 6 0x7e01d8ccf003a1c1c38480091982004466586c3003e327201dc0b10076004406380cf0c4236bc6da80db1a9e0a646c640db806a1b0417082d12205033e0048011018e577c14480b1007618043848daf1b4a294421c84990cde0f6485692911a9e00d494387a10f46210c3f8941d1b5a56c406e8d6b038246549d08268818f00ec66740b1807600246be403b8162002401d82991add02c60588009007633040088d790c02350cb4387a9051e0ad444580c68163002401d8cc1002235e406786010d7a35fc3108d750872126406d82992522350cb4380350f464a4c3d787f11aee56c466e80dd0162474206ec6552149036e0048d6f00771804008803b15ea1afc3618db10c4200446d084390012577c041803524164a4c3d18da90f5e56c467195e323a5031e31e8639017b03e42ad83ec8107353414c8d8880770044665802f8d862bd200fcad719790076379870b0ea2005c00280690ada45c2008c42d01c6020c00e8601005e10c401d80090de61bc437b86f5002242949fa89e10a86007c063828f0179031e0718083003a00bc004855b056a0a3c90340bd8e0e036c15a854b06e5007e0048ccd1b4635ec7188daa8023038c041801d05fe12bc337802f0ea61d440749233017a02c406e80111c2206fc05f85bd003e212c0d68bf0817b02f43a987090e961d44088811708e60e4c0634117961218dc58941118e0e09cc37b8b1515620a3c561831706760e4c1be40e98e0e1c2c00b8ba2816300240158cdd19b20b1466d401d85fe12bc05e802f00121c2437986f10e961c1c38587510d66300415a8641002e1dc41a39059052a197c00e8b07037e00ac66e80e919b1020e01780bd085a038c37886f30c4a020c00487070e120ad43a5876d14161bdc38587510dea044432d865920b221f4529822f069a0dfc67992d3120a56bc09c80b10abd044600487090e0e01a48528b0719460442041c7070e120024379875105ee0a14145865b00d22c1c04181119afe35441628d6c81c700bc07140bd805e00242168431007636746678d7d1b4a4a1c3d08843017a148408b9230817b333c0178431007600246be92870f42210c05e842d1b4a10c46ce83bf0e0e1c2c6d984a50822103c2938d1b0406044418084df0abe063c6c641118c021bdc04a8359178641641c140bd999e02f43008009022210b42188da51b3a35f41df80cd24161e844218411022f12946d94111805e353a05ec02f0222333c6a780351b2e16f469d842d017904463a586f10ee200bc08889a3180200246678d7d1a9e365c6d98db5019a00d416f81f709520a02088c6f30e961bc43b884c70ea20fc45a88e1108ce00bc0048ccf1afa353c672812f262903a6659919519b5039600480cd01863372071c009055d02f60f480091afa0b7c0668da500e20a043d484a7093e204c6da8dad101a52a46b5403b8076331c0208cbc8167098c59f402f886200ba04ad62f2c7900be38486f30de202f408b8095005e044408d402f817a0254059802f06d6045c07487070e16005c38486f30de210b42ad862b01f201bc505838d072e2b3a04ac0b3005e0dac08b80e901c605ac05e87090de61bc4383842d031e0674315806f18ca15f4090809501ca53b204ac7090e0e025208bc299005d03a60178299016600bc0c780b301d205ac0048d53197e341c03a87a1085a35646248d5e81d3038c05980bd0de61bc407481110012342c16e8cb7006605ac383842d1a26182492f857d014e09143ce40e98de61bc40748111885a18aa074c0e3016602f401787090e0e1c2c0378c6506d610b40ce854b0ab603a42be82f9002e03e4505951f191d03a60908123001218246ba8cc91a6a0ee4a1040e5801203946858d2f221e354a072c0cd00ea1e9c3f5822d1a064afc69640e3816600bc07181971969038e059802f017a0a64004842d032e33dc6778ced07f233ea059c02f0de61bc42169173005e02f421680b30e0e0a6407280050afa038407140e5a40e00ba059c7090e0e02cc00640e399ee182467640e18e121c2c03640bd885a00bc00487530e961d446678d7d1b3a369401b83bf01c21a4c05e8d1b031e0a6407187a3250d038e0048d7d019a36943a986f30de21c2c3158d612cd236d40718d6b241e51ac19880ed22b631544b095fe81c712bc383870b15ee065400b8d3b02e60722070c7090e16065c03640bd9b4a05bc0048d7d019a4c743d08c491b6502ce37986f122e500be01784311b05029e16e968b250d020e37986f10e961c1c3a890590a26196c651402f805e00246b78cc31b1e363494487a110865904032c42d1b0900be00482b30e120924a6b82ff049210b4004870900ca09c47138455005e35bc6618cdf1ace0b24af1825680cb019414a8601001235bc6618d851b0e00dc718406587b21d4c3a884910e121c1c1478d8d19be361c2368c44807700dc01a8d48804b0e1ca104021871a2712004d5ff0256008400482a900ca00ec14e80250ea61d2c383870b014e020c63680b281070024154829d014e00840958065007600943a9874b0e0e1c2ca4d8083016732dc2af85c1197e1c2437986f10e0e10b426e80e31991029e0dd812b00420024154806500760a8c14e80250e121bcc37887070e16029c6958d2d0166020c681855f017a347c07080cf1a6e10b426e8d3501c718ac30481170af9) (q (ReplayFast.packedGroup 6 0x664103806b00121c2437986f10e961c1c3a88437085e1b8c1b7800d02f6095200ec0130022001403d9206802b004c00880090ea61d2c383870b0ea2005400e8437085e067c2af9487054e0a840ab8ceb19da33bc6748cfb19f233dc34980d103d60dd200ed5ff0ea6043c0ed81bb002a1c2c00b80130022002438486f30de21d2c3838751086e10bc21a819f0abe1b8c2909487054e0dbc1508c7f178600346b08d97066236cc6be8d3b1b5e3694a778d4f047a0edc110849b225230540228c1e802b00443a9874b086e1702009c011001235bc6c684372be200bc6c44011804a007c02d801d00221aec004874b0e0e1c2c3a884e1085a10c436e80131af6366c6d18db3019a00dc1df92890f421e8c3d487a50f92204c44583c5002a521c68c8c4f032e067467d8d3901de08fc0f388d325ce06ac1988d950e42149411d831b06020a543098d5f04020b741238d270696496c48f4015801235ec8f28d9511a60a0c69c401380121d443a586dd086210b426984dd09c21aec383870b002a313c2909487028247940098d731aea35c401b83bf094a07dc2078845109a1f743d58071019603946978907102a06ec0e68cef059e3482009c013094a00ac6c89231236a4a22015c4a5019a07dc16f82ee8027033402d8d991b264a240fb82df0f4a3e840098162802b00243a8874b0dba10c421686bb02d6063c0cb819d0056033400a80750f4e1ea4409888b078a00ec6898cf71a6a234c6c983010c2608040818d24807701d43d488130f4a1e84066805b094a0fe46248d071a0607ac4698caf1a1e117468440158ea61d2c3a88da51b3a346c00a8692805700246b98d751a1633bc00ac4a50a4e0052012c01f003a00440128d8b005634c427080091ade016c35d874b0ea210b436e8d85094a47940248d80805700741418025804a362c686801d0056149c032402b8022007400f802b02d610b42188d852242360a015c7070e16313a00fcccd003e32dc0fa801d00221c1c385802b189e05ac21684311992331c29384a5246221248498bf700dd00ae00f8025803a10b4a43401f999a0024660801d00221d2c383870b0ea2007c62785210a72332403084a509c210c436e8cc7246247944268cc505be07dc0c980d1050632ea00fc18f1985007600880092be10046008855b01060dac0ad8709007d00460418af50012004401d95df004a007400f802b006601c43d4881300da1b0c69d8d6102e60b74040838d0772570a036c7090e0e1c2c69b8daf02e61afcaff81c90376005c00280bd226611cc517402b95ea004401287090e1600ac045806d19f1022e3a987090e961c2c3a886c300da1a4a015c009003a0aba00fc0830076009400e80110e0e1c2c0158d5d003e33e409c80e1037607446a68a7319c5007e00f801100561c24383800d1b5d007e008801d00563574041803b004a180400f80e119f21c1c0199473014d00ae0128af50d86020c00480110076577c00e87530e961c2c3a88d6101161e847c0807119ca00cc015869281170b7402d8db309360b9c89f81691b2e34a40fa948f1a35020e004801d056501beb168cb480770044665802515ea1b0c667402b83a204e2012c011001235e466095df003a354c03780251ade065c38381c9001235bc1f68d7c804b00440048d79198200746a995df00de0094aff800919ba00ec3d187af0f4a1d4c384870b0376077c465924b026e03246b984671aee0f1cb1c8d7b0056126c0e983791ae100960048cef002235e4660801d1aa6577c04195ff002200246bc8cc1003a354caef806f001235bc0dd803300761e8c3e1818f1a1603bc092819d004a34ba041c06f2bfe0024677803b0f4e1fac3d087db0f921e940418d0b011638a49738d21039a34ba045c00903761c2c38381c9002e0204290855f0b5e25646978387039a27f46908d7b0b3e0812041c0091ade020c0dd80091ade33bc3ed8d21293603c406c8261246e35c2037c03b0f461ebc3d287a100b600240b58d6f00de33bc0b9816f1a5e342c041808b01b209846b882e905ce35ea045c75303be57fa041c0090de6523c1d88d710932074c6bd406f82d60024384870b2b5e04e40dd806f19ba00c462c808b1ae6119c2c4406f82d61c2c09c800910b6074407d8d2f02e2342a01dc0090e121c2c905807122ea350c019816b00da33ba00fc01d002200246658d5d1af23534aef82432b69007601d801100121c24383801f1af236bc037801d010602ac1318c9d060e309a055c0110076007c06d8dae803f002400f803b0ea61bdc3a587510162031c06780b320b20cc4529836b069a0dfc06e8d7d1a9e365c68d82d303e63394025824b0d262bcc05540dd80121c24383870b003a08bc12a80dd1a1633bc0b88139039634ba06ec7090e0e1c2c3618c9d18722b5c6a38ceb076e04e40e58d2a81670024384870701ba01bc00e80b31a861b0cad240b3803a0e2405940dd801235f46a782c51ad5033e06380b10012007c01d80cf20b2294c1a680db00120044aef805b1afa353c6cb8d1b006a0b7c0f9827b1b6a52a46d684970501033e004803b0162036c00f8d4f0022577c90587a11006033a06dc7090e0e007458340cf801235f46a781451ad5031e0588009056902ce38487070166309a058c03b00120a646b782991b1a007436187071869007e00f82991985) (ReplayFast.packedGroup 6 0x588402c413586da0162095c653025504ce38b871905f1037606e80c8816308440a380b1165502ce2e280b2825f03241bf412b8466076409c8e84824b09bc50788e5173d048602c87290241048e5b78b3d175203845934121870e15ac08f83670f8d044e0898929144d044e2cf81128237016439293930e9a083a08bc56b07020852089c593142104464bc825e821b13a438c8816820b431c86740dd82160372081c2f90b3e17ba07ccb99020a0582063c4b30a45014e27883388023032400886a90b160324063805310664bba06ad5c501b5031e06380cf01a9038e071901481e3032405680d881d326ec1c589f481cb3bbc0b68f5e81c7406c2b18f2481c3165c1cb813481bb158428340db8ae6268206cc575134103562bb89a081a315bc4d040cf88b62682066c1b7134103260d989a0818f140c4d040b98a0a2682056c5811341029e25983d281230944048400d8cca0032052c5590d01028e38e80a281230a1c129408780d2089201ec03d08c501a603481d7012101a605283ab00d21b5487a4069814a0eac05c811300d202b48584069811e044c0438068814b184c34f83a921e902461f8808f8ab20162045c3290ac9001600281e080d300145384059800a2e8a00cc63b000b0014aff401783622682008c4f71341003e190802e800b003c9628005238a0992002c01700320cc412d80190e2a004418b873f11ae207c97480cd06620ebc12e832f021e293400280d111b221ac02c8387071a0e3c42c8aa7158a024442b8af480b30ebc1378bf907b2520c4d08c9710b1006600c800507e1006606689c7011e005c00889891cae0f646e58178802f57dc0084005819a01a400b95ff003208340024019819a30dcaff8011070e0e340348019011e005c8a588d720c60164456839320d22b6433789352596031c5be80a480d3023c38780cd186e0044034914b11be235c3cc9063071a0e1c57a93951256022a047c0172c2e0046aff80170022586202cc663021900465c580cd002e0044067808f1342036406d820d15ea01a494e914b0ce6016405388df046a0b7c2d185a10f320ecc94b893901aa032412d40db93422bd406d8069253a452c339805911b208d445983b3165a2a74163864881b7198c72b87cd13120372002c6630009036604789a1019e033400b801115ea036433180d101b600160028bf90f9a03760d78329185a43e206dd14b11b2235c5a7887f20c606e206ccaf500d24a74a928059014e0ecc32240d1841a0332047c0cd0022023a053c6410ce6029a047caf5011e4a7486988d720c61c3c32092f10726513412d40cf819a004457a8aa7019e2684043808f8362023a067c70f21a6235c831859911c2225c46c887f10d6003c2c993832aa2520ca5d92ad181500460078011186e4b12008c011019b003c962401180220fc2064c15506624a0205ec665023a0adc456408ba55a4bc402c808b252d0246008825a81170b7c0fb827e80db047cafb40558ae22682022c62d1341003e02a80172bfe586438780910b0e022c39e804511b2003caff80910b0e022c02a8b8b00da58a45b8406dabfe02442c3808b00aa2e2c1d080bc808b57fc079820b06420244aff858700aa005cb0c806d15ea011418e80c9134213d44c1817e81930c8409f409180aa005cb0c95ff171603e40488aa707e20014105832104ee1a0c4d09505153d01562a6853f2bfe05fc02a94c11341015655380f900aa55c44eb405580aa5862045c0690c6e01b457a40558a9a57fc07c8aa7010e001410583212a7a164c46c84f50726159c44e817f06fe139c3758735035e17a404583d9026652f2008c0550021031e0d98cab29920afc4a840bda9722dc2059c4f1217e1c7485a40b18232581c9cb40aba82a2682053c06921d5028627d881c801300242f6409580122f92045c0090285020e004898480fb002490940638012018a03dc0090a0101d6004922c80df0024851406d8012203a032c00912310186004892280bf00244fb405180120f3a024c00921c900fe00483ca80770024127402f80121c12015c72115cd009e3618fe4804b198c8ce90ba803f1ca43a4401d9342198c3e6874f2ba90056274825927ed004e8a292f32b9900462e88050801b131c3514009802600243a587510dba0054008800d054e0072006c013002210bc528818d0ea61c243a587070e161d446c6800d02ae0c6200ec011085e10d4009801f003a36d200fc013002210bc5288435086e063400487090e0e1c2c00682a102ae02541ae8ceb239233d200ec0111b4a36746a782a12222358200ac011086e00540098009002210d42178d991b4a35d46d38d131b46368405086bf05c201740fa80d5037a11bc1828ce0802b1024a4380110e0e1c2c21a801d0abe067c00a401d802210d43a587530b820054204801314a2521c378874b0eda004438382a1012a15f417c85910e7e23843eb801f1a36149c6d94015802600246c78d0d1b1636246c68d831ade0b840fa80d505f5004e0ad8013002200540cc80270022004c00a80df0332007438580171b6600942178d971b4a0984a438d1b0a4e0c3200ec013002a19bc50f8473003a00960fb8011054e00241508d7d1a9e358421a8437085e0b7c02f823d1b3a36bc6d2804101aa126c03e83bf030243ec0d5947528ba03b468d833123b9007e00884350022)))) (q (q (ReplayFast.packedGroup 6 0x8a4096856a81df0e1c5b940e59fe63f841db8f5881c70e1c59340df87b6478202cc10b021200ba00fc01f00b1036e1a280588047008c02c40b7816e016200dc01b00b102be057805881b30b2c02c40a5814a016206acca100b103469c98058819b435c02c40c7aaba0162062cb4d00b1030ea8a80588183151c02c40b98ec6016205ac88300b102765c88058810f4a8402c4085aaca016203dd09b00b101ce3bb805880d71d0c02c405b8e52016202ac72500b101363be8058808b1d2402c40438e8e0162020c55700b100ee2a78058805b0164003836d0286016401c802d0016431401d8b171512165c28884e90b6619bc44a8879284a14ac2048333116e170c305955d167100ee01c802d00160e5c58e859709d216cc449886b25fa143402c83d9005a0e5c00580390b5e001c022808d013a2c843a383dd00f62c62016c059008200b40218039000e3a9c77b803b00ba03bc2d7800702d605bc0b68e031ece10d415382a104664f6c8138f8d1f6606ec0fc823d025240bc79587df0b260812020c0590eb2001c020816b173215240c4402d80b2001c01687590692080c1b880f8805b016401c802d2bfe0134003836d07262c6c6db80c8809b0164003837100b202041c98c57009a086c2a48a88809b068c2db889310fe413c064404580b20dc4003402dabfe010c01c80450102013405680db015a16bc016404d8b5e164c7588f0d02da05bc7ba8b7f1c1901160dd83930072001c0b580450b263c3479b8c5722cd01160568ba480870164003803b00b2011408780390b5e1d64003816b02720db402183db015a03248f0804b802e2582022c059000e0db4020816b027200e40878043003302b400c4043947a2c6c0058db680830164003803b86e2020201cc08f154d006606480d4801715ac1cb8b1a800f01642a48559213600f4005800700ee01e400c88c520ea08cc4a38017015a011409d80db005b1c0cb21401980b2006480d85590a92426c01e800b0192154c016401980b2406c2ac8549213600f40058045005a005c0568960800f01642ac8549213600f4005855300322d343a7901b005a005c003803381922582003c0590ab2152484d803d0016154c80d802d002e00641988dfd000e23141848eef00723a840198447091500e602c85530a9212fcad780b524d1006602c8019087240342ac8549213600f400585531bfa001c80d802d002e02d40b28ea11dde00cc0fa8527160a01ca016c059000e00f4040909b0ab2152411981391ebe3a8464a82151516165ca83401980b215642a4909b007a002c2a98dfd000e10a4801803700e61e8441c80190e921bec37c8725278240541e0901b00aa12843aa80ad088617dc11982b91ebd006602c85590a92426c01e800b0e861d3c0038dfd0852400c01b80730f52222c3d087db0aa6407480d804127820f3430080190bce3e2402180db00760334064802d266e08cc0268ea11ebe00e4730404380b2154c2ac8549213600f400580b90086034499b8f2516c206a4750404180b2406c3be874f0e9a001c6fe85590a92426c01e800b0852400c01b80730f4220e43e487a30aa6016c80a848901b201541e084a118da1bfc22184491dde17dc4ad86411402012c1258ea11ebe03bc24580cb042606ac33a8275203e3f34000403d8aba0162018c0590e4a18a43c786b48017001c089901a800f01640058dfd02d615242ac8007008208cc46281bb010a406c0358eef0c4607d40e581d11e4a39842a9842901ea00c4ad790032452109401e87a10e4a40543ed8749034e0af463c406b80b241d4462895f2d4a1ca4b0f82bb00a1010602c8549001637f40b58f5f02e610cc0358ea118da154c5a680fb171204e2003c00b1bfa10e40038f5f02e610cc06b8ea0800f0164806901d000e181480f860900020bfc30085590aa6031484d816b118a2c443be801b010e0104b528eee810b002c6fe816b0182030c0658e611ebe49c40e88622800f01642ac800b0aa603148068439203a37f404285e307ea0064454888f10861eac0638411000e48a40388e6101822a5a063d00d094a406a062c00b1bfa05ac11981391ebe05cc750408580b2002c21c909b0ab215246fe816b00823bbc06b8ea102e63d7c462907512be0c24b52901b002e587c081404180b206ec00585531bfa05ac0a081710c463d7c0e895af0dc2398423380c300624924914400b80b205ac06f813f1dde039475081430ab201e421a8553085e407409c900327be56bca79900d077e03b407e80c7010a031402080e30536000430481450bc6002a071c059077e407484d8f89055a179c0a286010c0a407c17f86b70966038c00b4145803222a44218417203501061df901d054a0a7c7c480010bce0104304823111520062042c0590286156406f813f01ca3a840b58553027256bc217900d27be03f4063808503b9031e02c901d21361d3c056858d0e921c9480d80e30206031c302901e8287152402c413f80b2152402c816b027e3a840a080df1ebe31b479281e5000a156421a842f213640745539003201a086c10c856b1512047c5a094990a220bb417d413f80b203ec2a993de81bf01642ac80df02d608cc46290751e5a06ec4a38eef1e4a406c21a842f200640341df8527094a0b54207406b80b201ac0b5817308663a842a4921e827b068c8aa80c8826f) (q (ReplayFast.packedGroup 6 0x14bc01180f3001a0222011c1390256008c54586311221013e00a8049055a0a2c000801d009e10dc0038077085e00fc1a18027018a1d3402d8057005203341b190d5064a015402880eb0d6e424405383d680ab0b84054833f01ca0edc17d8ffc809300a400a805b00aa0a6c007c00926ee003a013c03f003a0004024802700aa10dc8c7800680ab009c12e8015018a1d3c02d8057007e00a406680050002178c159827300aa20441384055827204ac18580231136276a013c015018a1d3c01f80010bc60a5c0048027002a016c408807c80930d0c06980cb000e10dc023cc0d1c0100fe00a803f15d607e446287ef27e100fe1198015118a00a400e805b008e109401f832506c6478403c80e70871011e00e80052b5e011c0244051a04a40242f38f8a809f3f9c7f085e71f05012600a80c50e9e08ccb13805b03fa0cf2023c015118a016c0fc911f27b610e41908050807f0054062805b063e109403b8439056a447c0fc8322805300740148c6d004e005400280c50e9e32043f14029918a0a0c7968309005249a2017c38715124c0c2b54027802a016c0668005000204e409580230c623a94002801500b6033409580010272008c3188233141a3d8c55380150662045c3d982e5271d007600a805b019a001400083d9086a007c3a7801d01ae2554119812b004618c47b18e011d4a071ca7c8173012e26d2011c233117e02e200ec015003e1d3c21a805b019a0014000801d02020f24004859d04e60e4c011815901ba589a011c23302560c2c04080e90b8a18c404d9556803b005400e8321002a016c10e401d802a007c3a684350862001400085e300b6009c011801d078e00fc08e88f706ca00bc02495d90cae022c18f403f802a007c3a784072c72013c47982b4804710d40028233061626aa00ec0270046005400f874f086a016c06680010bc6589c00e88c50316013c03e807f056900760028015003e1d3c3a6843100b6033400085e3017e451c8e7801d0642021c19e8049007e17841bc865c804f008c00a801f0e9e1d3421a84290862016c00280010bc604e4ad78a1b01fa03fc0308589012a0d941b192352156195c54884b7091e468415a4023802a016c01183252abd008e00a805b086a015c01182b506420192011c01500b603345ba401d802a016c1908bb280032a9c01180010036001400e812b1446011c480801b002a001401381211751011e00a801f0e9a1d3c49d805b0ba2395ca58802f07d604040924027804e15ac619867f0fe5009e00a805b04360d9c97d401d800a2a9c01180010036586400e8027008e086c04f929c808f15ac3f986731855009e0028015066202041c389f50ad619dc1729302803b0054000801f0e9a008c02d85d11cae52c400e893b0862167c041800720420a5c01340238002566c54480ef151226c4544821b070e005400f874d02660be400d8b6f0cee201400e86af1eca008c11940018f1600049aa859729a100060028001145e324c6148997172e04149fb4001954e005402a8047201e1c74002805b019a007c1c890210e9e000430290230eba0bfc35b8b1111de02ec7b0887f135a1d94778852501460c541b1813d12c2589c91a90ab00c1011e00a93c1085a10a400f9017000e40143a6874f08d21224023405585f22e3c6478c21193628a40d0800518b500560a1803d15260052022c71909d2165ca004025935a274200ac08f07e2023c00a809100b21d3c02286f90eaa17dc00d80c70a4209bc02a807b004a2d6426a85f70852049c18e4059802a0164047838480b357fc0478015012200f42f983eb141e17d4092806100d64a9a02ac005007a015406885cf023655f43a6874f0bee024c1ec8429010a19bc4e4807b00c20164977823301320c2c71f83b481230054057807b019e1d3402286f90bf610d415880910b91033e00a80af2a122de42ff40c78216050c19a4015807a050c00a40b98b763a1200ac08f002a02e406380cf1512052455385971de1033e0478aa7002a031c0708334818f023c0678aa7011e031c00a800501e21b943ac838716462c6c1ad812281e32a245de8bb9176a0d6c2b540cf9372033437e8005002a023c1c38aa716362c7410d814725f629141c9837f025e068c42740b9811e00140638015010202e41c389dc817302040998317017241444d889f50b8a013454489f10ad613a42a088cf07ba11d433489ea817302040e18901132202043188387151227c42cb9020802b044c00a808f028600f4002807b02522a9c0408b73172e2cac5b1821b029203d40588ef31d86163c52d8631118a03c40918a99019e02e2094c3870029044e00a80c700f626f200ac0150217050c5444015802a01ec01e89fc802b005403d8bc0802b031c03d8c31168230a42e2801501f300142b540c780f658640818005028600e4063833501c20e2455c80e103422a6a063c103000a050c01c80d900f615ac0638a89177a266c09140c7800a15ac0a18a890fe619bc27485970ce603e425c842d1696031c2eb8bba81f3001c35e80f9138d040e01e862e81f703ec25e8183097a040c085838717c5042e0988109870e2a244cd856a82072d145a98b1901c22cb207dc0fb0246020207dc98d01f62ef45e484c903422f1207dc387151215ac4cd89f881f3050c4b58a8881eb13a4a0890ce811b2834046839711da) (ReplayFast.packedGroup 5 0x560a1808f169e0014553821b029205d43ea886b25fa22d2009c005002a040c0878011007a004ca7a8119148e0e244e24015800a01b40814013815a023c05580c901aa589a008c03d0c5e00440a1808f002a004c5534015811e2a2400a8aa6803b036c4344015800a13c42b5808f000e01cc2c78015162e579c4358893014a437c52e4015800a163c2b593f9270201bc5234011800a00f40038143011e00444808015151215ac59e8bbd2ac2306a00ac08f154e086c00a81ef1349005600380e2802300f40a180150c5e2a240478007003a0044553401d800a13c42b5808f000e579c434886b10ea224c00e8115176a0c5c06d401d800e023c5d692ed17b900560478aa7007a050c4d88013800e086c19a8891112a21e4976869880232a2458b800300a5003e10d87cb25650026004800d800e271a004c00d001219fc33b866f253a2cf40268661028602740338a890db62a9c25c8597007a02040298b4b09d257fc008856a801b0e2433b867f00120e5c94e95ff15ea013400d8661016a017c93592c516e22a9c550801302862a8a004c387001a184400485c5062e1c5c00a875b066e003c46788770a62042a00ac387001a181c0048015104223bc18b801d0ad6042c2e283170e2e13a4086815c803b14fc54490bd228a010401d89f0802b0e1c00485c5062e1c5c00a400d870e003200ac8cf001f00142b584e902150036004838d0b8a0c5c38b80f902862a2427488cf104200ac01e89c280130e3433b8387159e006c56a400180020674004808f0465002604780010012010c0374009800206741f880b70bfa030c0008005028604d455380fb138e586431781090059000e0018b2c800f04d4000c07b0001000e25e8b3c8003023c01e8001002a0a3cb08801500020a3c00380030562587c06c800d001201d41aa85d720f631b429c81530061003606c8b748013005402d835f06c2108c16b8062800f005400485351c49000e0008003002a00f40a18005085e007c3a784bf051e290c4aa93768007000406c8015007a041c0a18005086e10d4119812b0272001c001800d0f662a2c53380211d4a1af4017400d86ae0a941a14003827208cc0124001828600f401f8029003a00040248ecd0686079c02e8001003a00fc0248343002a00a4766802700b60cc400682b1008e09cc0b891750f421f240a580ed000603dc1b38001003a00fc0248343002a00a47668331004e05c48ba87a10f9246044619095018a1d3c002805b019a008c0dd896128c603242c780b31669003600a802900b6003414f800e801b01e4000801d007e01241a18015018a1d3c02d80cd000a0ab4139804f0726))) (q (ReplayFast.packedGroup 4 0x2d2c33984b9000602f494e4009954e086c0f780188003023c0b58021003a0cc40a1895f000200540088aa701be2c44091801f0046003c77d814916e6002417c4023866205ac4af8efd0712052455140218286001400e801502d600440478aa7003e008450694f501c257d2010c10f003e086c0108b730e3624fc2c980aa8043086c0f780aa803f00142b58b41003e2a2200ec011011e001c00e401fa93205b497d401d954e2cac58b821b25f6050c58e400b800a002c5b1400f8d7e1af40074017800e2c5c0a48a88802b050c002801702d6001c00a801d0ad62c5c544811102924bf4aff8873019202b43ec8175040e012a00ec007138e00545a7801701c200e200bc0112c310056006800500220c5c1c3856b002a25dc0a18a8902921c8427491fd0faa208443b817502ee42f4015852b0a5a07ac06582e9094a0554417839e802b00544348005070e15ac97e810a802b001438d83870ad60c5c40f8875002a0304544810d029242f401584e923fa14ac1cd8399289214b43ea85a50c1e05d40bb80cb0299005600283870ad62a9c4cd810a8023050c0818011001a0e1c0028317151215ac00e93f68023001c008801397022c5a008c005011e2a9c0098103002200f40a18015151215ac0a492fd10e61f640ba82070422291c05680170065) (q (ReplayFast.packedGroup 3 0x5e2002c0051715001e08f871f062e13a40a491fd0faa208443b817702ea42f4015852b0a5a032c20681d30f4a01c401a80370142568a001c003000a002401e8007010200040348143011e2a9c10d800b172e2d8c5958b73016207bc52d80ad026e03ca005cb4f001200f40408aa7000e03845c04009807200140018b37007a02042b5800907ba2cb4000809d00d2050c3378b410fe62a22004c001007a02040348b41028600142b58a89002e0112001c01b000300f43178005000201b400a40018286000400a8011011e001c0028aa7072605ac046800b0246004c0018b73072e2a22001caa709d200245a085970fe6) (ReplayFast.packedGroup 1 0x2023c00180b707e1000e18e8003000a00f40cd4005828600340018005000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38071 : (runProg 6 (evenMask 217) (s38071,get4 s38071 0) p38071).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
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
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h64 h69 h84 h86 h90 h93 h96 h100 h108 h111 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s38071 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3506,(R Z7742 u28 28),(R u1 Z4 1)⟩,⟨(R u71 Z745 71),Z4856,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1756,(R Z5622 u96 96),Z1756,Z1756⟩,⟨Z2613,(R (R Z6846 u28 28) u116 116),Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3737,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z942 u20 20),Z5026,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1960,Z5818,Z1960,Z1960⟩,⟨Z2838,(R Z7058 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u65 Z422 65),Z3974,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1175 71),(R Z5291 u86 86),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2125 121),Z6170,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2962 121),Z7272,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z575,Z4570,Z575,Z575⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5396 u90 90),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u126 Z2384 126),(R Z6534 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u126 Z3304 126),(R Z7510 u116 116),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3574,(R (R (R Z7766 u28 28) u111 111) u116 116),(R u65 Z25 65)⟩,⟨Z782,Z4883,Z782,Z782⟩,⟨(R u100 Z1799 100),(R Z5638 u96 96),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2658,(R Z6891 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z306 7),Z3780,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1004 84),(R (R Z5198 u86 86) u90 90),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u7 Z1992 7),Z5862,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2862,(R Z7132 u28 28),Z2862,Z2862⟩⟩,⟨⟨Z459,Z4114,Z459,Z459⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5321 u90 90),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2189,Z6250,Z2189,Z2189⟩,⟨(R u57 Z3034 57),Z7338,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z593,Z4666,Z593,Z593⟩,⟨(R Z1579 u29 29),(R Z5412 u90 90),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2415,Z6634,Z2415,Z2415⟩,⟨Z3351,Z7581,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3641,Z7826,(R u1 Z45 1)⟩,⟨(R u1 Z819 1),(R Z4934 u86 86),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1888,Z5730,Z1888,Z1888⟩,⟨Z2719,Z6933,Z2719,Z2719⟩⟩,⟨⟨Z334,Z3824,Z334,Z334⟩,⟨(R u93 Z1067 93),(R Z5218 u86 86),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R Z2052 u36 36),Z5986,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2888,Z7189,Z2888,Z2888⟩⟩,⟨⟨Z493,(R Z4274 u90 90),Z493,Z493⟩,⟨(R Z1366 u28 28),(R (R Z5351 u90 90) u96 96),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u108 Z2271 108),Z6354,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7406,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u30 Z655 30),(R (R Z4768 u86 86) u90 90),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u1 Z1666 1),(R Z5442 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2504 u111 111),Z6733,(R Z2504 u111 111),(R Z2504 u111 111)⟩,⟨Z3390,Z7618,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3690,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z873,Z4960,Z873,Z873⟩,⟨(R Z1921 u69 69),Z5778,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u126 Z2800 126),(R Z6996 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z366 71),Z3863,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1139 7),(R Z5266 u86 86),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u100 Z2075 100),Z6074,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R Z2929 u116 116),Z7233,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨Z540,Z4342,Z540,Z540⟩,⟨Z1389,(R Z5379 u90 90),Z1389,Z1389⟩,⟨Z2295,(R Z6442 u116 116),Z2295,Z2295⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7450 u28 28) u111 111),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z704 u94 94),Z4803,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1734 u36 36),(R Z5606 u96 96),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2556,Z6780,Z2556,Z2556⟩,⟨Z3446,(R Z7689 u28 28),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3524,(R Z7747 u28 28),(R u1 Z9 1)⟩,⟨Z764,Z4863,Z764,Z764⟩,⟨Z1765,(R Z5626 u96 96),Z1765,Z1765⟩,⟨Z2623,(R Z6867 u116 116),Z2623,Z2623⟩⟩,⟨⟨Z268,Z3753,Z268,Z268⟩,⟨(R u84 Z947 84),Z5039,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1971,Z5825,Z1971,Z1971⟩,⟨Z2848,Z7077,Z2848,Z2848⟩⟩,⟨⟨(R u65 Z430 65),Z4010,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1203 u20 20),(R Z5302 u86 86),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2136,Z6186,Z2136,Z2136⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7278,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u108 Z579 108),Z4598,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5400 u90 90),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u126 Z2391 126),(R Z6550 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3319,(R Z7526 u28 28),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3606,Z7776,(R u65 Z32 65)⟩,⟨Z795,Z4889,Z795,Z795⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5642 u96 96),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R Z2662 u116 116),Z6895,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z317 7),Z3793,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1013 84),(R (R Z5202 u86 86) u90 90),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1997 7),Z5867,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2866,Z7152,Z2866,Z2866⟩⟩,⟨⟨Z465,(R Z4194 u86 86),Z465,Z465⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5325 u90 90),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2210 u44 44),(R Z6286 u116 116),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u121 Z3048 121),(R (R Z7360 u28 28) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z625 u29 29),Z4730,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u93 Z1594 93),(R Z5416 u90 90),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2425,Z6654,Z2425,Z2425⟩,⟨Z3357,(R Z7591 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3647,(R Z7834 u111 111),(R u65 Z65 65)⟩,⟨(R u65 Z840 65),(R Z4941 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1897,Z5742,Z1897,Z1897⟩,⟨(R (R Z2743 u54 54) u61 61),Z6952,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z338 7),Z3829,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1079,(R (R Z5238 u86 86) u96 96),Z1079,Z1079⟩,⟨Z2058,Z6002,Z2058,Z2058⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7199 u111 111),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z503,(R Z4290 u90 90),Z503,Z503⟩,⟨Z1373,(R Z5367 u90 90),Z1373,Z1373⟩,⟨(R u108 (R u100 Z2276 100) 108),Z6370,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R Z3119 u116 116),Z7415,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u30 Z666 30),(R Z4784 u90 90),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u65 Z1694 65),Z5478,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2518 57),Z6743,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3422,Z7636,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3707,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z887 u20 20),(R Z4985 u96 96),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1925,Z5790,Z1925,Z1925⟩,⟨(R u126 Z2812 126),Z7017,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z370 71),Z3875,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1146 7),(R Z5272 u86 86),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2086 57),Z6110,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2941 57),(R Z7248 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z545,(R Z4430 u96 96),Z545,Z545⟩,⟨Z1393,(R Z5384 u90 90),Z1393,Z1393⟩,⟨(R (R Z2319 u46 46) u61 61),Z6466,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3246,Z7463,Z3246,Z3246⟩⟩,⟨⟨(R u7 Z713 7),Z4810,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1739 100),(R Z5610 u96 96),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6790 u111 111),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3471,Z7700,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3548,(R (R Z7752 u28 28) u116 116),(R u1 Z15 1)⟩,⟨Z771,Z4869,Z771,Z771⟩,⟨(R Z1788 u36 36),(R Z5630 u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2632,(R Z6882 u111 111),Z2632,Z2632⟩⟩,⟨⟨Z291,Z3758,Z291,Z291⟩,⟨Z958,Z5044,Z958,Z958⟩,⟨Z1975,Z5840,Z1975,Z1975⟩,⟨Z2853,(R Z7097 u28 28),Z2853,Z2853⟩⟩,⟨⟨Z443,Z4034,Z443,Z443⟩,⟨(R u84 Z1227 84),(R Z5310 u86 86),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R Z2160 u44 44) u58 58),Z6202,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u57 Z3020 57),Z7286,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z584,Z4618,Z584,Z584⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5404 u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2403,Z6570,Z2403,Z2403⟩,⟨Z3326,Z7546,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3613,Z7797,(R u1 Z36 1)⟩,⟨Z806,Z4895,Z806,Z806⟩,⟨(R u108 (R u100 Z1855 100) 108),(R Z5646 u96 96),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨Z2667,Z6900,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z322 71),Z3801,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5206 u86 86) u90 90),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u71 Z2016 71),Z5872,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2873,(R Z7164 u111 111),Z2873,Z2873⟩⟩,⟨⟨Z479,(R Z4214 u86 86),Z479,Z479⟩,⟨Z1341,(R (R Z5343 u90 90) u96 96),Z1341,Z1341⟩,⟨Z2215,(R Z6310 u28 28),Z2215,Z2215⟩,⟨(R u121 Z3058 121),Z7377,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z632,(R Z4738 u96 96),Z632,Z632⟩,⟨(R Z1604 u96 96),(R Z5434 u96 96),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2463,Z6686,Z2463,Z2463⟩,⟨Z3375,(R Z7596 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3663,(R Z7847 u111 111),(R u65 Z69 65)⟩,⟨(R u65 Z849 65),(R Z4946 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1903,Z5752,Z1903,Z1903⟩,⟨Z2757,(R Z6968 u111 111),Z2757,Z2757⟩⟩,⟨⟨(R u7 Z342 7),Z3837,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u30 Z1087 30),(R (R Z5242 u86 86) u96 96),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u100 Z2067 100),Z6026,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2912,Z7210,Z2912,Z2912⟩⟩,⟨⟨Z519,(R Z4302 u90 90),Z519,Z519⟩,⟨Z1377,(R Z5371 u90 90),Z1377,Z1377⟩,⟨(R u108 Z2281 108),Z6398,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u126 Z3204 126),Z7427,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z689,(R Z4790 u90 90),Z689,Z689⟩,⟨(R u65 Z1701 65),Z5498,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2538 121),(R Z6754 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3428,(R Z7647 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3713,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z4989 u96 96),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5800,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2826,Z7040,Z2826,Z2826⟩⟩,⟨⟨(R u1 Z392 1),Z3883,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1161 71),(R Z5277 u86 86),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2095 57),(R Z6130 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2949 121),(R (R Z7254 u28 28) u111 111),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z551,(R Z4450 u96 96),Z551,Z551⟩,⟨(R u84 Z1440 84),(R Z5388 u90 90),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2342 u111 111) u125 125),Z6498,(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,⟨(R (R Z3260 u111 111) u125 125),Z7473,(R (R Z3260 u111 111) u125 125),(R (R Z3260 u111 111) u125 125)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4831 u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1746,(R Z5614 u96 96),Z1746,Z1746⟩,⟨Z2593,Z6811,Z2593,Z2593⟩,⟨Z3489,(R Z7731 u111 111),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3560,(R (R Z7757 u28 28) u116 116),(R u65 Z19 65)⟩,⟨Z776,Z4875,Z776,Z776⟩,⟨(R u100 Z1793 100),(R Z5634 u96 96),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2652,Z6887,Z2652,Z2652⟩⟩,⟨⟨(R (R Z297 u69 69) u86 86),Z3763,(R (R Z297 u69 69) u86 86),(R (R Z297 u69 69) u86 86)⟩,⟨(R u84 Z998 84),Z5052,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1984 7),Z5854,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2857,Z7111,Z2857,Z2857⟩⟩,⟨⟨Z453,(R Z4058 u90 90),Z453,Z453⟩,⟨(R u57 Z1244 57),(R Z5316 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2171,(R Z6222 u111 111),Z2171,Z2171⟩,⟨(R u57 Z3030 57),(R Z7322 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z589,Z4642,Z589,Z589⟩,⟨Z1571,(R Z5408 u90 90),Z1571,Z1571⟩,⟨Z2409,Z6602,Z2409,Z2409⟩,⟨Z3335,(R Z7559 u116 116),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3620,(R Z7820 u111 111),(R u1 Z40 1)⟩,⟨(R Z810 u96 96),(R (R Z4921 u86 86) u90 90),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z5650 u96 96),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R (R Z2689 u20 20) u36 36),Z6910,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R u71 Z330 71),Z3808,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1044 u29 29),(R Z5212 u86 86),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2030,Z5966,Z2030,Z2030⟩,⟨Z2877,(R Z7178 u28 28),Z2877,Z2877⟩⟩,⟨⟨(R Z489 u90 90),(R (R Z4261 u90 90) u96 96),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R Z1362 u28 28),(R (R Z5347 u90 90) u96 96),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u108 Z2224 108),(R Z6338 u111 111),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3071,(R Z7390 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R Z647 u69 69),Z4745,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u30 Z1620 30),(R Z5438 u96 96),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u108 Z2491 108),Z6715,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3384,Z7613,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z88,Z3674,Z88,Z88⟩,⟨(R u65 Z856 65),(R Z4950 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1911,Z5766,Z1911,Z1911⟩,⟨(R Z2766 u125 125),(R Z6992 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z362 71),Z3859,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1129,(R (R Z5246 u86 86) u96 96),Z1129,Z1129⟩,⟨Z2071,Z6046,Z2071,Z2071⟩,⟨Z2924,Z7222,Z2924,Z2924⟩⟩,⟨⟨Z529,(R Z4318 u96 96),Z529,Z529⟩,⟨Z1384,(R Z5375 u90 90),Z1384,Z1384⟩,⟨(R u108 (R u100 Z2285 100) 108),Z6422,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨Z3211,(R Z7445 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R Z699 u94 94),(R Z4796 u90 90),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1712,(R Z5599 u96 96),Z1712,Z1712⟩,⟨(R u121 Z2547 121),(R Z6761 u111 111),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3439,Z7662,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3719,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z935,Z5016,Z935,Z935⟩,⟨Z1952,Z5808,Z1952,Z1952⟩,⟨Z2832,Z7048,Z2832,Z2832⟩⟩,⟨⟨(R u1 Z404 1),Z3915,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u71 Z1169 71),(R Z5286 u86 86),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2117 121),Z6150,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2955 121),(R Z7262 u111 111),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4466 u96 96),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u93 Z1487 93),(R Z5392 u90 90),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2347 u111 111) u125 125),Z6514,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨(R u126 Z3292 126),Z7482,(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4835 u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1752 100),(R Z5618 u96 96),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2608 u116 116),(R Z6840 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3500,(R Z7736 u28 28),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3517,(R Z7743 u28 28),(R u1 Z5 1)⟩,⟨(R u71 Z748 71),Z4857,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1757,(R Z5623 u96 96),Z1757,Z1757⟩,⟨Z2616,Z6851,Z2616,Z2616⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3738,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z943,Z5031,Z943,Z943⟩,⟨Z1963,Z5821,Z1963,Z1963⟩,⟨Z2840,Z7069,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z424 65),(R Z3986 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1182,(R Z5296 u86 86),Z1182,Z1182⟩,⟨(R u121 Z2126 121),Z6174,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2963 121),Z7273,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u108 Z576 108),Z4582,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5397 u90 90),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u126 Z2386 126),(R Z6538 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R Z3315 u96 96),(R Z7512 u28 28),(R Z3315 u96 96),(R Z3315 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3575,(R (R Z7767 u28 28) u111 111),(R u65 Z26 65)⟩,⟨Z783,Z4884,Z783,Z783⟩,⟨Z1808,(R Z5639 u96 96),Z1808,Z1808⟩,⟨Z2659,Z6892,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z314 7),Z3782,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1007 84),(R (R Z5199 u86 86) u90 90),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u7 Z1993 7),Z5864,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2863,(R (R Z7134 u28 28) u111 111),Z2863,Z2863⟩⟩,⟨⟨Z460,(R (R Z4189 u86 86) u90 90),Z460,Z460⟩,⟨(R u121 Z1276 121),(R Z5322 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2200,(R Z6254 u28 28),Z2200,Z2200⟩,⟨(R u121 Z3045 121),(R Z7353 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z599,Z4702,Z599,Z599⟩,⟨(R u93 Z1590 93),(R Z5413 u90 90),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2417,(R Z6642 u111 111),Z2417,Z2417⟩,⟨Z3352,(R Z7588 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3642,(R (R Z7830 u111 111) u116 116),(R u65 Z62 65)⟩,⟨(R u1 Z823 1),(R Z4935 u86 86),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1893,Z5738,Z1893,Z1893⟩,⟨Z2735,(R Z6936 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z335 7),Z3825,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1072 u69 69) u86 86),(R Z5220 u86 86),(R (R Z1072 u69 69) u86 86),(R (R Z1072 u69 69) u86 86)⟩,⟨(R Z2053 u36 36),(R Z5990 u28 28),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2897,(R Z7192 u28 28),Z2897,Z2897⟩⟩,⟨⟨Z497,(R Z4278 u90 90),Z497,Z497⟩,⟨Z1369,(R Z5363 u90 90),Z1369,Z1369⟩,⟨(R u108 Z2272 108),Z6358,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u108 Z3103 108),(R Z7409 u116 116),(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩,⟨⟨Z657,(R (R Z4771 u86 86) u96 96),Z657,Z657⟩,⟨(R u1 Z1672 1),Z5458,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2507,Z6735,Z2507,Z2507⟩,⟨Z3413,(R Z7620 u111 111),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3691,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z882,(R Z4981 u96 96),Z882,Z882⟩,⟨(R Z1922 u69 69),Z5780,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u126 Z2803 126),(R (R Z6999 u28 28) u116 116),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z367 71),Z3864,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1141 7),(R Z5267 u86 86),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2076,Z6082,Z2076,Z2076⟩,⟨(R Z2930 u116 116),Z7241,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨Z541,Z4359,Z541,Z541⟩,⟨Z1390,(R Z5381 u90 90),Z1390,Z1390⟩,⟨Z2310,Z6446,Z2310,Z2310⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7451 u28 28) u116 116),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z705,Z4805,Z705,Z705⟩,⟨(R Z1735 u36 36),(R Z5607 u96 96),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2560,(R Z6783 u28 28),Z2560,Z2560⟩,⟨Z3447,(R Z7690 u28 28),Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3545,(R Z7748 u28 28),(R u1 Z12 1)⟩,⟨Z765,Z4865,Z765,Z765⟩,⟨Z1779,(R Z5627 u96 96),Z1779,Z1779⟩,⟨Z2625,(R Z6872 u116 116),Z2625,Z2625⟩⟩,⟨⟨Z269,Z3754,Z269,Z269⟩,⟨(R u84 Z948 84),Z5041,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1972,Z5827,Z1972,Z1972⟩,⟨Z2850,(R Z7079 u111 111),Z2850,Z2850⟩⟩,⟨⟨(R u65 Z431 65),Z4014,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1205 u20 20),(R Z5304 u86 86),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2145,Z6190,Z2145,Z2145⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7280 u111 111),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z580,Z4602,Z580,Z580⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5401 u90 90),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u126 Z2393 126),(R (R Z6558 u28 28) u111 111),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3321,(R Z7530 u28 28),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3609,Z7777,(R u65 Z33 65)⟩,⟨Z797,Z4891,Z797,Z797⟩,⟨(R u100 Z1848 100),(R Z5643 u96 96),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2663 u116 116),Z6896,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z319 71),Z3795,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1017 84),(R (R Z5203 u86 86) u90 90),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u71 Z2007 71),Z5868,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2868,Z7153,Z2868,Z2868⟩⟩,⟨⟨Z467,(R (R Z4201 u86 86) u96 96),Z467,Z467⟩,⟨(R u30 Z1294 30),(R Z5326 u90 90),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R Z2212 u44 44),Z6294,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u121 Z3055 121),Z7365,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u93 Z628 93),(R Z4734 u86 86),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u93 Z1595 93),(R Z5417 u90 90),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2426,(R Z6662 u111 111),Z2426,Z2426⟩,⟨Z3359,(R Z7592 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3649,(R Z7835 u116 116),(R u65 Z66 65)⟩,⟨(R u65 Z843 65),(R Z4942 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1898,Z5744,Z1898,Z1898⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6957 u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z339 7),Z3830,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u30 Z1081 30),(R (R Z5239 u86 86) u96 96),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2059,Z6010,Z2059,Z2059⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7200 u116 116),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z514,(R Z4294 u90 90),Z514,Z514⟩,⟨Z1374,(R Z5368 u90 90),Z1374,Z1374⟩,⟨(R u108 (R u100 Z2277 100) 108),Z6374,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u126 Z3200 126),Z7416,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z679,(R (R Z4786 u90 90) u96 96),Z679,Z679⟩,⟨(R u65 Z1695 65),Z5494,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2521 57),(R Z6745 u111 111),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3424,Z7638,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z141,Z3708,Z141,Z141⟩,⟨(R Z888 u20 20),(R Z4986 u96 96),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1928,Z5793,Z1928,Z1928⟩,⟨(R u126 Z2815 126),(R Z7019 u111 111),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z386,Z3880,Z386,Z386⟩,⟨(R u7 Z1148 7),(R Z5273 u86 86),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2089 57),Z6114,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2945 57),(R Z7249 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z546,(R Z4434 u96 96),Z546,Z546⟩,⟨(R u84 Z1428 84),(R Z5385 u90 90),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6486 u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3255,Z7468,Z3255,Z3255⟩⟩,⟨⟨(R u7 Z714 7),(R Z4827 u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1741 100),(R Z5611 u96 96),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6791 u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3472,Z7712,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3550,(R Z7753 u28 28),(R u1 Z16 1)⟩,⟨Z773,Z4870,Z773,Z773⟩,⟨(R Z1789 u36 36),(R Z5631 u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2634,Z6884,Z2634,Z2634⟩⟩,⟨⟨(R (R Z294 u69 69) u86 86),Z3759,(R (R Z294 u69 69) u86 86),(R (R Z294 u69 69) u86 86)⟩,⟨Z961,Z5047,Z961,Z961⟩,⟨Z1976,Z5842,Z1976,Z1976⟩,⟨Z2854,Z7100,Z2854,Z2854⟩⟩,⟨⟨Z444,Z4038,Z444,Z444⟩,⟨(R (R Z1232 u86 86) u96 96),(R Z5311 u86 86),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6206,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3021 57),(R (R Z7290 u111 111) u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u108 Z585 108),Z4619,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1553,(R Z5405 u90 90),Z1553,Z1553⟩,⟨Z2404,Z6574,Z2404,Z2404⟩,⟨Z3327,Z7547,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3616,Z7802,(R u1 Z37 1)⟩,⟨(R Z807 u96 96),Z4897,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u100 Z1857 100),(R Z5647 u96 96),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2668,Z6903,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z327 71),Z3803,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5207 u86 86) u90 90),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u71 Z2019 71),Z5954,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2874,(R Z7165 u116 116),Z2874,Z2874⟩⟩,⟨⟨Z484,(R Z4222 u86 86),Z484,Z484⟩,⟨Z1353,(R (R Z5344 u90 90) u96 96),Z1353,Z1353⟩,⟨(R u108 Z2217 108),Z6314,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u121 Z3059 121),Z7378,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u93 Z635 93),Z4741,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u30 Z1608 30),(R Z5435 u96 96),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z6702 u111 111) u116 116),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3376,Z7600,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3665,(R (R Z7852 u111 111) u116 116),(R u65 Z70 65)⟩,⟨(R u65 Z851 65),(R Z4947 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1905,Z5755,Z1905,Z1905⟩,⟨Z2758,Z6975,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z343 7),Z3840,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1088,(R (R Z5243 u86 86) u96 96),Z1088,Z1088⟩,⟨(R u100 Z2068 100),Z6030,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2913,(R Z7213 u116 116),Z2913,Z2913⟩⟩,⟨⟨Z522,(R Z4306 u90 90),Z522,Z522⟩,⟨Z1378,(R Z5372 u90 90),Z1378,Z1378⟩,⟨(R u108 (R u100 Z2282 100) 108),Z6406,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R u126 Z3205 126),(R Z7434 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z691,(R Z4793 u90 90),Z691,Z691⟩,⟨(R u65 Z1703 65),Z5500,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2541 121),Z6755,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3430,(R (R Z7650 u28 28) u116 116),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3715,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z917,(R Z4990 u96 96),Z917,Z917⟩,⟨(R (R Z1948 u46 46) u54 54),Z5802,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2827,Z7042,Z2827,Z2827⟩⟩,⟨⟨(R u1 Z395 1),Z3884,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u71 Z1163 71),(R Z5279 u86 86),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2099 57),Z6134,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2951 121),(R (R Z7255 u28 28) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z557,(R Z4451 u96 96),Z557,Z557⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5389 u90 90),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R (R Z2344 u111 111) u125 125),Z6502,(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,⟨(R (R Z3261 u111 111) u125 125),Z7474,(R (R Z3261 u111 111) u125 125),(R (R Z3261 u111 111) u125 125)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4832 u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1749 100),(R Z5615 u96 96),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2596,(R Z6815 u111 111),Z2596,Z2596⟩,⟨Z3491,(R Z7733 u28 28),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3564,(R (R Z7760 u28 28) u111 111),(R u65 Z21 65)⟩,⟨Z777,Z4876,Z777,Z777⟩,⟨(R u100 Z1794 100),(R Z5635 u96 96),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2655,Z6888,Z2655,Z2655⟩⟩,⟨⟨(R (R Z298 u69 69) u86 86),Z3775,(R (R Z298 u69 69) u86 86),(R (R Z298 u69 69) u86 86)⟩,⟨(R u84 Z999 84),(R (R Z5193 u86 86) u90 90),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1986 7),Z5856,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2858,(R Z7118 u28 28),Z2858,Z2858⟩⟩,⟨⟨Z454,Z4062,Z454,Z454⟩,⟨(R u57 Z1250 57),(R Z5317 u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u108 Z2175 108),(R Z6226 u116 116),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u57 Z3031 57),Z7325,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u108 Z590 108),Z4654,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1572,(R Z5409 u90 90),Z1572,Z1572⟩,⟨Z2411,(R Z6618 u111 111),Z2411,Z2411⟩,⟨Z3337,(R Z7568 u28 28),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3632,Z7822,(R u1 Z41 1)⟩,⟨Z811,(R (R Z4924 u86 86) u96 96),Z811,Z811⟩,⟨Z1871,(R Z5651 u96 96),Z1871,Z1871⟩,⟨(R (R Z2690 u20 20) u36 36),Z6912,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨(R u71 Z331 71),Z3818,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1046,(R Z5213 u86 86),Z1046,Z1046⟩,⟨Z2038,Z5970,Z2038,Z2038⟩,⟨Z2878,Z7179,Z2878,Z2878⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z4262 u90 90) u96 96),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R Z1363 u28 28),(R (R Z5348 u90 90) u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 Z2225 108),(R Z6342 u116 116),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7391,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z652,Z4746,Z652,Z652⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5439 u96 96),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u108 Z2497 108),Z6716,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3385,(R Z7615 u111 111),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3675,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z859,(R Z4951 u90 90),Z859,Z859⟩,⟨Z1914,Z5774,Z1914,Z1914⟩,⟨(R Z2767 u125 125),(R Z6993 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z363 71),Z3860,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1132 7),(R Z5259 u86 86),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2072,Z6054,Z2072,Z2072⟩,⟨(R Z2925 u116 116),(R Z7224 u111 111),(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨Z531,Z4330,Z531,Z531⟩,⟨Z1385,(R Z5376 u90 90),Z1385,Z1385⟩,⟨(R u108 (R u100 Z2286 100) 108),Z6426,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨Z3231,(R Z7446 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R Z701 u94 94),(R Z4798 u90 90),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1720,(R Z5600 u96 96),Z1720,Z1720⟩,⟨(R u121 Z2548 121),(R Z6762 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3441,Z7667,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3722,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R Z938 u20 20),Z5018,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1953,Z5810,Z1953,Z1953⟩,⟨Z2833,(R Z7050 u111 111),Z2833,Z2833⟩⟩,⟨⟨(R u65 Z415 65),(R Z3923 u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1171 71),(R Z5287 u86 86),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2119 121),(R Z6158 u111 111),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2956 121),(R Z7263 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4554,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u93 Z1490 93),(R Z5393 u90 90),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u126 Z2377 126),(R Z6522 u111 111),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u126 Z3293 126),(R Z7491 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4836 u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1753 100),(R Z5619 u96 96),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2610 u116 116),(R Z6841 u28 28),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3501,(R (R Z7738 u28 28) u111 111),Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3519,(R (R Z7745 u28 28) u111 111),(R u1 Z6 1)⟩,⟨(R Z754 u111 111),Z4861,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1758,(R Z5624 u96 96),Z1758,Z1758⟩,⟨Z2619,Z6864,Z2619,Z2619⟩⟩,⟨⟨Z247,Z3739,Z247,Z247⟩,⟨(R u84 Z944 84),Z5036,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1965,Z5823,Z1965,Z1965⟩,⟨Z2842,(R Z7072 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R u65 Z427 65),Z3990,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1191,(R Z5297 u86 86),Z1191,Z1191⟩,⟨(R u121 Z2128 121),Z6178,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7275 u111 111),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z577,Z4586,Z577,Z577⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5398 u90 90),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u126 Z2388 126),(R Z6542 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3317,(R Z7520 u116 116),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3578,(R (R Z7768 u28 28) u116 116),(R u65 Z27 65)⟩,⟨Z785,Z4886,Z785,Z785⟩,⟨Z1817,(R Z5640 u96 96),Z1817,Z1817⟩,⟨(R Z2660 u116 116),Z6893,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z315 7),Z3784,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1008 84),(R (R Z5200 u86 86) u90 90),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1995 7),Z5865,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2864,(R (R Z7135 u28 28) u116 116),Z2864,Z2864⟩⟩,⟨⟨Z461,(R (R Z4190 u86 86) u90 90),Z461,Z461⟩,⟨(R u121 Z1277 121),(R Z5323 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2204,Z6266,Z2204,Z2204⟩,⟨(R u121 Z3046 121),(R Z7357 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z620 u29 29),Z4706,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u93 Z1591 93),(R Z5414 u90 90),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2418,(R Z6646 u116 116),Z2418,Z2418⟩,⟨Z3353,(R Z7589 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3644,(R Z7831 u111 111),(R u65 Z63 65)⟩,⟨(R u1 Z825 1),(R Z4937 u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1894,Z5740,Z1894,Z1894⟩,⟨(R (R Z2740 u54 54) u61 61),Z6939,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z336 7),Z3827,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1077,(R (R Z5236 u86 86) u96 96),Z1077,Z1077⟩,⟨(R Z2055 u36 36),Z5994,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R (R Z2899 u54 54) u64 64),Z7195,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z499,(R Z4282 u90 90),Z499,Z499⟩,⟨Z1370,(R Z5364 u90 90),Z1370,Z1370⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z6362 u28 28),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u108 Z3107 108),Z7412,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z663,(R Z4774 u86 86),Z663,Z663⟩,⟨(R u65 Z1689 65),Z5470,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2509 57),(R Z6738 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3415,(R Z7624 u111 111),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3692,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z883,(R Z4982 u96 96),Z883,Z883⟩,⟨(R Z1923 u69 69),Z5781,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u126 Z2806 126),Z7009,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z368 71),Z3866,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1143 7),(R Z5268 u86 86),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2080,(R Z6094 u116 116),Z2080,Z2080⟩,⟨(R u57 Z2939 57),Z7243,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z543,Z4362,Z543,Z543⟩,⟨Z1391,(R Z5382 u90 90),Z1391,Z1391⟩,⟨(R (R Z2316 u46 46) u61 61),Z6450,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3242,(R Z7452 u28 28),Z3242,Z3242⟩⟩,⟨⟨(R u7 Z707 7),Z4806,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1736 u36 36),(R Z5608 u96 96),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2570,Z6786,Z2570,Z2570⟩,⟨Z3449,(R (R Z7694 u28 28) u111 111),Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3546,(R Z7749 u28 28),(R u1 Z13 1)⟩,⟨Z768,Z4867,Z768,Z768⟩,⟨Z1782,(R Z5628 u96 96),Z1782,Z1782⟩,⟨Z2626,(R Z6875 u111 111),Z2626,Z2626⟩⟩,⟨⟨Z270,Z3756,Z270,Z270⟩,⟨(R u84 Z950 84),Z5042,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1973,Z5837,Z1973,Z1973⟩,⟨Z2851,(R Z7080 u116 116),Z2851,Z2851⟩⟩,⟨⟨Z436,Z4018,Z436,Z436⟩,⟨(R Z1207 u20 20),(R Z5305 u86 86),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6194 u28 28),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3018,(R Z7284 u111 111),Z3018,Z3018⟩⟩,⟨⟨(R u108 Z581 108),Z4610,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5402 u90 90),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u126 Z2394 126),(R (R Z6562 u28 28) u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3322,Z7534,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3610,(R Z7780 u116 116),(R (R u65 Z34 65) u69 69)⟩,⟨Z799,Z4892,Z799,Z799⟩,⟨(R u108 (R u100 Z1849 100) 108),(R Z5644 u96 96),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R Z2664 u116 116),(R Z6898 u111 111),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z320 71),Z3799,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5204 u86 86) u90 90),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u71 Z2010 71),Z5869,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2869,(R Z7155 u111 111),Z2869,Z2869⟩⟩,⟨⟨Z473,(R (R Z4202 u86 86) u96 96),Z473,Z473⟩,⟨(R u30 Z1305 30),(R (R Z5341 u90 90) u96 96),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R Z2213 u44 44),Z6298,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u121 Z3056 121),(R Z7367 u111 111),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z629,(R Z4735 u90 90),Z629,Z629⟩,⟨Z1597,(R Z5432 u96 96),Z1597,Z1597⟩,⟨Z2427,(R Z6666 u116 116),Z2427,Z2427⟩,⟨Z3372,(R (R Z7594 u28 28) u111 111),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3651,Z7836,(R u65 Z67 65)⟩,⟨(R u65 Z845 65),(R Z4943 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1899,Z5745,Z1899,Z1899⟩,⟨(R Z2745 u61 61),(R Z6961 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z340 7),Z3833,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1082,(R (R Z5240 u86 86) u96 96),Z1082,Z1082⟩,⟨(R u100 Z2061 100),(R Z6018 u111 111),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2907,(R Z7205 u28 28),Z2907,Z2907⟩⟩,⟨⟨Z515,(R Z4295 u90 90),Z515,Z515⟩,⟨Z1375,(R Z5369 u90 90),Z1375,Z1375⟩,⟨(R u108 (R u100 Z2279 100) 108),Z6382,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨(R u126 Z3201 126),Z7418,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z680,(R Z4788 u90 90),Z680,Z680⟩,⟨(R u65 Z1698 65),Z5496,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2522 57),(R Z6746 u116 116),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3425,(R Z7641 u116 116),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3710,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z894 84),(R Z4987 u96 96),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1931,Z5794,Z1931,Z1931⟩,⟨(R Z2821 u86 86),Z7021,(R Z2821 u86 86),(R Z2821 u86 86)⟩⟩,⟨⟨Z387,Z3881,Z387,Z387⟩,⟨(R u7 Z1149 7),(R Z5274 u86 86),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2091 57),Z6118,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2947 57),(R Z7250 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z547,(R Z4438 u96 96),Z547,Z547⟩,⟨(R u84 Z1429 84),(R Z5386 u90 90),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2330,Z6490,Z2330,Z2330⟩,⟨(R (R Z3258 u111 111) u125 125),Z7469,(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4828 u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1743,(R Z5612 u96 96),Z1743,Z1743⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6796 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3475,(R Z7716 u116 116),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3551,(R Z7754 u28 28),(R u1 Z17 1)⟩,⟨Z774,Z4871,Z774,Z774⟩,⟨(R Z1790 u36 36),(R Z5632 u96 96),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2635,Z6885,Z2635,Z2635⟩⟩,⟨⟨(R Z295 u69 69),Z3760,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z969,Z5048,Z969,Z969⟩,⟨Z1977,Z5846,Z1977,Z1977⟩,⟨Z2855,Z7102,Z2855,Z2855⟩⟩,⟨⟨Z450,Z4042,Z450,Z450⟩,⟨Z1235,(R Z5312 u86 86),Z1235,Z1235⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6210,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u57 Z3022 57),(R Z7297 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u108 Z587 108),Z4622,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1558,(R Z5406 u90 90),Z1558,Z1558⟩,⟨Z2405,(R Z6590 u111 111),Z2405,Z2405⟩,⟨Z3328,(R Z7550 u116 116),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3618,Z7803,(R u1 Z38 1)⟩,⟨(R Z808 u96 96),Z4899,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z5648 u96 96),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2671,Z6904,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z328 71),Z3805,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5209 u86 86) u96 96),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u71 Z2022 71),Z5958,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2875,Z7166,Z2875,Z2875⟩⟩,⟨⟨(R Z487 u90 90),(R Z4238 u86 86),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1355,(R (R Z5345 u90 90) u96 96),Z1355,Z1355⟩,⟨(R u108 Z2219 108),Z6322,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u121 Z3060 121),Z7382,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u93 Z641 93),Z4742,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u30 Z1609 30),(R Z5436 u96 96),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6710 u116 116),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3380,Z7607,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3670,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z853 65),(R Z4948 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1908,Z5759,Z1908,Z1908⟩,⟨Z2761,(R Z6980 u116 116),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z344 7),Z3854,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u30 Z1090 30),(R (R Z5244 u86 86) u96 96),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u100 Z2069 100),Z6034,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2914,(R Z7217 u28 28),Z2914,Z2914⟩⟩,⟨⟨Z523,(R Z4310 u90 90),Z523,Z523⟩,⟨Z1379,(R Z5373 u90 90),Z1379,Z1379⟩,⟨(R u108 (R u100 Z2283 100) 108),(R Z6410 u28 28),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨(R u126 Z3207 126),Z7437,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z693,(R Z4794 u90 90),Z693,Z693⟩,⟨(R u65 Z1704 65),Z5502,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2542 121),Z6757,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3433,Z7655,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3716,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z928,Z5008,Z928,Z928⟩,⟨(R (R Z1949 u46 46) u54 54),Z5804,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2829,(R Z7043 u28 28),Z2829,Z2829⟩⟩,⟨⟨(R u1 Z398 1),Z3885,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1165 71),(R Z5281 u86 86),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2112 121),Z6138,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2952 121),Z7258,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4462 u96 96),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u93 Z1484 93),(R Z5390 u90 90),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2345 u111 111) u125 125),Z6506,(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,⟨(R (R Z3263 u111 111) u125 125),(R Z7480 u111 111),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4833 u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1750 100),(R Z5616 u96 96),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2605,(R Z6816 u116 116),Z2605,Z2605⟩,⟨Z3495,(R Z7734 u28 28),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3569,(R (R Z7761 u28 28) u116 116),(R u65 Z22 65)⟩,⟨Z779,Z4881,Z779,Z779⟩,⟨(R u100 Z1796 100),(R Z5636 u96 96),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2656,Z6889,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z304 7),Z3776,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1001 84),(R (R (R Z5195 u86 86) u90 90) u96 96),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u7 Z1987 7),Z5860,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2859,(R Z7130 u28 28),Z2859,Z2859⟩⟩,⟨⟨Z455,(R Z4070 u96 96),Z455,Z455⟩,⟨(R u57 Z1251 57),(R Z5318 u90 90),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u108 Z2177 108),Z6230,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u57 Z3032 57),Z7327,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u108 Z591 108),Z4658,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R Z1574 u29 29),(R Z5410 u90 90),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2412,(R Z6622 u116 116),Z2412,Z2412⟩,⟨Z3339,Z7571,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3633,(R Z7824 u111 111),(R u1 Z42 1)⟩,⟨(R u1 Z814 1),(R Z4927 u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1879,(R Z5652 u96 96),Z1879,Z1879⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z6915 u116 116),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨(R u71 Z332 71),Z3821,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u93 Z1060 93),(R Z5214 u86 86),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2044,Z5974,Z2044,Z2044⟩,⟨Z2884,Z7181,Z2884,Z2884⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4263 u90 90) u96 96),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1364 u28 28),(R (R Z5349 u90 90) u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2241 u111 111),Z6346,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7401 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z653,Z4748,Z653,Z653⟩,⟨Z1659,(R Z5440 u96 96),Z1659,Z1659⟩,⟨(R u108 Z2498 108),(R Z6729 u116 116),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3386,(R Z7616 u116 116),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3677,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z864,(R Z4953 u96 96),Z864,Z864⟩,⟨(R Z1919 u69 69),Z5776,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R Z2769 u125 125),(R Z6994 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z364 71),Z3861,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1135 7),(R Z5260 u86 86),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z2073 100),Z6058,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R Z2926 u116 116),(R Z7225 u116 116),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z535,Z4334,Z535,Z535⟩,⟨Z1386,(R Z5377 u90 90),Z1386,Z1386⟩,⟨(R u108 (R u100 Z2288 100) 108),Z6430,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7447 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z702 u94 94),(R Z4800 u96 96),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1729,(R Z5601 u96 96),Z1729,Z1729⟩,⟨(R u121 Z2550 121),Z6764,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3443,Z7668,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3733,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z940 u20 20),Z5020,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1954,Z5816,Z1954,Z1954⟩,⟨Z2834,(R Z7051 u116 116),Z2834,Z2834⟩⟩,⟨⟨(R u65 Z418 65),Z3935,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1172 71),(R Z5288 u86 86),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2121 121),(R Z6162 u116 116),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2957 121),Z7264,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z573,Z4558,Z573,Z573⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5394 u90 90),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u126 Z2380 126),(R Z6526 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u126 Z3301 126),Z7496,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4837 u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1754 100),(R Z5620 u96 96),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2611,(R Z6843 u28 28),Z2611,Z2611⟩,⟨Z3503,(R (R Z7739 u28 28) u116 116),Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3521,(R (R Z7746 u28 28) u116 116),(R u1 Z7 1)⟩,⟨Z758,Z4862,Z758,Z758⟩,⟨Z1763,(R Z5625 u96 96),Z1763,Z1763⟩,⟨Z2620,(R Z6866 u111 111),Z2620,Z2620⟩⟩,⟨⟨Z267,Z3750,Z267,Z267⟩,⟨(R u84 Z945 84),Z5037,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1969,Z5824,Z1969,Z1969⟩,⟨Z2843,Z7075,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z428 65),(R Z3998 u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1197,(R Z5301 u86 86),Z1197,Z1197⟩,⟨Z2131,Z6182,Z2131,Z2131⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7277,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z578,Z4590,Z578,Z578⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5399 u90 90),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u126 Z2390 126),(R Z6546 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3318,(R Z7524 u28 28),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3579,Z7771,(R u65 Z31 65)⟩,⟨Z788,Z4888,Z788,Z788⟩,⟨(R u100 Z1845 100),(R Z5641 u96 96),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R Z2661 u116 116),Z6894,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z316 7),Z3789,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1010 84),(R (R Z5201 u86 86) u90 90),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1996 7),Z5866,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2865,Z7140,Z2865,Z2865⟩⟩,⟨⟨Z462,(R (R Z4191 u86 86) u90 90),Z462,Z462⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5324 u90 90),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2207,(R Z6282 u111 111),Z2207,Z2207⟩,⟨(R u121 Z3047 121),(R (R Z7359 u28 28) u111 111),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z621,Z4722,Z621,Z621⟩,⟨(R u93 Z1592 93),(R Z5415 u90 90),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2423,Z6650,Z2423,Z2423⟩,⟨Z3355,(R Z7590 u28 28),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3645,(R Z7832 u116 116),(R u65 Z64 65)⟩,⟨(R u1 Z827 1),(R (R Z4939 u90 90) u96 96),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1895,Z5741,Z1895,Z1895⟩,⟨(R (R Z2741 u54 54) u61 61),Z6941,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z337 7),Z3828,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u30 Z1078 30),(R (R Z5237 u86 86) u96 96),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u100 Z2057 100),Z5998,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7197,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z500,(R Z4286 u90 90),Z500,Z500⟩,⟨Z1372,(R Z5366 u90 90),Z1372,Z1372⟩,⟨(R u108 Z2274 108),Z6366,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u108 Z3116 108),(R Z7413 u28 28),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u30 Z664 30),(R Z4778 u86 86),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u65 Z1692 65),Z5476,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2512 57),Z6741,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3417,(R Z7625 u116 116),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3696,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z885 u20 20),(R Z4984 u96 96),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1924,Z5786,Z1924,Z1924⟩,⟨(R u126 Z2809 126),Z7016,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z369 71),Z3868,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1145 7),(R Z5269 u86 86),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2083,Z6102,Z2083,Z2083⟩,⟨(R u57 Z2940 57),(R Z7246 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z544,Z4366,Z544,Z544⟩,⟨Z1392,(R Z5383 u90 90),Z1392,Z1392⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6454 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3244,Z7456,Z3244,Z3244⟩⟩,⟨⟨(R u7 Z710 7),Z4807,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1738 u36 36),(R Z5609 u96 96),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2576,Z6788,Z2576,Z2576⟩,⟨Z3469,(R (R Z7695 u28 28) u116 116),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3547,(R (R Z7751 u28 28) u111 111),(R u1 Z14 1)⟩,⟨Z770,Z4868,Z770,Z770⟩,⟨(R Z1787 u36 36),(R Z5629 u96 96),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2629,(R Z6876 u116 116),Z2629,Z2629⟩⟩,⟨⟨Z288,Z3757,Z288,Z288⟩,⟨(R u84 Z952 84),Z5043,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1974,Z5838,Z1974,Z1974⟩,⟨Z2852,(R Z7085 u28 28),Z2852,Z2852⟩⟩,⟨⟨Z440,Z4030,Z440,Z440⟩,⟨(R u84 Z1215 84),(R Z5308 u86 86),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6198,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u57 Z3019 57),(R Z7285 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u108 Z582 108),Z4614,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5403 u90 90),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2402,(R Z6566 u28 28),Z2402,Z2402⟩,⟨Z3323,Z7541,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z35,Z3611,(R Z7788 u111 111),Z35⟩,⟨(R Z805 u96 96),Z4893,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z5645 u96 96),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2665,(R Z6899 u116 116),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z321 71),Z3800,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5205 u86 86) u90 90),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u71 Z2013 71),Z5871,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2872,Z7157,Z2872,Z2872⟩⟩,⟨⟨Z477,(R (R Z4203 u86 86) u96 96),Z477,Z477⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5342 u90 90) u96 96),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2214 u44 44),Z6306,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u121 Z3057 121),Z7372,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u93 Z631 93),Z4736,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1598,(R Z5433 u96 96),Z1598,Z1598⟩,⟨Z2454,(R Z6682 u116 116),Z2454,Z2454⟩,⟨Z3373,(R (R Z7595 u28 28) u116 116),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3661,(R Z7841 u111 111),(R u65 Z68 65)⟩,⟨(R u65 Z847 65),(R Z4945 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1900,Z5750,Z1900,Z1900⟩,⟨Z2748,Z6964,Z2748,Z2748⟩⟩,⟨⟨(R u7 Z341 7),Z3835,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u30 Z1084 30),(R (R Z5241 u86 86) u96 96),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u100 Z2062 100),(R Z6022 u116 116),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2908,Z7208,Z2908,Z2908⟩⟩,⟨⟨Z518,(R Z4298 u90 90),Z518,Z518⟩,⟨Z1376,(R Z5370 u90 90),Z1376,Z1376⟩,⟨(R u108 Z2280 108),(R Z6394 u116 116),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u126 Z3202 126),(R Z7420 u111 111),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z683,(R Z4789 u90 90),Z683,Z683⟩,⟨(R u65 Z1700 65),Z5497,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2535 121),Z6751,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3427,(R Z7645 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3712,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u84 Z906 84),(R Z4988 u96 96),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1937,Z5796,Z1937,Z1937⟩,⟨Z2825,Z7038,Z2825,Z2825⟩⟩,⟨⟨(R u1 Z389 1),Z3882,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1158 71),(R Z5276 u86 86),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2093 57),Z6126,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7252 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z548,(R Z4442 u96 96),Z548,Z548⟩,⟨Z1430,(R Z5387 u90 90),Z1430,Z1430⟩,⟨Z2339,(R Z6494 u28 28),Z2339,Z2339⟩,⟨(R Z3259 u125 125),(R Z7471 u111 111),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4829 u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1744,(R Z5613 u96 96),Z1744,Z1744⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6808 u28 28),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3488,Z7717,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3555,(R (R Z7756 u28 28) u111 111),(R u1 Z18 1)⟩,⟨Z775,Z4874,Z775,Z775⟩,⟨Z1791,(R Z5633 u96 96),Z1791,Z1791⟩,⟨Z2651,Z6886,Z2651,Z2651⟩⟩,⟨⟨(R (R Z296 u69 69) u86 86),Z3762,(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,⟨(R u84 Z997 84),Z5050,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1981 7),Z5852,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2856,(R Z7104 u111 111),Z2856,Z2856⟩⟩,⟨⟨Z452,Z4046,Z452,Z452⟩,⟨(R u57 Z1239 57),(R (R Z5314 u90 90) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2166 108),Z6214,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u57 Z3029 57),Z7302,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u108 Z588 108),Z4630,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1560,(R Z5407 u90 90),Z1560,Z1560⟩,⟨Z2407,(R Z6594 u116 116),Z2407,Z2407⟩,⟨Z3333,Z7551,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3619,Z7818,(R u1 Z39 1)⟩,⟨(R Z809 u96 96),Z4901,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z5649 u96 96),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨Z2677,(R Z6907 u28 28),Z2677,Z2677⟩⟩,⟨⟨(R u71 Z329 71),Z3806,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1023,(R Z5211 u86 86),Z1023,Z1023⟩,⟨(R Z2024 u111 111),Z5962,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2876,Z7175,Z2876,Z2876⟩⟩,⟨⟨Z488,(R Z4254 u90 90),Z488,Z488⟩,⟨Z1358,(R (R Z5346 u90 90) u96 96),Z1358,Z1358⟩,⟨(R u108 Z2223 108),Z6330,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3069,(R Z7389 u111 111),Z3069,Z3069⟩⟩,⟨⟨(R u93 Z644 93),Z4744,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1614,(R Z5437 u96 96),Z1614,Z1614⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6713,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3382,Z7612,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z87,Z3672,Z87,Z87⟩,⟨(R u65 Z854 65),(R Z4949 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1909,Z5762,Z1909,Z1909⟩,⟨Z2764,(R Z6990 u116 116),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z361 71),Z3858,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u30 Z1093 30),(R (R Z5245 u86 86) u96 96),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2070,Z6042,Z2070,Z2070⟩,⟨Z2920,Z7220,Z2920,Z2920⟩⟩,⟨⟨Z525,(R Z4317 u96 96),Z525,Z525⟩,⟨Z1381,(R Z5374 u90 90),Z1381,Z1381⟩,⟨(R u108 Z2284 108),Z6414,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u126 (R (R Z3210 u94 94) u125 125) 126),(R Z7444 u28 28),(R u126 (R (R Z3210 u94 94) u125 125) 126),(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩⟩,⟨⟨Z696,(R Z4795 u90 90),Z696,Z696⟩,⟨Z1706,Z5506,Z1706,Z1706⟩,⟨(R u121 Z2544 121),Z6759,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3437,Z7660,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3718,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z930,Z5015,Z930,Z930⟩,⟨Z1951,Z5806,Z1951,Z1951⟩,⟨Z2830,Z7046,Z2830,Z2830⟩⟩,⟨⟨(R u1 Z401 1),(R Z3911 u90 90),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u71 Z1167 71),(R Z5284 u86 86),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2115 121),Z6142,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2953 121),Z7260,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4465 u96 96),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u93 Z1485 93),(R Z5391 u90 90),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2346 u125 125),Z6510,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R u126 Z3291 126),(R Z7481 u116 116),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4834 u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1751 100),(R Z5617 u96 96),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2607 u116 116),(R Z6839 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3498,(R Z7735 u28 28),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,(R Z7762 u28 28),(R u65 Z23 65)⟩,⟨Z780,Z4882,Z780,Z780⟩,⟨(R u100 Z1797 100),(R Z5637 u96 96),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2657,Z6890,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z305 7),Z3778,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1002 84),(R (R Z5197 u86 86) u90 90),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1990 7),Z5861,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2860,(R Z7131 u28 28),Z2860,Z2860⟩⟩,⟨⟨Z456,Z4082,Z456,Z456⟩,⟨(R Z1256 u29 29),(R Z5319 u90 90),(R Z1256 u29 29),(R Z1256 u29 29)⟩,⟨Z2187,Z6234,Z2187,Z2187⟩,⟨(R u57 Z3033 57),(R Z7329 u111 111),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u108 Z592 108),Z4662,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R Z1577 u29 29),(R Z5411 u90 90),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2413,Z6630,Z2413,Z2413⟩,⟨Z3341,(R Z7578 u28 28),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3635,(R Z7825 u116 116),(R u1 Z44 1)⟩,⟨(R u1 Z817 1),(R Z4932 u86 86),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1885,Z5723,Z1885,Z1885⟩,⟨(R (R Z2692 u20 20) u36 36),(R Z6922 u28 28),(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3823,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u93 Z1064 93),(R Z5217 u86 86),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2050,Z5978,Z2050,Z2050⟩,⟨Z2885,(R Z7185 u111 111),Z2885,Z2885⟩⟩,⟨⟨(R Z492 u90 90),(R Z4270 u90 90),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R Z1365 u28 28),(R (R Z5350 u90 90) u96 96),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 (R u100 Z2270 100) 108),Z6350,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7404,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z654,Z4750,Z654,Z654⟩,⟨(R u1 Z1663 1),(R Z5441 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u108 Z2499 108),Z6732,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3388,Z7617,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3689,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z871,Z4956,Z871,Z871⟩,⟨(R Z1920 u69 69),Z5777,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R Z2770 u125 125),(R Z6995 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z365 71),Z3862,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1137 7),(R Z5264 u86 86),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u100 Z2074 100),(R Z6062 u28 28),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R Z2927 u116 116),Z7231,(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨Z538,Z4338,Z538,Z538⟩,⟨Z1388,(R Z5378 u90 90),Z1388,Z1388⟩,⟨(R u108 Z2291 108),(R Z6438 u111 111),(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7448 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z703 u94 94),Z4802,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1732,(R Z5602 u96 96),Z1732,Z1732⟩,⟨(R u121 Z2551 121),(R Z6777 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3445,Z7672,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3735,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z941 u20 20),Z5023,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1957,Z5817,Z1957,Z1957⟩,⟨Z2836,Z7052,Z2836,Z2836⟩⟩,⟨⟨(R u65 Z421 65),Z3939,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1174 71),(R Z5289 u86 86),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2123 121),Z6166,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2961 121),Z7267,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z574,Z4562,Z574,Z574⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5395 u90 90),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R u126 Z2382 126),Z6530,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R u126 Z3302 126),Z7505,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z742 71),Z4853,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1755,(R Z5621 u96 96),Z1755,Z1755⟩,⟨(R Z2612 u116 116),(R (R Z6845 u28 28) u111 111),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3505,(R Z7740 u28 28),Z3505,Z3505⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38071 ok38071)
