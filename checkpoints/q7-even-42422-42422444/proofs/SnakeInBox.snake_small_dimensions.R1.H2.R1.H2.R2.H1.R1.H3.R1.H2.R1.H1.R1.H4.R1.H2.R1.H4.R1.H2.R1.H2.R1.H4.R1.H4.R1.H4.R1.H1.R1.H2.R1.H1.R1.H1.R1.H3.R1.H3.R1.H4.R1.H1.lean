import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s41569 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293455) (lf 90117) (lf 90117)) (node (lf 1302559) (lf 105562445267008) (lf 1302559) (lf 1302559)) (node (lf 864796144030826654) (lf 9150404814656219037748) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14832804045) (lf 8191327221019652587528) (lf 14832804045) (lf 14832804045))) (node (node (lf 352267) (lf 3162443) (lf 352267) (lf 352267)) (node (lf 15235080355) (lf 131948912394251) (lf 15235080355) (lf 15235080355)) (node (lf 99740291233317385788735498) (lf 8486457137089800208438) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15235326117) (lf 7969903248337021779988) (lf 15235326117) (lf 15235326117))) (node (node (lf 11879587985) (lf 3473785) (lf 11879587985) (lf 11879587985)) (node (lf 792728653582860428) (lf 8486484142194890063896) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12396716473473078771728) (lf 13691076684) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7584194667) (lf 8781695132953935151192) (lf 7584194667) (lf 7584194667))) (node (node (lf 1253401) (lf 810742500255236140) (lf 1253401) (lf 1253401)) (node (lf 3557187605) (lf 9150395803058917769260) (lf 3557187605) (lf 3557187605)) (node (lf 135804653068439) (lf 1008922871877861460) (lf 135804653068439) (lf 135804653068439)) (lf 2023635))) (node (node (node (lf 1138823) (lf 3490077) (lf 1138823) (lf 1138823)) (node (lf 12819095707) (lf 15033171979) (lf 12819095707) (lf 12819095707)) (node (lf 1597507) (lf 12080463924) (lf 1597507) (lf 1597507)) (node (lf 105784551419033653416149022) (lf 8191020978444014092300) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 6346382602072256233604) (lf 3359063) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 10847144907794593103878) (lf 9150359763266782461976) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12249124496039062568972) (lf 9150593966940080570422) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 61029808365639) (lf 8191291199919214952470) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 14161240211) (lf 3506559) (lf 14161240211) (lf 14161240211)) (node (lf 11879702699) (lf 8855211860285916020764) (lf 11879702699) (lf 11879702699)) (node (lf 6107603027) (lf 126458467762266) (lf 6107603027) (lf 6107603027)) (lf 7584210991)) (node (node (lf 88520954929301) (lf 819754097556504628) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015642841239) (lf 864785693569187884) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287332377) (lf 1035945569153761366) (lf 53332287332377) (lf 53332287332377)) (lf 974903))) (node (node (node (lf 4630683653) (lf 3309867) (lf 4630683653) (lf 4630683653)) (node (lf 106113677910173) (lf 1008918476045942860) (lf 106113677910173) (lf 106113677910173)) (node (lf 1459208065340948484) (lf 8265123228703135580212) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 53332690018337) (lf 7969759128750899150860) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1187979) (lf 3440993) (lf 1187979) (lf 1187979)) (node (lf 11879637129) (lf 819738702179123224) (lf 11879637129) (lf 11879637129)) (node (lf 8707854109071898083468) (lf 8265060184905422045248) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 135805189808295) (lf 7969876233336327274528) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 117110136316053) (lf 10201653272) (lf 117110136316053) (lf 117110136316053)) (node (lf 11216124826914795126800) (lf 9150449837458353291292) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12544308436063486623764) (lf 954875278302806092) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 1974385)) (node (node (lf 1269787) (lf 98965375500340) (lf 1269787) (lf 1269787)) (node (lf 8120623129) (lf 8486421102795223040044) (lf 8120623129) (lf 8120623129)) (node (lf 1008925627905638552) (lf 8855473106447699329120) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 16712122600))) (node (node (node (lf 581639) (lf 3162431) (lf 581639) (lf 581639)) (node (lf 8265006124671624773776) (lf 1008923973335646294) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 98531217821735768159698950) (lf 116560447045686) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 123709890896033) (lf 8781343814799604269076) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1140957193) (lf 3285391) (lf 1140957193) (lf 1140957193)) (node (lf 10994736874783047434250) (lf 126454038577176) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 13893198023) (lf 8265123235300205346880) (lf 13893198023) (lf 13893198023)) (node (lf 136905372803303) (lf 7969849220534656024624) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 84023517546404981246148614) (lf 810733704162213916) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 16174686353) (lf 8486484144393913319452) (lf 16174686353) (lf 16174686353)) (node (lf 65427317907527) (lf 1035940071595622476) (lf 65427317907527) (lf 65427317907527)) (lf 132507057660081)) (node (node (lf 10478020867438799962132) (lf 1116992771199516679) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 4362575917) (lf 8486484153190006341676) (lf 4362575917) (lf 4362575917)) (node (lf 122610245066955) (lf 5903633718300100444168) (lf 122610245066955) (lf 122610245066955)) (lf 3227907)))) (node (node (node (node (lf 155659) (lf 3227927) (lf 155659) (lf 155659)) (node (lf 6375612447) (lf 13690830855) (lf 6375612447) (lf 6375612447)) (node (lf 4362592289) (lf 8043645206227906461748) (lf 4362592289) (lf 4362592289)) (node (lf 53332690034775) (lf 5682263784414951669772) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 1400971) (lf 3391821) (lf 1400971) (lf 1400971)) (node (lf 1351717) (lf 1117024658312331376) (lf 1351717) (lf 1351717)) (node (lf 8043708269824413548682) (lf 8043744286519220420662) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906414757) (lf 8191327227616722354196) (lf 15906414757) (lf 15906414757))) (node (node (lf 1204243) (lf 3375485) (lf 1204243) (lf 1204243)) (node (lf 1062946280693858444) (lf 8855446045267516456984) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 132506252353741) (lf 123159530176596) (lf 132506252353741) (lf 132506252353741)) (lf 7584194605)) (node (node (lf 2214797335) (lf 918828887084204043) (lf 2214797335) (lf 2214797335)) (node (lf 93091568025196665124454420) (lf 7822239236948668891180) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798002144061571222) (lf 8855473099850629562452) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1728691))) (node (node (node (lf 1204363) (lf 3277089) (lf 1204363) (lf 1204363)) (node (lf 14966841503) (lf 15436177510) (lf 14966841503) (lf 14966841503)) (node (lf 5570617411) (lf 8265060178308352278580) (lf 5570617411) (lf 5570617411)) (node (lf 123710025162959) (lf 6125012663782550487052) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 7527046286980775231620) (lf 3342681) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12282290339) (lf 7822230218754297856024) (lf 12282290339) (lf 12282290339)) (node (lf 121509793849541) (lf 9150666024534118629430) (lf 121509793849541) (lf 121509793849541)) (node (lf 128108608643271) (lf 6125039693076896153626) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 46731190542357) (lf 702645114081869848) (lf 46731190542357) (lf 46731190542357)) (node (lf 11745452199) (lf 8486313007608072929308) (lf 11745452199) (lf 11745452199)) (node (lf 14430150867) (lf 126458870415456) (lf 14430150867) (lf 14430150867)) (lf 7449960495)) (node (node (lf 119307817394327) (lf 12080701492) (lf 119307817394327) (lf 119307817394327)) (node (lf 135802505322647) (lf 116559775957036) (lf 135802505322647) (lf 135802505322647)) (node (lf 12691900407449987498008) (lf 1117010363385987158) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 16712130791))) (node (node (node (lf 11074084997) (lf 3211569) (lf 11074084997) (lf 11074084997)) (node (lf 88521223381137) (lf 1080976068271767563) (lf 88521223381137) (lf 88521223381137)) (node (lf 14295867589) (lf 1008905279691817012) (lf 14295867589) (lf 14295867589)) (node (lf 1585320401457315872) (lf 8560199054298754662412) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 1695889) (lf 3408231) (lf 1695889) (lf 1695889)) (node (lf 15637815461) (lf 7822284261949826400280) (lf 15637815461) (lf 15637815461)) (node (lf 6376005711) (lf 9150503900445091135552) (lf 6376005711) (lf 6376005711)) (node (lf 9076843046387410583718) (lf 7969786163542802956324) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 6641530511650192507012) (lf 981868290710913048) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 132503030849709) (lf 126454307012636) (lf 132503030849709) (lf 132503030849709)) (node (lf 119311307415701) (lf 8265105227498765598796) (lf 119311307415701) (lf 119311307415701)) (lf 62129722695761)) (node (node (lf 120407194837147) (lf 1116991672963498036) (lf 120407194837147) (lf 120407194837147)) (node (lf 8120705049) (lf 8043735273822407524396) (lf 8120705049) (lf 8120705049)) (node (lf 1794139) (lf 9150666047623862812768) (lf 1794139) (lf 1794139)) (lf 958525))) (node (node (node (lf 1630343) (lf 3350935) (lf 1630343) (lf 1630343)) (node (lf 2617548835) (lf 1117010364392734806) (lf 2617548835) (lf 2617548835)) (node (lf 963883583311200390) (lf 126456051843126) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1013431976714698912) (lf 7010483405318030360596) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 3288473609) (lf 3408241) (lf 3288473609) (lf 3288473609)) (node (lf 1417261) (lf 7822338305145354944536) (lf 1417261) (lf 1417261)) (node (lf 16040714439) (lf 9150566950839874437184) (lf 16040714439) (lf 16040714439)) (node (lf 2040041) (lf 8191327250706466537534) (lf 2040041) (lf 2040041))) (node (node (lf 118207768879251) (lf 10470121500) (lf 118207768879251) (lf 118207768879251)) (node (lf 3691421747) (lf 9150620974244193681436) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151126) (lf 9150666036628746534988) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1085498367919390896)) (node (node (lf 88521223397525) (lf 12885426183) (lf 88521223397525) (lf 88521223397525)) (node (lf 4094009373) (lf 8486511174787770613804) (lf 4094009373) (lf 4094009373)) (node (lf 999920078253867210) (lf 8191029983444245594120) (lf 999920078253867210) (lf 999920078253867210)) (lf 3482023)))) (node (node (node (node (lf 548883) (lf 3162395) (lf 548883) (lf 548883)) (node (lf 4228112407) (lf 14362001415) (lf 4228112407) (lf 4228112407)) (node (lf 4362477601) (lf 8855301945472603127860) (lf 4362477601) (lf 4362477601)) (node (lf 6510338135) (lf 6272559594774731063308) (lf 6510338135) (lf 6510338135))) (node (node (lf 42334217805837) (lf 3211601) (lf 42334217805837) (lf 42334217805837)) (node (lf 1315079681447600132) (lf 85772107743256) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 981897982089117834) (lf 9150548930943806783542) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 129757540286628) (lf 7674566193072293806102) (lf 129757540286628) (lf 129757540286628))) (node (node (lf 10134659219) (lf 3473789) (lf 10134659219) (lf 10134659219)) (node (lf 4228259887) (lf 1080947480969691160) (lf 4228259887) (lf 4228259887)) (node (lf 1080987069898670284) (lf 136353669906516) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 16175177901)) (node (node (lf 5972893719) (lf 981879286095626284) (lf 5972893719) (lf 5972893719)) (node (lf 12148048020) (lf 8855256905078282829868) (lf 12148048020) (lf 12148048020)) (node (lf 1777753) (lf 9150666041026793046100) (lf 1777753) (lf 1777753)) (lf 958517))) (node (node (node (lf 1597587) (lf 3162407) (lf 1597587) (lf 1597587)) (node (lf 18143888220177) (lf 16107233392) (lf 18143888220177) (lf 18143888220177)) (node (lf 15235326147) (lf 8486457135990288580660) (lf 15235326147) (lf 15235326147)) (node (lf 1008928926708973774) (lf 7969687071156861091852) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 647185) (lf 3473755) (lf 647185) (lf 647185)) (node (lf 15503646887) (lf 8486313005409049673752) (lf 15503646887) (lf 15503646887)) (node (lf 130306155323589) (lf 119859653066816) (lf 130306155323589) (lf 130306155323589)) (node (lf 135805324288199) (lf 7453205266386399789082) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 99516071190675) (lf 810731499300257803) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040452263) (lf 100066027552796) (lf 16040452263) (lf 16040452263)) (node (lf 14698602707) (lf 15435907174) (lf 14698602707) (lf 14698602707)) (lf 132507192058063)) (node (node (lf 119307280490633) (lf 954862086377865268) (lf 119307280490633) (lf 119307280490633)) (node (lf 1107989974220161174) (lf 126455380754476) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 136904298930391) (lf 8855446081551400173658) (lf 136904298930391) (lf 136904298930391)) (lf 16577781943))) (node (node (node (lf 13221601413) (lf 3326257) (lf 13221601413) (lf 13221601413)) (node (lf 123705863938193) (lf 963886877818667092) (lf 123705863938193) (lf 123705863938193)) (node (lf 954875284410613892) (lf 1116991671688314932) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 123710025212121) (lf 7969669061156398088212) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 1302663) (lf 3309929) (lf 1302663) (lf 1302663)) (node (lf 127555161342116) (lf 8486367048604578218008) (lf 127555161342116) (lf 127555161342116)) (node (lf 7449731147) (lf 954868681233039424) (lf 7449731147) (lf 7449731147)) (node (lf 66528037642343) (lf 8191210143922015158310) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7822230220957683957892) (lf 1035911486239457304) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953460909) (lf 918820093004709916) (lf 12953460909) (lf 12953460909)) (node (lf 990909030104334484) (lf 8486484170782192386124) (lf 990909030104334484) (lf 990909030104334484)) (lf 13577312605488510795824)) (node (node (lf 14698143899) (lf 12214951990) (lf 14698143899) (lf 14698143899)) (node (lf 12819259547) (lf 8855392013067104190508) (lf 12819259547) (lf 12819259547)) (node (lf 1558297154224275482) (lf 1117024657037197418) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 1933532))) (node (node (node (lf 1188959098322862084) (lf 3195205) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 3422871587) (lf 1117012563684425818) (lf 3422871587) (lf 3422871587)) (node (lf 8486466157489704943750) (lf 7822338321638029361206) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7181492323) (lf 8191075026037589147668) (lf 7181492323) (lf 7181492323))) (node (node (lf 5436219409) (lf 3391859) (lf 5436219409) (lf 5436219409)) (node (lf 26941055082509) (lf 8486421091800106762264) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750412365) (lf 1035933474525855808) (lf 53331750412365) (lf 53331750412365)) (node (lf 61030076801099) (lf 8191327255104513048646) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 100615985488019) (lf 963856091493089308) (lf 100615985488019) (lf 100615985488019)) (node (lf 12148170899) (lf 7084360466799689891884) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881943) (lf 8855401042256591503444) (lf 122610110881943) (lf 122610110881943)) (lf 958547)) (node (node (lf 121506572230805) (lf 954868683447631936) (lf 121506572230805) (lf 121506572230805)) (node (lf 11732417495893667069982) (lf 1035922479409578028) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 999919527894007962) (lf 7305658325498614562824) (lf 999919527894007962) (lf 999919527894007962)) (lf 3227913)))) (node (node (node (node (lf 1138821) (lf 3293467) (lf 1138821) (lf 1138821)) (node (lf 10805829783) (lf 14630838362) (lf 10805829783) (lf 10805829783)) (node (lf 12953567408) (lf 117659824472116) (lf 12953567408) (lf 12953567408)) (node (lf 6376087639) (lf 7305577262904345001996) (lf 6376087639) (lf 6376087639))) (node (node (lf 95118293049477) (lf 3391829) (lf 95118293049477) (lf 95118293049477)) (node (lf 1351813) (lf 7527046284777389129752) (lf 1351813) (lf 1351813)) (node (lf 42336231399437) (lf 8855419040162426601526) (lf 42336231399437) (lf 42336231399437)) (node (lf 61029942616135) (lf 8191102048734865047574) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 10403111059) (lf 3383707) (lf 10403111059) (lf 10403111059)) (node (lf 7449468971) (lf 7084324429206577840156) (lf 7449468971) (lf 7449468971)) (node (lf 1080987069898670224) (lf 14362165334) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 1957999)) (node (node (lf 2214797321) (lf 1080958476085461003) (lf 2214797321) (lf 2214797321)) (node (lf 4228309015) (lf 7822284272944942678060) (lf 4228309015) (lf 4228309015)) (node (lf 66526963769431) (lf 9150566962934502342742) (lf 66526963769431) (lf 66526963769431)) (lf 8121147479))) (node (node (node (lf 872488965) (lf 3309863) (lf 872488965) (lf 872488965)) (node (lf 87045020344130017658339344) (lf 16644137080) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 14161633475) (lf 8265105214304626065460) (lf 14161633475) (lf 14161633475)) (node (lf 1008928926440472734) (lf 7010483400919983849484) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 385055) (lf 3277151) (lf 385055) (lf 385055)) (node (lf 8486322024707295297670) (lf 100065759117336) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8117504253868195217548) (lf 131954281152576) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 127008828350631) (lf 8781388857392947822624) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 86321931657349) (lf 864774695634010119) (lf 86321931657349) (lf 86321931657349)) (node (lf 62126769446957) (lf 105563585773596) (lf 62126769446957) (lf 62126769446957)) (node (lf 14698569875) (lf 16643981418) (lf 14698569875) (lf 14698569875)) (lf 1080995317645164718)) (node (node (lf 972865490711134356) (lf 981883684142137396) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 3691421721) (lf 7822338316140471222316) (lf 3691421721) (lf 3691421721)) (node (lf 123709622493337) (lf 1080983764853407834) (lf 123709622493337) (lf 123709622493337)) (lf 8121147481))) (node (node (node (lf 7231862348606289805445) (lf 3211577) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 123708011454617) (lf 1080980467862077524) (lf 123708011454617) (lf 123708011454617)) (node (lf 12027664488512300269574) (lf 864791191127326774) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 123710025179297) (lf 6272586620770541846548) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1695903) (lf 3441003) (lf 1695903) (lf 1695903)) (node (lf 127555161325704) (lf 116558433779736) (lf 127555161325704) (lf 127555161325704)) (node (lf 14027448523) (lf 8265105220901695832128) (lf 14027448523) (lf 14027448523)) (node (lf 197920146980969) (lf 8560289140584953397286) (lf 197920146980969) (lf 197920146980969))) (node (node (lf 47830836387863) (lf 1116976279532273688) (lf 47830836387863) (lf 47830836387863)) (node (lf 132504104607917) (lf 8043744272225569259548) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232775720983) (lf 8486511192379956658252) (lf 52232775720983) (lf 52232775720983)) (lf 132507192074449)) (node (node (lf 18143888236565) (lf 981884783653765174) (lf 18143888236565) (lf 18143888236565)) (node (lf 12752076954) (lf 963864885371519020) (lf 12752076954) (lf 12752076954)) (node (lf 122610379350219) (lf 5534689829625983565832) (lf 122610379350219) (lf 122610379350219)) (lf 210014640652350))) (node (node (node (lf 10268844169) (lf 3227975) (lf 10268844169) (lf 10268844169)) (node (lf 12013838499) (lf 126453166194790) (lf 12013838499) (lf 12013838499)) (node (lf 58829979623499) (lf 8855355989767643299894) (lf 58829979623499) (lf 58829979623499)) (node (lf 15504007363) (lf 7969786154746709934100) (lf 15504007363) (lf 15504007363))) (node (node (lf 14026940557) (lf 3375481) (lf 14026940557) (lf 14026940557)) (node (lf 97318390292645) (lf 8855392002071987912728) (lf 97318390292645) (lf 97318390292645)) (node (lf 62127843418129) (lf 117661435084876) (lf 62127843418129) (lf 62127843418129)) (node (lf 13355938164705535279146) (lf 8191327257303536304202) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 7895918115861830975622) (lf 1035913685531148316) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466531) (lf 8043591158634331406380) (lf 1466531) (lf 1466531)) (node (lf 122609976631447) (lf 981901274113589332) (lf 122609976631447) (lf 122609976631447)) (lf 811059)) (node (node (lf 990879889489084564) (lf 1008911876090232839) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 106115691372719) (lf 9150666019036560490540) (lf 106115691372719) (lf 106115691372719)) (node (lf 14832853149) (lf 7969849198544423469064) (lf 14832853149) (lf 14832853149)) (lf 3162383))))) (node (node (node (node (node (lf 155653) (lf 3326223) (lf 155653) (lf 155653)) (node (lf 2214846491) (lf 1080969471201902599) (lf 2214846491) (lf 2214846491)) (node (lf 1581121) (lf 105565196386356) (lf 1581121) (lf 1581121)) (node (lf 14832803997) (lf 8781623031379431981064) (lf 14832803997) (lf 14832803997))) (node (node (lf 614411) (lf 3195211) (lf 614411) (lf 614411)) (node (lf 12013887651) (lf 131950724382826) (lf 12013887651) (lf 12013887651)) (node (lf 120410416455883) (lf 954863183674900534) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906709701) (lf 7969930269934786052116) (lf 15906709701) (lf 15906709701))) (node (node (lf 14027071633) (lf 3506553) (lf 14027071633) (lf 14027071633)) (node (lf 1062946280693907620) (lf 981868288764755992) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 123709085573325) (lf 131955086458956) (lf 123709085573325) (lf 123709085573325)) (node (lf 7315742797) (lf 8781695136252470034526) (lf 7315742797) (lf 7315742797))) (node (node (lf 18143619768341) (lf 864785690750451719) (lf 18143619768341) (lf 18143619768341)) (node (lf 4094074917) (lf 7084369473998944649260) (lf 4094074917) (lf 4094074917)) (node (lf 135804116066455) (lf 8855446078252865290324) (lf 135804116066455) (lf 135804116066455)) (lf 2023603))) (node (node (node (lf 1204359) (lf 3522845) (lf 1204359) (lf 1204359)) (node (lf 14966579355) (lf 15033524320) (lf 14966579355) (lf 14966579355)) (node (lf 4765294659) (lf 131953475846196) (lf 4765294659) (lf 4765294659)) (node (lf 123710025195735) (lf 8559955859918876213260) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 7526974222789667537028) (lf 3424599) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 10847144912192639614982) (lf 6715425574329711493144) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12249124497688531337228) (lf 1035927976967716918) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 61029808136231) (lf 8191327228716233981974) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7748434236364146507923) (lf 3539327) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702695) (lf 6715425576528734748700) (lf 11879702695) (lf 11879702695)) (node (lf 6107619411) (lf 14630600794) (lf 6107619411) (lf 6107619411)) (lf 7449960551)) (node (node (lf 84122774184073) (lf 864790093561856052) (lf 84122774184073) (lf 84122774184073)) (node (lf 100617327796375) (lf 8855301941074556616748) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426865689) (lf 8855473100950141190230) (lf 66526426865689) (lf 66526426865689)) (lf 7986798679))) (node (node (node (lf 4630814725) (lf 3457325) (lf 4630814725) (lf 4630814725)) (node (lf 106113677910169) (lf 112157300195339) (lf 106113677910169) (lf 106113677910169)) (node (lf 117111747289283) (lf 8855419039062914973748) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332689952801) (lf 7674638245168773726220) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1187975) (lf 3490145) (lf 1187975) (lf 1187975)) (node (lf 15637815463) (lf 9150404799263056248856) (lf 15637815463) (lf 15637815463)) (node (lf 1695823) (lf 8486421113790339317824) (lf 1695823) (lf 1695823)) (node (lf 9076870068535266394310) (lf 8191237162221244547104) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 117108525670533) (lf 10201686040) (lf 117108525670533) (lf 117108525670533)) (node (lf 11216124835161333678096) (lf 116558702215196) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 12544308434414017740820) (lf 8855392030659290234956) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 62129856913489)) (node (node (lf 10404098780955983101962) (lf 1080962875676033076) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 4362510361) (lf 918828889097732140) (lf 4362510361) (lf 4362510361)) (node (lf 1117012018962530456) (lf 9150621011627589025888) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 16712122584))) (node (node (node (lf 1122439) (lf 3244351) (lf 1122439) (lf 1122439)) (node (lf 8265006124671624741008) (lf 1008923973604081750) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 127007486173379) (lf 117659958689846) (lf 127007486173379) (lf 127007486173379)) (node (lf 123709622460577) (lf 6125039689778361270292) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 2214731789) (lf 3309935) (lf 2214731789) (lf 2214731789)) (node (lf 11611234467) (lf 10201415704) (lf 11611234467) (lf 11611234467)) (node (lf 14966972619) (lf 8486484164185122619456) (lf 14966972619) (lf 14966972619)) (node (lf 16712016103) (lf 8781587024572645507120) (lf 16712016103) (lf 16712016103))) (node (node (lf 84023517546408279848181766) (lf 819740903148535836) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 132504104607889) (lf 981870487788011548) (lf 132504104607889) (lf 132504104607889)) (node (lf 52232641372183) (lf 8855473095452583051340) (lf 52232641372183) (lf 52232641372183)) (lf 132506789224625)) (node (node (lf 10478020867438799962124) (lf 1116992772206690358) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 4362575901) (lf 981879283881033772) (lf 4362575901) (lf 4362575901)) (node (lf 122610245066907) (lf 7305586267904576503816) (lf 122610245066907) (lf 122610245066907)) (lf 3252619)))) (node (node (node (node (lf 286731) (lf 3277079) (lf 286731) (lf 286731)) (node (lf 2080595991) (lf 13691347020) (lf 2080595991) (lf 2080595991)) (node (lf 35738356162593) (lf 8265006135112823734324) (lf 35738356162593) (lf 35738356162593)) (node (lf 6510338139) (lf 5903624713299868942348) (lf 6510338139) (lf 6510338139))) (node (node (lf 1663115) (lf 3457357) (lf 1663115) (lf 1663115)) (node (lf 1315079681447600162) (lf 6346382606463792283672) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 927853687049044106) (lf 8265105215404137693238) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 129757943185604) (lf 8781623037976501747732) (lf 129757943185604) (lf 129757943185604))) (node (node (lf 1543675923) (lf 3391869) (lf 1543675923) (lf 1543675923)) (node (lf 1433647) (lf 9150593950447406153752) (lf 1433647) (lf 1433647)) (node (lf 123709085556881) (lf 126458065109076) (lf 123709085556881) (lf 123709085556881)) (lf 7315497005)) (node (node (lf 48930482233367) (lf 954857688062918700) (lf 48930482233367) (lf 48930482233367)) (node (lf 12148162724) (lf 8043600165833586163756) (lf 12148162724) (lf 12148162724)) (node (lf 9076770979996205891734) (lf 9150621005030519259220) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 135255098540210))) (node (node (node (lf 1335435) (lf 3293473) (lf 1335435) (lf 1335435)) (node (lf 8191210140627843104918) (lf 868363) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13356277955) (lf 918833287144243252) (lf 13356277955) (lf 13356277955)) (node (lf 123710025162911) (lf 6272586616372495335436) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 139275) (lf 3359067) (lf 139275) (lf 139275)) (node (lf 15503515811) (lf 7896017195049270280216) (lf 15503515811) (lf 15503515811)) (node (lf 130305886871749) (lf 112163071557696) (lf 130305886871749) (lf 130305886871749)) (node (lf 128108608643239) (lf 6272613645666841002010) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 46732801155093) (lf 774702707851493400) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819226795) (lf 810733701947621404) (lf 12819226795) (lf 12819226795)) (node (lf 14698586323) (lf 15033253984) (lf 14698586323) (lf 14698586323)) (lf 7449927759)) (node (node (lf 119307280507017) (lf 12080021515) (lf 119307280507017) (lf 119307280507017)) (node (lf 135801968320663) (lf 117659287601196) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622509781) (lf 9150666042126304673878) (lf 123709622509781) (lf 123709622509781)) (lf 16712130775))) (node (node (node (lf 13221568645) (lf 3244337) (lf 13221568645) (lf 13221568645)) (node (lf 106113677893785) (lf 1080976070084001868) (lf 106113677893785) (lf 106113677893785)) (node (lf 117111747289221) (lf 8855446060660679245876) (lf 117111747289221) (lf 117111747289221)) (node (lf 1585320401457250336) (lf 8191327223218675843084) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 1302667) (lf 3457383) (lf 1302667) (lf 1302667)) (node (lf 15637717129) (lf 7896071238244798824472) (lf 15637717129) (lf 15637717129)) (node (lf 7449747535) (lf 8043735284817523802176) (lf 7449747535) (lf 7449747535)) (node (lf 9076870068535266164902) (lf 8781541981979301953572) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7822122132367603810436) (lf 1008889885857349639) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12953460911) (lf 10469851164) (lf 12953460911) (lf 12953460911)) (node (lf 990910679573217476) (lf 963882477557563468) (lf 990910679573217476) (lf 990910679573217476)) (lf 62129454063665)) (node (node (lf 10537361555) (lf 864791193073483830) (lf 10537361555) (lf 10537361555)) (node (lf 1405158271735988248) (lf 8265096202707324796972) (lf 1405158271735988248) (lf 1405158271735988248)) (node (lf 52232909840411) (lf 1080990361923174502) (lf 52232909840411) (lf 52232909840411)) (lf 892989))) (node (node (node (lf 1122313) (lf 3408193) (lf 1122313) (lf 1122313)) (node (lf 2885984291) (lf 1080983764853276679) (lf 2885984291) (lf 2885984291)) (node (lf 1035941177349128326) (lf 12214681654) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1013431976446263456) (lf 7453205263087864905748) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 5435957257) (lf 3457393) (lf 5435957257) (lf 5435957257)) (node (lf 26941055131685) (lf 7896125281440327368728) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040845519) (lf 1008911876761583680) (lf 16040845519) (lf 16040845519)) (node (lf 16712081641) (lf 8191291225207982391364) (lf 16712081641) (lf 16712081641))) (node (node (lf 100615985504407) (lf 954848891969896476) (lf 100615985504407) (lf 100615985504407)) (node (lf 12282405043) (lf 1080949679992946716) (lf 12282405043) (lf 12282405043)) (node (lf 119311441748167) (lf 8043744303011894837332) (lf 119311441748167) (lf 119311441748167)) (lf 1085498367650955440)) (node (node (lf 88521223397517) (lf 12886007872) (lf 88521223397517) (lf 88521223397517)) (node (lf 1564735) (lf 1008900881645305900) (lf 1564735) (lf 1564735)) (node (lf 999920078253867162) (lf 7674566185375712411656) (lf 999920078253867162) (lf 999920078253867162)) (lf 3514795)))) (node (node (node (node (lf 548899) (lf 3195163) (lf 548899) (lf 548899)) (node (lf 6375596055) (lf 14362402902) (lf 6375596055) (lf 6375596055)) (node (lf 11806208975238779502624) (lf 9150449850652492824628) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 53332690001951) (lf 6493920523659648335884) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 95118293082253) (lf 3244369) (lf 95118293082253) (lf 95118293082253)) (node (lf 1351843) (lf 9150287705672744402968) (lf 1351843) (lf 1351843)) (node (lf 1679437) (lf 8265123229802647207990) (lf 1679437) (lf 1679437)) (node (lf 129757942939812) (lf 7969714098252183502870) (lf 129757942939812) (lf 129757942939812))) (node (node (lf 10403094675) (lf 3506557) (lf 10403094675) (lf 10403094675)) (node (lf 7449485359) (lf 1116976278525526040) (lf 7449485359) (lf 7449485359)) (node (lf 1008921229322190992) (lf 119861129461846) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 1941709)) (node (node (lf 2214797333) (lf 1008900883859898412) (lf 2214797333) (lf 2214797333)) (node (lf 1499191) (lf 9150404810258172526636) (lf 1499191) (lf 1499191)) (node (lf 53332287348821) (lf 8486484176279750525014) (lf 53332287348821) (lf 53332287348821)) (lf 2023543))) (node (node (node (lf 1597603) (lf 3211559) (lf 1597603) (lf 1597603)) (node (lf 53328528777241) (lf 16107044875) (lf 53328528777241) (lf 53328528777241)) (node (lf 13624729795) (lf 8855392017465150701620) (lf 13624729795) (lf 13624729795)) (node (lf 8265145767599913156766) (lf 6125039685380314759180) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 385035) (lf 3490139) (lf 385035) (lf 385035)) (node (lf 100617059360931) (lf 8855247886883911794712) (lf 100617059360931) (lf 100617059360931)) (node (lf 114912724033677) (lf 123158187999296) (lf 114912724033677) (lf 114912724033677)) (node (lf 128108608413863) (lf 7969714100451206758426) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 117108257235091) (lf 810731505138958360) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040583343) (lf 819740901202378780) (lf 16040583343) (lf 16040583343)) (node (lf 14430134467) (lf 131956831289446) (lf 14430134467) (lf 14430134467)) (lf 132507192058031)) (node (node (lf 119307817394313) (lf 963869285364187188) (lf 119307817394313) (lf 119307817394313)) (node (lf 1107986125593821334) (lf 11543593004) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123709622509721) (lf 1035947768177016922) (lf 123709622509721) (lf 123709622509721)) (lf 16577650871))) (node (node (node (lf 11074183301) (lf 3424565) (lf 11074183301) (lf 11074183301)) (node (lf 123708011454621) (lf 1008922873824018516) (lf 123708011454621) (lf 123708011454621)) (node (lf 1630279) (lf 9150666023434607001652) (lf 1630279) (lf 1630279)) (node (lf 123710025212113) (lf 8191029990041315360788) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 1433735) (lf 3342697) (lf 1433735) (lf 1433735)) (node (lf 1044931881714614408) (lf 864774698452910104) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 6375989319) (lf 8855392024062220468288) (lf 6375989319) (lf 6375989319)) (node (lf 197919610052710) (lf 8191246172719034187814) (lf 197919610052710) (lf 197919610052710))) (node (node (lf 7822230220957885309060) (lf 1035911486507892760) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11879686289) (lf 954848890023739420) (lf 11879686289) (lf 11879686289)) (node (lf 990910679573102740) (lf 981896876067078220) (lf 990910679573102740) (lf 990910679573102740)) (lf 13577312604388730732592)) (node (node (lf 14698111123) (lf 954863185621057590) (lf 14698111123) (lf 14698111123)) (node (lf 12819194011) (lf 9150539918246993887276) (lf 12819194011) (lf 12819194011)) (node (lf 1558297154224209946) (lf 666609718516678668) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 7986864223))) (node (node (node (lf 1188963496369373188) (lf 3227973) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 6644097059) (lf 1035951068926492768) (lf 6644097059) (lf 6644097059)) (node (lf 1663051) (lf 8265060179407863906358) (lf 1663051) (lf 1663051)) (node (lf 1892579) (lf 8781370836397368541204) (lf 1892579) (lf 1892579))) (node (node (lf 9731940489) (lf 3424627) (lf 9731940489) (lf 9731940489)) (node (lf 90673421238059478307651596) (lf 918817893981454360) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 62128917192783) (lf 8855473088855513284672) (lf 62128917192783) (lf 62128917192783)) (node (lf 61030076604459) (lf 8560289158177139441734) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 118209782145171) (lf 981870490002604060) (lf 118209782145171) (lf 118209782145171)) (node (lf 1499315) (lf 98967589650476) (lf 1499315) (lf 1499315)) (node (lf 135804250415303) (lf 9150548947436481200212) (lf 135804250415303) (lf 135804250415303)) (lf 974947)) (node (node (lf 88521223348365) (lf 963875882433953856) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953575607) (lf 8855473077860397006892) (lf 12953575607) (lf 12953575607)) (node (lf 15101305051) (lf 7453232278088559411208) (lf 15101305051) (lf 15101305051)) (lf 3260681)))) (node (node (node (node (lf 1204357) (lf 3375389) (lf 1204357) (lf 1204357)) (node (lf 12819112095) (lf 14630871130) (lf 12819112095) (lf 12819112095)) (node (lf 12953567392) (lf 119858847760436) (lf 12953567392) (lf 12953567392)) (node (lf 6376087583) (lf 7453151215494289850380) (lf 6376087583) (lf 6376087583))) (node (node (lf 112710479093893) (lf 3424597) (lf 112710479093893) (lf 112710479093893)) (node (lf 1368103) (lf 8043555118842196099096) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 9150566945342316298294) (lf 44535388872717) (lf 44535388872717)) (node (lf 61029942616103) (lf 8781415873493153955862) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 12013723795) (lf 3408255) (lf 12013723795) (lf 12013723795)) (node (lf 4228243495) (lf 94568469331996) (lf 4228243495) (lf 4228243495)) (node (lf 1080987069898653840) (lf 131955757547606) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 62129856929895)) (node (node (lf 48930482233353) (lf 1080958477897957420) (lf 48930482233353) (lf 48930482233353)) (node (lf 3691307031) (lf 8043645201829859950636) (lf 3691307031) (lf 3691307031)) (node (lf 53332287348761) (lf 8486511197877514797142) (lf 53332287348761) (lf 53332287348761)) (lf 8121147447))) (node (node (node (lf 1409359877) (lf 3326247) (lf 1409359877) (lf 1409359877)) (node (lf 87046200935750735069642768) (lf 963882479772155980) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15235375299) (lf 8486466143189543338036) (lf 15235375299) (lf 15235375299)) (node (lf 1004422578034032798) (lf 7453205258689818394636) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 647199) (lf 3318163) (lf 647199) (lf 647199)) (node (lf 11879637157) (lf 7822239225953552613400) (lf 11879637157) (lf 11879637157)) (node (lf 8707800064226900869260) (lf 136352327729216) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 135805726941383) (lf 7969786161343779700768) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 99516339658901) (lf 864774700399067160) (lf 99516339658901) (lf 99516339658901)) (node (lf 62125695672337) (lf 8486367050803601473564) (lf 62125695672337) (lf 62125695672337)) (node (lf 1744981) (lf 136355548954736) (lf 1744981) (lf 1744981)) (lf 131957436039342)) (node (node (lf 972861642219094152) (lf 1008905281906409524) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8120623157) (lf 7896125292435443646508) (lf 8120623157) (lf 8120623157)) (node (lf 136903762026649) (lf 1117012562409242714) (lf 136903762026649) (lf 136903762026649)) (lf 8121032793))) (node (node (node (lf 73735) (lf 3227961) (lf 73735) (lf 73735)) (node (lf 7084274890716363292816) (lf 1080980468130512980) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 12027736546106338197510) (lf 8855301946572114755638) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 123710025113761) (lf 7010456383720266088468) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1695919) (lf 3457387) (lf 1695919) (lf 1695919)) (node (lf 1400875) (lf 117657945423896) (lf 1400875) (lf 1400875)) (node (lf 14027448519) (lf 8486466149786613104704) (lf 14027448519) (lf 14027448519)) (node (lf 16175145191) (lf 8781650069469870669862) (lf 16175145191) (lf 16175145191))) (node (node (lf 47832447000599) (lf 1116976279800709144) (lf 47832447000599) (lf 47832447000599)) (node (lf 132503030833297) (lf 8265105201110486532124) (lf 132503030833297) (lf 132503030833297)) (node (lf 48934106488855) (lf 1008918473831350348) (lf 48934106488855) (lf 48934106488855)) (lf 132507192074417)) (node (node (lf 18143888236557) (lf 1008906381149601846) (lf 18143888236557) (lf 18143888236557)) (node (lf 11946770586) (lf 8855401020266358947884) (lf 11946770586) (lf 11946770586)) (node (lf 122610379350171) (lf 5903624711100845686792) (lf 122610379350171) (lf 122610379350171)) (lf 210014640521278))) (node (node (node (lf 684626317392527492) (lf 3260743) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 15235063971) (lf 1117019160485757030) (lf 15235063971) (lf 15235063971)) (node (lf 58829979639883) (lf 9150503894947532996662) (lf 58829979639883) (lf 58829979639883)) (node (lf 15504007331) (lf 7969885233938512265236) (lf 15504007331) (lf 15504007331))) (node (node (lf 10805715081) (lf 3408249) (lf 10805715081) (lf 10805715081)) (node (lf 97318390292621) (lf 9150539907251877609496) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396644407632502292496) (lf 119860458373196) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 13355929156955920744490) (lf 8191327260602071187536) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 7896026202252887867526) (lf 85770967531548) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1466515) (lf 8486313016404165951532) (lf 1466515) (lf 1466515)) (node (lf 118211661586583) (lf 8855419056655101018196) (lf 118211661586583) (lf 118211661586583)) (lf 679987)) (node (node (lf 990879889489084556) (lf 1008911878707740736) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 106115691372703) (lf 100067638165556) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101305045) (lf 8191246156226359771144) (lf 15101305045) (lf 15101305045)) (lf 3211535))))) (node (node (node (node (node (lf 286725) (lf 3162391) (lf 286725) (lf 286725)) (node (lf 2214846487) (lf 1080969473014235200) (lf 2214846487) (lf 2214846487)) (node (lf 4362592317) (lf 7527136372163099492404) (lf 4362592317) (lf 4362592317)) (node (lf 14832738461) (lf 8560289124092278980616) (lf 14832738461) (lf 14832738461))) (node (node (lf 1155211) (lf 3244363) (lf 1155211) (lf 1155211)) (node (lf 15235113123) (lf 136347495776263) (lf 15235113123) (lf 15235113123)) (node (lf 120410282221763) (lf 8855392018564662329398) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906709669) (lf 8191291198819703324692) (lf 15906709669) (lf 15906709669))) (node (node (lf 14027202705) (lf 3187075) (lf 14027202705) (lf 14027202705)) (node (lf 1062946280693907596) (lf 8855419023669752184856) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 132505178595533) (lf 136353133035596) (lf 132505178595533) (lf 132505178595533)) (lf 7315742765)) (node (node (lf 1677910037) (lf 11543085067) (lf 1677910037) (lf 1677910037)) (node (lf 4094074901) (lf 100067101294636) (lf 4094074901) (lf 4094074901)) (node (lf 9076798002144061571270) (lf 9150593983432754987092) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1859795))) (node (node (node (lf 1335431) (lf 3178785) (lf 1335431) (lf 1335431)) (node (lf 12819095703) (lf 15436144742) (lf 12819095703) (lf 12819095703)) (node (lf 5033730115) (lf 136351522422836) (lf 5033730115) (lf 5033730115)) (node (lf 123710025195727) (lf 8781316788803793485836) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 7527046280383705464964) (lf 3490135) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 10847144912193109417990) (lf 98966247473176) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 114912724082885) (lf 9150620988537844842550) (lf 114912724082885) (lf 114912724082885)) (node (lf 108203214782563847118798918) (lf 8781623039076013375510) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1220629) (lf 1105931) (lf 1220629) (lf 1220629)) (node (lf 12819243183) (lf 7084360458003596869660) (lf 12819243183) (lf 12819243183)) (node (lf 5839151123) (lf 131956025983066) (lf 5839151123) (lf 5839151123)) (lf 61030076833871)) (node (node (lf 119307280507029) (lf 864790093830291508) (lf 119307280507029) (lf 119307280507029)) (node (lf 105015642742935) (lf 9150449846254446313516) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769369) (lf 9150621006130030886998) (lf 66526963769369) (lf 66526963769369)) (lf 7986798647))) (node (node (node (lf 9463472261) (lf 3522861) (lf 9463472261) (lf 9463472261)) (node (lf 123705863954585) (lf 112159515033676) (lf 123705863954585) (lf 123705863954585)) (node (lf 13758931139) (lf 9150566944242804670516) (lf 13758931139) (lf 13758931139)) (node (lf 53332287299617) (lf 7969786150348663422988) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1302673) (lf 3514795) (lf 1302673) (lf 1302673)) (node (lf 15637733513) (lf 105563317338136) (lf 15637733513) (lf 15637733513)) (node (lf 5436465227) (lf 918839884214009920) (lf 5436465227) (lf 5436465227)) (node (lf 9076870068535266394278) (lf 8191327234213792120864) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 117110136348821) (lf 954846692946640920) (lf 117110136348821) (lf 117110136348821)) (node (lf 11216124835161333661712) (lf 117658213859356) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 12544308436063486509076) (lf 9150539935839179931724) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 62129856913457)) (node (node (lf 10404368998033136959498) (lf 1080962875944468532) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 8120705077) (lf 8855355984270085161004) (lf 8120705077) (lf 8120705077)) (node (lf 1117015867454570648) (lf 1080987063388291168) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 136905708339416))) (node (node (node (lf 1237127) (lf 3277119) (lf 1237127) (lf 1237127)) (node (lf 8265006124671490523280) (lf 1035945571099918422) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 127008023044291) (lf 119858981978166) (lf 127008023044291) (lf 127008023044291)) (node (lf 1013431976714764496) (lf 6272613642368306118676) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 3288473613) (lf 3342703) (lf 3288473613) (lf 3288473613)) (node (lf 11745452195) (lf 131951596797976) (lf 11745452195) (lf 11745452195)) (node (lf 16040714443) (lf 981890278997311552) (lf 16040714443) (lf 16040714443)) (node (lf 16712081641) (lf 8191327243009885143088) (lf 16712081641) (lf 16712081641))) (node (node (lf 84023517546408279781031942) (lf 864776899690758172) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8855301943827497320592) (lf 1008892085552283676) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 65426780905495) (lf 1080976068272013388) (lf 65426780905495) (lf 65426780905495)) (lf 1085498367919587536)) (node (node (lf 10478020865789331144716) (lf 1116992771199516683) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4094074925) (lf 8855419034664868462636) (lf 4094074925) (lf 4094074925)) (node (lf 122610245001371) (lf 7674521149379438624776) (lf 122610245001371) (lf 122610245001371)) (lf 3318163)))) (node (node (node (node (lf 548875) (lf 3293463) (lf 548875) (lf 548875)) (node (lf 4228112411) (lf 14228185172) (lf 4228112411) (lf 4228112411)) (node (lf 4362575921) (lf 8486367063997741006900) (lf 4362575921) (lf 4362575921)) (node (lf 53332690034719) (lf 6051198665889813790732) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 1155085) (lf 3490125) (lf 1155085) (lf 1155085)) (node (lf 1315075282931302404) (lf 6641530511643681980440) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 981897982156300426) (lf 8486466144289054965814) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 129757943185572) (lf 8781695095570539806740) (lf 129757943185572) (lf 129757943185572))) (node (node (lf 1812127763) (lf 3416479) (lf 1812127763) (lf 1812127763)) (node (lf 3288719403) (lf 1035911484293300248) (lf 3288719403) (lf 3288719403)) (node (lf 132505178579089) (lf 14227947604) (lf 132505178579089) (lf 132505178579089)) (lf 1974509)) (node (node (lf 1677910025) (lf 954857688331354156) (lf 1677910025) (lf 1677910025)) (node (lf 12148162708) (lf 8264961094718503436332) (lf 12148162708) (lf 12148162708)) (node (lf 9076798002144061472918) (lf 1080980466318524500) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 991349))) (node (node (node (lf 1597579) (lf 3326241) (lf 1597579) (lf 1597579)) (node (lf 1318945) (lf 1138794) (lf 1318945) (lf 1318945)) (node (lf 13624713411) (lf 8855355988668131672116) (lf 13624713411) (lf 13624713411)) (node (lf 122610245099727) (lf 7010456379322219577356) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 253969) (lf 3391835) (lf 253969) (lf 253969)) (node (lf 12282355879) (lf 8043591147639215128600) (lf 12282355879) (lf 12282355879)) (node (lf 112713566560397) (lf 116561118134336) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407277777095) (lf 6493974574551758274586) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 46732801187861) (lf 810731499300257799) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040452267) (lf 8855247889082935050268) (lf 16040452267) (lf 16040452267)) (node (lf 14295916739) (lf 131956428636256) (lf 14295916739) (lf 14295916739)) (lf 7449927727)) (node (node (lf 88520954912905) (lf 12080734260) (lf 88520954912905) (lf 88520954912905)) (node (lf 855784546461073558) (lf 119858310889516) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 136903762043093) (lf 8486511200076538052698) (lf 136903762043093) (lf 136903762043093)) (lf 16712130743))) (node (node (node (lf 10000375941) (lf 3260721) (lf 10000375941) (lf 10000375941)) (node (lf 123705863938201) (lf 1117004867103031372) (lf 123705863938201) (lf 123705863938201)) (node (lf 13758931077) (lf 9150593965840568942644) (lf 13758931077) (lf 13758931077)) (node (lf 12986944728738332016672) (lf 5903633724897170210836) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 1433739) (lf 3178857) (lf 1433739) (lf 1433739)) (node (lf 15637815433) (lf 8043645190834743672856) (lf 15637815433) (lf 15637815433)) (node (lf 5302214727) (lf 8265096213702441074752) (lf 5302214727) (lf 5302214727)) (node (lf 9076870067985174806694) (lf 8781587017975575740452) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7822230220957885309074) (lf 1008889888475185176) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16174686383) (lf 131951865233436) (lf 16174686383) (lf 16174686383)) (node (lf 990910679573217428) (lf 8855401037858544992332) (lf 990910679573217428) (lf 990910679573217428)) (lf 13577312605488510992464)) (node (node (lf 120407060603027) (lf 12214919222) (lf 120407060603027) (lf 120407060603027)) (node (lf 1405189058732671000) (lf 8486457131592242069548) (lf 1405189058732671000) (lf 1405189058732671000)) (node (lf 50033349713947) (lf 1117019159479009382) (lf 50033349713947) (lf 50033349713947)) (lf 208914994790460))) (node (node (node (lf 9739988966106397196292) (lf 3522881) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3422855203) (lf 1080983764853276683) (lf 3422855203) (lf 3422855203)) (node (lf 1035945575395639430) (lf 131953610063926) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1013430876934635680) (lf 7674566191972782178324) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 3288604689) (lf 3482023) (lf 3288604689) (lf 3288604689)) (node (lf 26941055131661) (lf 8043699234030272217112) (lf 26941055131661) (lf 26941055131661)) (node (lf 8781650092566125297862) (lf 8855446067257749012544) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 61030211084387) (lf 8191327254005001420868) (lf 61030211084387) (lf 61030211084387))) (node (node (lf 118208171548823) (lf 954848892238331932) (lf 118208171548823) (lf 118208171548823)) (node (lf 1482931) (lf 1116978477548781596) (lf 1482931) (lf 1482931)) (node (lf 122610110881991) (lf 8265105231896812109908) (lf 122610110881991) (lf 122610110881991)) (lf 1085497268139327664)) (node (node (lf 121506840682651) (lf 12885426187) (lf 121506840682651) (lf 121506840682651)) (node (lf 4362592311) (lf 8855446056262632734764) (lf 4362592311) (lf 4362592311)) (node (lf 999920078253801626) (lf 7969714090555602108424) (lf 999920078253801626) (lf 999920078253801626)) (lf 3178761)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244315) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6375858207) (lf 14362001419) (lf 6375858207) (lf 6375858207)) (node (lf 106115691323553) (lf 112162266251316) (lf 106115691323553) (lf 106115691323553)) (node (lf 6510338127) (lf 7010429357724455305228) (lf 6510338127) (lf 6510338127))) (node (node (lf 112710479126669) (lf 3342673) (lf 112710479126669) (lf 112710479126669)) (node (lf 1417381) (lf 6641602569237720039448) (lf 1417381) (lf 1417381)) (node (lf 44535388921925) (lf 8486484158687564480566) (lf 44535388921925) (lf 44535388921925)) (node (lf 1892455) (lf 8781370837496880168982) (lf 1892455) (lf 1892455))) (node (node (lf 12013707411) (lf 3539325) (lf 12013707411) (lf 12013707411)) (node (lf 3154468903) (lf 9150666008041444212760) (lf 3154468903) (lf 3154468903)) (node (lf 1080978823360118928) (lf 123159664394326) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 1941677)) (node (node (lf 1677893641) (lf 94567328989228) (lf 1677893641) (lf 1677893641)) (node (lf 4228309043) (lf 105564659515436) (lf 4228309043) (lf 4228309043)) (node (lf 66526426882133) (lf 981902373625217110) (lf 66526426882133) (lf 66526426882133)) (lf 991351))) (node (node (node (lf 7158066364012550996100) (lf 3227943) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 53330676293661) (lf 16107266160) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161600707) (lf 9150539922645040398388) (lf 14161600707) (lf 14161600707)) (node (lf 1008928926708973726) (lf 6272613637970259607564) (lf 1008928926708973726) (lf 1008928926708973726))) (node (node (lf 647179) (lf 3162463) (lf 647179) (lf 647179)) (node (lf 127005875298467) (lf 9150395792063801491480) (lf 127005875298467) (lf 127005875298467)) (node (lf 121509793800333) (lf 126456722931776) (lf 121509793800333) (lf 121509793800333)) (node (lf 131407143526599) (lf 8781370839695903424538) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 117108525670547) (lf 819738704125280280) (lf 117108525670547) (lf 117108525670547)) (node (lf 8781505959783715651750) (lf 8855256896282189807644) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134419) (lf 136354877866086) (lf 14430134419) (lf 14430134419)) (lf 131957436235982)) (node (node (lf 720660063086346376) (lf 963869285632622644) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1107989974220062870) (lf 131952938975276) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 136903762043033) (lf 8855473103149164445786) (lf 136903762043033) (lf 136903762043033)) (lf 2039929))) (node (node (node (lf 13221666949) (lf 3522869) (lf 13221666949) (lf 13221666949)) (node (lf 106113677861009) (lf 1008922874092453972) (lf 106113677861009) (lf 106113677861009)) (node (lf 56630687883331) (lf 105565330604086) (lf 56630687883331) (lf 56630687883331)) (node (lf 123710025212065) (lf 8781325800401094754324) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 1695879) (lf 3359083) (lf 1695879) (lf 1695879)) (node (lf 127554490237064) (lf 8855301930079440338968) (lf 127554490237064) (lf 127554490237064)) (node (lf 7449731143) (lf 9150539929242110165056) (lf 7449731143) (lf 7449731143)) (node (lf 197920146923622) (lf 8191291208715307974694) (lf 197920146923622) (lf 197920146923622))) (node (node (lf 1237015) (lf 83569997447175) (lf 1237015) (lf 1237015)) (node (lf 16174686381) (lf 8855392004271011168284) (lf 16174686381) (lf 16174686381)) (node (lf 1761367) (lf 8855419052257054507084) (lf 1761367) (lf 1761367)) (lf 132507192107241)) (node (node (lf 8043492070650799079562) (lf 963870384875814966) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12752142506) (lf 8043744281021662281772) (lf 12752142506) (lf 12752142506)) (node (lf 1558295504352788506) (lf 1071971068376105040) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 7449862207))) (node (node (node (lf 1188963496839159814) (lf 3162439) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 11208532131) (lf 1080987065200279648) (lf 11208532131) (lf 11208532131)) (node (lf 50033081294923) (lf 8486421108292781178934) (lf 50033081294923) (lf 50033081294923)) (node (lf 1859779) (lf 8781388850795878055956) (lf 1859779) (lf 1859779))) (node (node (lf 10805715085) (lf 3506547) (lf 10805715085) (lf 10805715085)) (node (lf 90673421238057828838834188) (lf 9150503878454858579992) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 62128917192781) (lf 1080969471202246720) (lf 62128917192781) (lf 62128917192781)) (node (lf 13355938164705535475786) (lf 8781650087062056714310) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 118209782210711) (lf 1008892087766876188) (lf 118209782210711) (lf 118209782210711)) (node (lf 12282388643) (lf 7527082324569524437036) (lf 12282388643) (lf 12282388643)) (node (lf 119311441649815) (lf 8265123246295321624660) (lf 119311441649815) (lf 119311441649815)) (lf 974931)) (node (node (lf 121506840682645) (lf 981890280943468608) (lf 121506840682645) (lf 121506840682645)) (node (lf 12953575599) (lf 1080958476085968940) (lf 12953575599) (lf 12953575599)) (node (lf 14832853205) (lf 8191102041038283653128) (lf 14832853205) (lf 14832853205)) (lf 3293449)))) (node (node (node (node (lf 1335429) (lf 3391773) (lf 1335429) (lf 1335429)) (node (lf 14966595743) (lf 15033171975) (lf 14966595743) (lf 14966595743)) (node (lf 106115624206496) (lf 123157382692916) (lf 106115624206496) (lf 106115624206496)) (node (lf 6376054863) (lf 7674512144379207122956) (lf 6376054863) (lf 6376054863))) (node (node (lf 112711552835717) (lf 3490133) (lf 112711552835717) (lf 112711552835717)) (node (lf 56628540203047) (lf 8264916047727113371672) (lf 56628540203047) (lf 56628540203047)) (node (lf 12249124497688531386436) (lf 1008906379203444790) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 65427989127239) (lf 8191210135125922136086) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 14161207443) (lf 3441023) (lf 14161207443) (lf 14161207443)) (node (lf 7449468967) (lf 7895981168451274506268) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 136353804124246) (lf 1728595) (lf 1728595)) (lf 7584211051)) (node (node (lf 5972959257) (lf 1116987274916986924) (lf 5972959257) (lf 5972959257)) (node (lf 34638307581975) (lf 8265006130714777223212) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882073) (lf 1008923971389489238) (lf 66526426882073) (lf 66526426882073)) (lf 974951))) (node (node (node (lf 2483101701) (lf 3162411) (lf 2483101701) (lf 2483101701)) (node (lf 87046201075363972919820304) (lf 981896878281670732) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8338874188302428700867) (lf 963869283418030132) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1843297) (lf 7969714092754625363980) (lf 1843297) (lf 1843297))) (node (node (lf 647215) (lf 3375457) (lf 647215) (lf 647215)) (node (lf 11208532105) (lf 8043600154838469885976) (lf 11208532105) (lf 11208532105)) (node (lf 8707854109071898132620) (lf 7822338327135587500096) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 135805726941351) (lf 7969849211738563002400) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 117108525703317) (lf 864774695634010123) (lf 117108525703317) (lf 117108525703317)) (node (lf 11215908654132681342992) (lf 864776897476165660) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48933972254741) (lf 8265096220299510841420) (lf 48933972254741) (lf 48933972254741)) (lf 1080995317645164718)) (node (node (lf 972865490711134344) (lf 1035926879402246196) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4362526745) (lf 8043699245025388494892) (lf 4362526745) (lf 4362526745)) (node (lf 136904298930329) (lf 9150666044325327929434) (lf 136904298930329) (lf 136904298930329)) (lf 13872496543863466164312))) (node (node (node (lf 188423) (lf 3277113) (lf 188423) (lf 188423)) (node (lf 8264866511433774596240) (lf 1117009264881107028) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 12027736550504384708614) (lf 9150449851752004452406) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 123709890961617) (lf 7453178241490100633620) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 7600842271574581133446) (lf 3539307) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 10994466657705893576714) (lf 119856968712216) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14966989007) (lf 963875880487796800) (lf 14966989007) (lf 14966989007)) (node (lf 16712016103) (lf 7969786166841337839658) (lf 16712016103) (lf 16712016103))) (node (node (lf 84022336846697872777953286) (lf 774704907143184412) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953460881) (lf 963856089278496796) (lf 12953460881) (lf 12953460881)) (node (lf 52232641470535) (lf 8855446073854818779212) (lf 52232641470535) (lf 52232641470535)) (lf 132507191877809)) (node (node (lf 15944730714125) (lf 1035927978913873974) (lf 15944730714125) (lf 15944730714125)) (node (lf 104465551409306) (lf 9150548925446248644652) (lf 104465551409306) (lf 104465551409306)) (node (lf 121510733439179) (lf 6272559592575707807752) (lf 121510733439179) (lf 121510733439179)) (lf 210014103650366))) (node (node (node (lf 106507) (lf 3293511) (lf 106507) (lf 106507)) (node (lf 11476983971) (lf 1117019160754192486) (lf 11476983971) (lf 11476983971)) (node (lf 99739700883462732043010058) (lf 8043735279319965663286) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15638225093) (lf 8191246162823429537812) (lf 15638225093) (lf 15638225093))) (node (node (lf 11879456905) (lf 3424633) (lf 11879456905) (lf 11879456905)) (node (lf 97318390243469) (lf 8855401009271242670104) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396716465226540220432) (lf 123158993305676) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 13355938164155175485482) (lf 8781623070961850581072) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 7896026205551489900678) (lf 1080949681804935196) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1482805) (lf 810742498040643628) (lf 1482805) (lf 1482805)) (node (lf 135804653068487) (lf 9150566961834990714964) (lf 135804653068487) (lf 135804653068487)) (lf 13651122103079349665842)) (node (node (lf 990878240020267148) (lf 1008911876090232843) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12819292335) (lf 7822239241346715402292) (lf 12819292335) (lf 12819292335)) (node (lf 15101305037) (lf 8781541966586139164680) (lf 15101305037) (lf 15101305037)) (lf 3244303))))) (node (node (node (node (node (lf 548869) (lf 3211543) (lf 548869) (lf 548869)) (node (lf 4228128799) (lf 1116998270033264704) (lf 4228128799) (lf 4228128799)) (node (lf 4362592305) (lf 7822284277342989189172) (lf 4362592305) (lf 4362592305)) (node (lf 1826911) (lf 5534689831825006821388) (lf 1826911) (lf 1826911))) (node (node (lf 1269899) (lf 3342667) (lf 1269899) (lf 1269899)) (node (lf 8338730055520019054755) (lf 136348770959466) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 120410416439491) (lf 9150539923744552026166) (lf 120410416439491) (lf 120410416439491)) (node (lf 15637979301) (lf 8781587009179482718228) (lf 15637979301) (lf 15637979301))) (node (node (lf 7674638256168252833928) (lf 3219847) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1062944631225090188) (lf 1008889886529028120) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 132506252353743) (lf 117661971955796) (lf 132506252353743) (lf 132506252353743)) (lf 7584194637)) (node (node (lf 18143619768329) (lf 11543863340) (lf 18143619768329) (lf 18143619768329)) (node (lf 3557072917) (lf 7527091331768779194412) (lf 3557072917) (lf 3557072917)) (node (lf 8191327264458147414166) (lf 1035944469642133588) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1859763))) (node (node (node (lf 1597575) (lf 3244321) (lf 1597575) (lf 1597575)) (node (lf 14966579351) (lf 15435874315) (lf 14966579351) (lf 14966579351)) (node (lf 5033746499) (lf 7896125296833490157620) (lf 5033746499) (lf 5033746499)) (node (lf 123710025195679) (lf 8781325796003048243212) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 7527046286980976582794) (lf 3277145) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 88859811120685952352403462) (lf 7527082313574408159256) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130306155323595) (lf 1080963973644107830) (lf 130306155323595) (lf 130306155323595)) (node (lf 108203214782563847118798886) (lf 8560289131788860375062) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 29139004497941) (lf 702645113813434392) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040468655) (lf 98966515908636) (lf 16040468655) (lf 16040468655)) (node (lf 6107586579) (lf 136354072559706) (lf 6107586579) (lf 6107586579)) (lf 7449960527)) (node (node (lf 88520954929289) (lf 12080021511) (lf 88520954929289) (lf 88520954929289)) (node (lf 135802505322663) (lf 112161729380396) (lf 135802505322663) (lf 135802505322663)) (node (lf 12691792317210438565912) (lf 1080981565830152278) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 7986667575))) (node (node (node (lf 10000343173) (lf 3178801) (lf 10000343173) (lf 10000343173)) (node (lf 123708011454623) (lf 1080976068271767559) (lf 123708011454623) (lf 123708011454623)) (node (lf 14295802051) (lf 8486511179185817124916) (lf 14295802051) (lf 14295802051)) (node (lf 1585320401457315920) (lf 7969903243938975268876) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1433745) (lf 3539297) (lf 1433745) (lf 1433745)) (node (lf 11879620745) (lf 7527136356769936703512) (lf 11879620745) (lf 11879620745)) (node (lf 5436465223) (lf 8855355995265201438784) (lf 5436465223) (lf 5436465223)) (node (lf 8781695141208057757862) (lf 7969759141945038684196) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 117110136283269) (lf 963853892201398296) (lf 117110136283269) (lf 117110136283269)) (node (lf 11879702701) (lf 123155772080156) (lf 11879702701) (lf 11879702701)) (node (lf 119311307530437) (lf 8043744298613848326220) (lf 119311307530437) (lf 119311307530437)) (lf 62129856716849)) (node (node (lf 10671595675) (lf 1116991672695062580) (lf 10671595675) (lf 10671595675)) (node (lf 8120606745) (lf 9150503889449974857772) (lf 8120606745) (lf 8120606745)) (node (lf 1117015867454554264) (lf 1117015860944126048) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 16712007896))) (node (node (node (lf 1368199) (lf 3309887) (lf 1368199) (lf 1368199)) (node (lf 1335331) (lf 1080981567642140758) (lf 1335331) (lf 1335331)) (node (lf 127008023109831) (lf 123157516910646) (lf 127008023109831) (lf 127008023109831)) (node (lf 1013431976714764448) (lf 6493974571253223391252) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 2214731785) (lf 3375473) (lf 2214731785) (lf 2214731785)) (node (lf 783720904639398026) (lf 136349643374616) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14966972615) (lf 8855419045659984740416) (lf 14966972615) (lf 14966972615)) (node (lf 1974505) (lf 8781623053369664536624) (lf 1974505) (lf 1974505))) (node (node (lf 100615582834835) (lf 10470088732) (lf 100615582834835) (lf 100615582834835)) (node (lf 1466419) (lf 1035913683316555804) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151174) (lf 1117004865827848268) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1085498367919587504)) (node (node (lf 10478020867438799912972) (lf 1116992772475125814) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 4094074909) (lf 9150566939844758159404) (lf 4094074909) (lf 4094074909)) (node (lf 120410684874907) (lf 7969669054559328321544) (lf 120410684874907) (lf 120410684874907)) (lf 3350935)))) (node (node (node (node (lf 286739) (lf 3326231) (lf 286739) (lf 286739)) (node (lf 6375596059) (lf 14228217940) (lf 6375596059) (lf 6375596059)) (node (lf 4362575905) (lf 864790091615698996) (lf 4362575905) (lf 4362575905)) (node (lf 53332690001999) (lf 6124985642184786214924) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 42334217707533) (lf 3178833) (lf 42334217707533) (lf 42334217707533)) (node (lf 1315079680977813508) (lf 7084252369413516525592) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 981896882577490058) (lf 963870382929657910) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 127558517031076) (lf 8781343815899115896854) (lf 127558517031076) (lf 127558517031076))) (node (node (lf 3422740499) (lf 3441021) (lf 3422740499) (lf 3422740499)) (node (lf 3288719399) (lf 9150620972045170425880) (lf 3288719399) (lf 3288719399)) (node (lf 132506252353681) (lf 131955623329876) (lf 132506252353681) (lf 132506252353681)) (lf 16175177933)) (node (node (lf 48929945346057) (lf 963864887586111532) (lf 48929945346057) (lf 48929945346057)) (node (lf 99517749035156) (lf 819749697295401004) (lf 99517749035156) (lf 99517749035156)) (node (lf 9076798001593970114710) (lf 1117009263874359380) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 958549))) (node (node (node (lf 1335443) (lf 3195173) (lf 1335443) (lf 1335443)) (node (lf 53328528793629) (lf 16107044871) (lf 53328528793629) (lf 53328528793629)) (node (lf 14161584323) (lf 9150503893848021368884) (lf 14161584323) (lf 14161584323)) (node (lf 122610245099679) (lf 7453178237092054122508) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 385041) (lf 3440987) (lf 385041) (lf 385041)) (node (lf 15503581351) (lf 8264952076524132401176) (lf 15503581351) (lf 15503581351)) (node (lf 121510062301381) (lf 117660629778496) (lf 121510062301381) (lf 121510062301381)) (node (lf 131407277777063) (lf 7010483408616565243930) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 86321931657363) (lf 810731504870522904) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819226791) (lf 9150395794262824747036) (lf 12819226791) (lf 12819226791)) (node (lf 14295916691) (lf 136354475212896) (lf 14295916691) (lf 14295916691)) (lf 110620845065368920025317422)) (node (node (lf 119307817394325) (lf 954862086109429812) (lf 119307817394325) (lf 119307817394325)) (node (lf 1107989974220161190) (lf 123156845821996) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 119311441764505) (lf 1008926170412744794) (lf 119311441764505) (lf 119311441764505)) (lf 16577781975))) (node (node (node (lf 11074117765) (lf 3309873) (lf 11074117765) (lf 11074117765)) (node (lf 106113677893777) (lf 963886877550231636) (lf 106113677893777) (lf 106113677893777)) (node (lf 14295801989) (lf 8855473082258443518004) (lf 14295801989) (lf 14295801989)) (node (lf 1585320401054597152) (lf 6272568606372032331796) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 1695883) (lf 3228009) (lf 1695883) (lf 1695883)) (node (lf 96768164659336) (lf 8265006119719660945432) (lf 96768164659336) (lf 96768164659336)) (node (lf 6375989323) (lf 8486457142587358347328) (lf 6375989323) (lf 6375989323)) (node (lf 1908841) (lf 8781623046772594769956) (lf 1908841) (lf 1908841))) (node (node (lf 7822230218758660702340) (lf 1008889885857349643) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 132504104607919) (lf 136349911810076) (lf 132504104607919) (lf 132504104607919)) (node (lf 972894631594852500) (lf 8265123241897275113548) (lf 972894631594852500) (lf 972894631594852500)) (lf 13577312605488510992432)) (node (node (lf 14698127515) (lf 12214255627) (lf 14698127515) (lf 14698127515)) (node (lf 12819259563) (lf 954857686116761644) (lf 12819259563) (lf 12819259563)) (node (lf 1558297154224275530) (lf 9150666050922397696102) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 1941725))) (node (node (node (lf 9739988966106397196292) (lf 3547567) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 2886000675) (lf 1117012563415990362) (lf 2886000675) (lf 2886000675)) (node (lf 1035945575865442438) (lf 136351656640566) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1859683) (lf 7969714097152671875092) (lf 1859683) (lf 1859683))) (node (node (lf 5436088337) (lf 3359091) (lf 5436088337) (lf 5436088337)) (node (lf 24741897609229) (lf 8265060162915189489688) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712209) (lf 9150593972437638709312) (lf 1712209) (lf 1712209)) (node (lf 59930564976683) (lf 8191291226307494019142) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 118209782161559) (lf 963856091224653852) (lf 118209782161559) (lf 118209782161559)) (node (lf 12148170915) (lf 9150666010240467468316) (lf 12148170915) (lf 12148170915)) (node (lf 135804653084887) (lf 963886875604074580) (lf 135804653084887) (lf 135804653084887)) (lf 958563)) (node (node (lf 86322065875085) (lf 12886040640) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362592287) (lf 9150593961442522431532) (lf 4362592287) (lf 4362592287)) (node (lf 990912328639266970) (lf 6272640657369000624136) (lf 990912328639266970) (lf 990912328639266970)) (lf 3211529)))) (node (node (node (node (lf 1106053) (lf 3277083) (lf 1106053) (lf 1106053)) (node (lf 10805829787) (lf 14630469639) (lf 10805829787) (lf 10805829787)) (node (lf 106115624206496) (lf 116560312827956) (lf 106115624206496) (lf 106115624206496)) (node (lf 6510338079) (lf 7231790286609372577804) (lf 6510338079) (lf 6510338079))) (node (node (lf 112711552868493) (lf 3375445) (lf 112711552868493) (lf 112711552868493)) (node (lf 1482917) (lf 94568200896536) (lf 1482917) (lf 1482917)) (node (lf 44535388921869) (lf 981884781439172662) (lf 44535388921869) (lf 44535388921869)) (node (lf 57731273482311) (lf 8781388851895389683734) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 14161191059) (lf 3359103) (lf 14161191059) (lf 14161191059)) (node (lf 4228243499) (lf 6641602571436743295004) (lf 4228243499) (lf 4228243499)) (node (lf 8855446076609906966672) (lf 126458199326806) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 15906480301)) (node (node (lf 5972893717) (lf 1080958477629521964) (lf 5972893717) (lf 5972893717)) (node (lf 4228309031) (lf 7527136367765052981292) (lf 4228309031) (lf 4228309031)) (node (lf 48934106603545) (lf 8855419057754612645974) (lf 48934106603545) (lf 48934106603545)) (lf 8121147495))) (node (node (node (lf 1089541) (lf 3260711) (lf 1089541) (lf 1089541)) (node (lf 53330676293657) (lf 16644104312) (lf 53330676293657) (lf 53330676293657)) (node (lf 15235342531) (lf 8043744285419708792884) (lf 15235342531) (lf 15235342531)) (node (lf 1008928926708908190) (lf 6493974566855176880140) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 385031) (lf 3244383) (lf 385031) (lf 385031)) (node (lf 127005875364007) (lf 7084369463003828371480) (lf 127005875364007) (lf 127005875364007)) (node (lf 8707854109071898132676) (lf 12885770304) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131407143526567) (lf 8191327230915257237530) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 117110136283283) (lf 819738704393715736) (lf 117110136283283) (lf 117110136283283)) (node (lf 1450033) (lf 9150404801462079504412) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 16107044970) (lf 14698569923) (lf 14698569923)) (lf 131957436235950)) (node (node (lf 7969714099905612644488) (lf 981883683873701940) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4362526773) (lf 136350985551916) (lf 4362526773) (lf 4362526773)) (node (lf 136904298930389) (lf 9150621008329054142554) (lf 136904298930389) (lf 136904298930389)) (lf 8121147497))) (node (node (node (lf 13221798021) (lf 3178809) (lf 13221798021) (lf 13221798021)) (node (lf 123705863905425) (lf 1035944471856726100) (lf 123705863905425) (lf 123705863905425)) (node (lf 56630687948871) (lf 7822284278442500816950) (lf 56630687948871) (lf 56630687948871)) (node (lf 123710025179345) (lf 6125012668180596998164) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1433759) (lf 3391851) (lf 1433759) (lf 1433759)) (node (lf 127555161342088) (lf 112160387203096) (lf 127555161342088) (lf 127555161342088)) (node (lf 7449862223) (lf 8043744292016778559552) (lf 7449862223) (lf 7449862223)) (node (lf 1621361844068098150) (lf 8191327237512327004198) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 30238650343447) (lf 1080947482513244184) (lf 30238650343447) (lf 30238650343447)) (node (lf 106114751766673) (lf 9150539909450900865052) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232775721031) (lf 9150566957436944203852) (lf 52232775721031) (lf 52232775721031)) (lf 132507192107185)) (node (node (lf 1286173) (lf 981884783385329718) (lf 1286173) (lf 1286173)) (node (lf 12752142490) (lf 8265105209906579554348) (lf 12752142490) (lf 12752142490)) (node (lf 12765570287405265141786) (lf 5460866824533992112136) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 210014640652382))) (node (node (node (lf 10268778629) (lf 3211591) (lf 10268778629) (lf 10268778629)) (node (lf 11476967587) (lf 1117015861950873696) (lf 11476967587) (lf 11476967587)) (node (lf 58829174317131) (lf 918834386655871030) (lf 58829174317131) (lf 58829174317131)) (node (lf 1859747) (lf 8781397857995132813332) (lf 1859747) (lf 1859747))) (node (node (lf 11879456909) (lf 3252619) (lf 11879456909) (lf 11879456909)) (node (lf 90673421238059478307602444) (lf 954846691000483864) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 53331750395921) (lf 9150666030031676768320) (lf 53331750395921) (lf 53331750395921)) (node (lf 13355938164705535475754) (lf 8191291228506517274698) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 6715326495144419672198) (lf 1035913685262712860) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12282388627) (lf 7896017206044386557996) (lf 12282388627) (lf 12282388627)) (node (lf 122609976631495) (lf 8486484175180238897236) (lf 122609976631495) (lf 122609976631495)) (lf 811091)) (node (node (lf 720662262378037388) (lf 981890281211904064) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953575583) (lf 1116987273641803820) (lf 12953575583) (lf 12953575583)) (node (lf 14832853197) (lf 8781397851398063046664) (lf 14832853197) (lf 14832853197)) (lf 3326217)))) (node (node (node (node (lf 1597573) (lf 3440925) (lf 1597573) (lf 1597573)) (node (lf 10671579287) (lf 15033491552) (lf 10671579287) (lf 10671579287)) (node (lf 12953452704) (lf 126455917625396) (lf 12953452704) (lf 12953452704)) (node (lf 6376054815) (lf 7969660049559096819724) (lf 6376054815) (lf 6376054815))) (node (node (lf 112711552966797) (lf 3539285) (lf 112711552966797) (lf 112711552966797)) (node (lf 10846928735012479320070) (lf 774702705905336344) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12249124497688531386380) (lf 8855446061760190873654) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 57731273252903) (lf 8191246163922941165590) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 12013756563) (lf 3473791) (lf 12013756563) (lf 12013756563)) (node (lf 7449600047) (lf 774704904928591900) (lf 7449600047) (lf 7449600047)) (node (lf 5839167571) (lf 123159932829786) (lf 5839167571) (lf 5839167571)) (lf 7584211047)) (node (node (lf 5972893705) (lf 819754097288069172) (lf 5972893705) (lf 5972893705)) (node (lf 105015642841255) (lf 8486367059599694495788) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526963769429) (lf 8855446079352376918102) (lf 66526963769429) (lf 66526963769429)) (lf 974935))) (node (node (node (lf 4630585349) (lf 3195179) (lf 4630585349) (lf 4630585349)) (node (lf 87046201075363972919787536) (lf 1008918475777507404) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1613893) (lf 8855401024664405458996) (lf 1613893) (lf 1613893)) (node (lf 53332690018385) (lf 7969732107153134878732) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 81605370723245044590002182) (lf 3408225) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 15637733541) (lf 8264961083723387158552) (lf 15637733541) (lf 15637733541)) (node (lf 8707854107422429315212) (lf 8043699256020504772672) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131407143297191) (lf 7674728328156437577760) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 117108257235077) (lf 864774700667502616) (lf 117108257235077) (lf 117108257235077)) (node (lf 11216124835161333678124) (lf 8855301932278463594524) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 12544308436063486623812) (lf 8486457149184428113996) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 131407076245678)) (node (node (lf 972865490711117960) (lf 1035926879670681652) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 8120705079) (lf 8265060173910305767468) (lf 8120705079) (lf 8120705079)) (node (lf 1117015867454570708) (lf 1035951066711900256) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 136905708339416))) (node (node (node (lf 319495) (lf 3309881) (lf 319495) (lf 319495)) (node (lf 8265006124671624773784) (lf 981902375571374166) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12027736550504854511622) (lf 112162400469046) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 123709890961569) (lf 7969687075554907602964) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 1187857) (lf 3244399) (lf 1187857) (lf 1187857)) (node (lf 90068884478223274941366282) (lf 123155503644696) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040730831) (lf 8855401031261475225664) (lf 16040730831) (lf 16040730831)) (node (lf 1908967) (lf 8191291210914331230250) (lf 1908967) (lf 1908967))) (node (node (lf 84023517438318590189256710) (lf 810733703893778460) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16174817457) (lf 8855401011470265925660) (lf 16174817457) (lf 16174817457)) (node (lf 47834326425623) (lf 9150593979034708475980) (lf 47834326425623) (lf 47834326425623)) (lf 132507057856721)) (node (node (lf 18143888187405) (lf 1080963975187660854) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362575925) (lf 8265123224305089069100) (lf 4362575925) (lf 4362575925)) (node (lf 121510733373595) (lf 7969660047360073564168) (lf 121510733373595) (lf 121510733373595)) (lf 3187075))) (node (node (node (lf 221195) (lf 3342663) (lf 221195) (lf 221195)) (node (lf 12013854883) (lf 131950455947370) (lf 12013854883) (lf 12013854883)) (node (lf 99740291179273090748661770) (lf 8265096208204882935862) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906660549) (lf 7674755343157132083220) (lf 15906660549) (lf 15906660549))) (node (node (lf 14026940553) (lf 3449251) (lf 14026940553) (lf 14026940553)) (node (lf 130304007577741) (lf 8265123213309972791320) (lf 130304007577741) (lf 130304007577741)) (node (lf 101553901350691461298487312) (lf 126457528238156) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1941613) (lf 8781650092559614853200) (lf 1941613) (lf 1941613))) (node (node (lf 7896026205551422750854) (lf 1116978478823964700) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3557187621) (lf 8855247897879028072492) (lf 3557187621) (lf 3557187621)) (node (lf 122609976533143) (lf 8486511196778003169364) (lf 122609976533143) (lf 122609976533143)) (lf 2023651)) (node (node (lf 990879889489035404) (lf 1008911878976176192) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12819292319) (lf 8855256909476329340980) (lf 12819292319) (lf 12819292319)) (node (lf 15101304989) (lf 8191291192222633558024) (lf 15101304989) (lf 15101304989)) (lf 3260687))))))
set_option maxRecDepth 524288 in
private def p41569 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d041a14803900602fa849c0bf0ff224143f68070a123016c0c3815ea11f1bcc240508d8c863d0a3f1c05b0fc5422e175833ca0c7061c83150898ff202fa843c0bf0ff22414423908588220d0a7edcfdb0541420e0c68fe691e32434478877ca0fb016c83e50818fe2212a7e9cfd300e941fe02d8074a0fb00f4036507b830e039c1878fe6a0f31a5439f507780b600fc037507588160d0a839c6430a013f9e02d901b117620e414f800f000a3f9a80dc05b0fea203480d500ba0160a92432c8e110c93fae05f8feb047d41c68088814908322ec420506f864e1cfa836c065044e15c40bc487391ee21ca43fc86910fd206645d88188ff71fec05f4ff5817e3fd40e14f43817e14047a187f8a0d70c9c3b25069a08208e2833c10d02b9419629186090ba10b7604082dca0c7016c073820504720574830d011104d417e36e87c0a0bb1acc2375031810a03dc17e90308fcb1f9444a505b845a106a82cc7cd11f62434485505787d6106a3f5c7eb1139415648d88ad921a22b247ec8ff11f9200640080be914b229446289209133243444c483d907a3db419e483591ee20d47ec50538f3e18443ed4fd181ea3f42484c9090f9941463ac873a922f246448b8fbaa09f137c06e504d89d618da418c0f31061412e482883ca093195c2c5504788060d0a822c26f0d460a9a821c8f71069410641387f191ee1fc281fc05d017e40340b2503d8206198c131500f99e21c7c807503b907e40641a050399faa0d02791c77d0f9a3c8c4775037a0661f6a81ac78d1f7640ce3e68f23122d243e48787cca063013c05050218102017c137902105be20cc817c907107d402e8058834a05b094c20f502b80be4082814c6e70ecd401e14a83029063021402280a08fcf21fc3f2c0bf0fce200a3efc83110721f7c3f287ed10fa401a813c7fd017d1f8e05f87f90ffa1f7c3f187ed10f2401e8038070a04b23dc43c5023907222ec43e502184de0a8280fc4270ac6118280ec18d20053d9e0238f6690130174074818d017e1fe43fe87df0fc61fb4404901b80da000c0ae5019920e212280bc08b202b136406e5013a01a02fa804d009017d404647b8808a01f33d43918cf2a01b2024805c8f70ff940263ff8f6302b9213e3f2884ea00f001c22d4fd1810a07cc7e84805920a2012802c05d007a039c0c3900380da3f4e05f8fd30fd9205e47088169fc73f8c4185001841605727ffc06300f53ff6208833c9ff724144184813920e204a7fcc90510e93fde05f8ff59026241c3fd4ff381da3fba7f0c0bf1fc220027f8c05f08220a7c11c8831120a20927f7c2391fdb02fc7f5cfd310493fa608881769017202c47088369fcf05740368fe5900a3f8e48287ec9eb7022c7ad4fe1853e3f7e3f288389fbb246c46bc90d11ad3f6e41c80bf0fca20027ecc26f053d3f5e19e8fd5817e211c7e9c9050ff13f4602680a09f9f1ba43e048eb8e9e1fa63f488ea9f9b0fac7e5c7950fb23c5e78b87bc9f9313bc25b4fc7852e0e2a7e2c6010a953f0e13f82810f151fae3f589029f8301e40de4fbf846619227dec16f07653eee3ca87da9f731bfc3e84fa78f9a192c7d3890a9f6f1eb43e14fa99f5219227dac27b00693ece3d58fb18b6a1f0a7d7c7a10fb53eb609d8fab86da0e327d4c8991f4f243445f4fa5849204f40fc4fa38a5216bc7d0c603027a15327cfc36d02820e327cec5f70fa123ce479877c9f37207c44dc8ff11353e663708f978f521f027cac897115724644554f939156246447c47bf8dc21efa7c8c2530cd93e3e3be88af11fe23ca450c91911413e361eb83d906f20b9a429c8ff10a50d8e1b1834f01b93e2e142832d05cd3e263d3859b1f0f056c2b44f8586520b9a7c1c6010e26112425b4f818fae1d3448b891911cd2306323851b91fa23fc46045118a22032428d4f7f8d163df63e7854a9ef7006c018845084f309e413b83da9ef30f5c1ed808904ee0cac1734f778afe15dc0914f758bfa097c12e821b08311636219858c9ee7022c270843309213dc61a08f6f90623db6482884690c324144304f6b8192036412e4f6980d211ac3d784689ecf018c07d81ad00f53d9643d8f6391c2202a358c46b0d531aa4358878a9ec30db41c54f5f819e035401a427b84f209ec3c54f5d80d213842344f5b89c612427acc7ab0c613d3603181031e993d5e3b2876d064e3d5627580dc9cfb1dfc3c285889ca73a24729855b1cf93d4e10e86329ea31ea43e244ff898a13fa7a7c0fb00c63d360d9807a916b241445a4f4b8bfa1302132c0c301a2098212fc265018a097a7a4c7170fa13d1e32d8f4589ba14627a1c905111d3d06193873c8b1b022c27084888b0f16343c085869e7f19843e84f3d89ba146406286369e770a5c3494f398b12161c3d78f369e57022c2168f2a9e6f136c31ac069085611aa318c63501b218c279ac4db0a313cce10e865b1e63137431b4f2f80c6136c2354f2d80c603fc03d4f2b894a13642444f2989b611a2793c6050fa13c963e688ab1e4724644844f218e0611e437c4f1f8f9a210c47689109e3b17f43e84f1b88f2175278cc6bf1e193c5e47c8f159232245a789c12103a93c467888d830b2a367a788c5990b3e35c2787c52d0a5e00d2786c27d06520ae2785c6090a46173a24ec70709393c26657859919653c1e6318f058b32319a3dec78d0f79) (ReplayFast.packedGroup 6 0x419c405829ea2d34274228516789b611aa8b2c14f22c7180c0fd5161881201b28afc26920fa3f8c14f515d89d211aa892d1250545456e1b5838aa2b3181483451578cb6098a8aac7ed1ff645328a9c7f7112a14028a8c39b02b9453e1cd8fd8a29b0e5c7ec50dd80ca43723b0c7610fa1452e2e481c4a293196c13051478c021f428a2c7ef105e0a328a1c20d03854506200837307b544fe1928229219944f63878f269eab08a47aa414b8296054c08a838aa27703f47ff51398846116289bc05708a143c6112806521e144d634a846aa26705e40188468a263006c7ff512f8542004c22d512d89d64432895c42b08d144a61c982a4a24f0c3c34d87450e5d3d561998f54a23f139c88f5125a046117a891c39b2002448640582a4a083410483f511f8afe11ba88ec39b2001446e2bf84688477191411d511989b6144a88bc75f0fa1445645985cea22710ac2b68468a22310ac2284f71861e1a6c3a28f710541443e2b18164a12f220484b510d86661cf2885c42b08e144263f88070a20f13a431a510590da1f32881c333220313a406e503b861a40ec16f50ff8666100287ec39b21f73f644059000a1f31fc483f50d181f212cc052483d81020bac135883ca177065403750a380921ffa84ec431085e1e2a84cc06f1fca4002848d0330fad423e48590899186191a83dc1030a2541d6446890aa0e701247ff5045a0863f621dac18720010eb61d6878307694086152901fa046116a805c7bb07993fc60768ff080eb016c03a483d861a20f27edc05f1fb5401602f900a8d6301a43584047808e3ffa7bac0832139246626690ba8fbf01843ef4915840a4012489c4c920e524461889074921b020c84749078636428a482c061208923fe267901e91ef18147ba4183840a060a47ac06921a123ce102909091db081483d48e5898e4262471c315204101c602d807080e7016c039406f80b601ba0e1c07f03850a7e02f829e85bf020416f41c580fe071222ec06108b9116e030845a88ff020c23f445980c21162230c06108c1117e030845e8547017c15142a780be0a9a150c05f05410a9602f82a482cb01740b2415f80ba057a0b0c05d02c1058e02e816282bb01740ae447d810611f224ec4f509390e263c883888a8b1e3c2a245438f1e150a2a0c78f0a810b8604082e08903020c240453f8f1e14fa470c8ff11e5228e47f88a2919f243447a4889921a222240ec90d1039005647b8014918b23dc467485b91ee216a440c905211121be482888090db21bc436485590de2152422c86f1089208e43788229187231446148b3918a22ca44ec8c511392236462888c9043231441048db91da236a465c8ed1195222e476888a8fc324643f048d592322352434c86911c9234e43488d2915321a4454489590d2225245dc8bb11c5234645d88d090bf22ec42f48b991c222e2453c8e1114d2176470885c905323844144871920e21c2417c907105d1f3648a87cc9217244c3e648f592161f32477c9110f991df647a877c8fc323bc3be40158fc20052036c0e700b601b287bc20d062e0fc27ecc05f1fb14006086805d20013e963018fa4a0bb136c82e4f8b81123e2a7c2c0891f093ca60348f289e6b03fc79a4f4782063d1a244c08b091102a604280a8814b02140524f1980ce3c62245c08b0915123e045848e8573019c15c42e781120b9a235c06908d505de032817682fb01940be417f80ca05fa051c0850145028604280a0814f0214053417b80ca05ea0bcc06502f13c4e0438f1283ab021c0ea446d80d211b2237c06908dd11a603484688f7f1ea43df4f5d88663d7287ac04b1e9d3c360338f0ca1e701140798ffea1e30ccc827483d907a0b7a834c7130fa101b6834806c9fd3086403281a11fd101d63228074908723b44214e6b80ca08640d381769c7738ec0ed81d91c3538ee71d81dd1cd543be18880ed08160cf280cc397106920fe80c883ea0cf083402f839d20cd43b6011803108d543ae3318518a1d3087432c825ca1cf196412f447180d211c2872d01110c5438e31b8639210714c42f748679176219a41cc0e9210520d618d805f041a20d41f84819903220e2870c39b1fcd221e43488869023241440841838216060c0ae50df96f22f9c1e28b9aa1bb086406e50db89d642c286cc1670245435e0258f2ca1ab0cb439f45cd8b9a3c8a3ffc0fb1ffd01ee031807a817f1ffc05f407b8b6601ea869c05f073a402a868c105219f136c06e50cd820a432e26e80dca1930d3406e4835906a218a863c05b200543163a384fca18719642c550c1810240fa85fc6111b2542f67fc87eca177016c04187e7213542e64098876a16f155431d505d80ce4172830d061047d423e213908ea017402c05f4fd9862a3f6285ac1051ed9403643b8883920e220a7b6c08906420372246c08b09191fe602d80bf0ff224143f68071000a3f6a1adc35b01b921e605f900d02bd1ff605f87f90ffa241447b87ed10f201bc003845890eb3db443a50ab817e1fe43fe890511ee1fb443c90ab08b142ce2d584508923022c24850b180ce0c8c06e50af920e21c4220407580ea410411f50a3841a01fc85150ad80b642ae0038070a15318f428050a789ba18ea852c39d1fcd428e08690a1873a40fa84fc3a505ad427607484cd0fc5426e262805b084e116a84cc05b08b5425e44784fca12b)) (q (ReplayFast.packedGroup 6 0x16ec3e153058b2210fc2a7516da2da01c2981c25908354c0609492d8a5ff180483452fd8f4a19c479152fb8bf207ea768c08b010e17e42f64e9d9d3a0e6c76852f989ea423a97bd27d0c914bd690a924ea5e717043e152f18b62484a71ac5fd1c694bbe1af92ed84b2107a975cf150fb129163858a44a5d31c643ec52e78f0e0e2a972c1db03ba193c24d85449c6b1c3c71a49958e062652971c29506010c16042808906b20c1296ec085010e4b72970c5fb0b5647d296fc7cd1046079271ac08b010a142425e4e2b811238ac71a81db03ba399271ace2b010a022470881d91c694b762ff825303f529163828a44a5b714842a052d58116021c2fa92d4a5b3147c2cb8540a5af215444f5165810a00a400c808722ca07da96ac52b0bdd4b4e37287c4a5a323bc3f4874c860b1c441824eab91d623ba72cc35f083138ae0428089010e38ac75581df1cb1469626691a4a59f473437b52cda0661f6295cc8ef0fd21d42757c7010e0e291271cce3915061c244ca4e398e021c144cd4e2d9c5a4ae473481dd1c7138b67168eaea5971b3c964c29705a94b1e28c84bca58b182c2e852c38116021c84152c18496106a95fc085010e17fc12681faa57b279c50383b713911fae3f58540a5770cdc3a851d7a3ae243a72dd2150a7d38b672d81df1c594ae60ec81db1c2938f60ee8e3ca56f41dc95acfe502b94ace02880a4a56305bc294854b0b12162c2738634a55f1c1439188cf12364a7a956c283050a1e2a955cf0b0b32182445688bf0c914036040830d1001145e31c80c50a2d1206266842708c2403424052a98cb218e2953c4d1084e1a8c23052a58d46117a951c10d10f14a8624584910bee054a776c083099e2202761c31b042a409a0c7c18f02c53b06760863f0c8a3b0a760ceed0c863b0217dc0f705f6029294fc79d0fb14a76080929b8436037294cc4ab0fa14a5e080821d01b94a56274846ea5271d8c26d8514922f245c47c44378a6615f421b878aa52314c48d9528fa4f6037404383daa51b125c24a8e16a5171d3c3f48900a31f463c22c52899c3e063c7035287a0aa1742942c10301ea38722f1c4c70bc6117a73bc30f062639da941c6f322ed4a06029814ea4ff1afc15c527d9186242a93dc0890656037293cc5f903f949de085810d1c1121e602e8878a4eb015c01a52738cf249c63d8878aa4df0c3419e883f05b949b6186826b05d60b7a935c4d50d32116a934c7470685499e10f811902fd49962b684e708dd48a62709228a02708148098162a4c71bdc930c3eb05b60f5292fc8b3124222c446d871d0dea1dcc3eb42ff85fe497607b80a4a4b70fcc1b983d4a4b3246c33888f0a4a3494420f524b881e492a92bd24f0c22225c92acf150fad494e2de87c6a0b70fac82d522784b217ec9135251a27e19b2920c259248146e692385930c22493c1f588992371493e28f85930a81491e28f9246a49b147c2c986111f521502925c5930c22414c324924991862482923c59320a61504922c89b1239490e125924186a2107a91fc5fb0fa148f62fd854aa4771eb48e241538a6217aa0a6c1530036053291cc71d0fb148de7cd8540a46b207445f52338f0a1a2a918c32b080148be20c87c107d61e4c3ec522d8a56152a915c5f9239148a6219846aa44f19b4333841f227e106a912c78f11dd488e2a587810f8548863c7921fa42a151290ec70d0ed9486e07c80a4a43310b422852178dca1f1a90ac89d1215484e3d587c2a42317d4295854ca41f0db41ed45d78c32175a906c51f2417226429f51eb8e0247aa904c52b0aa1481e22485508df31c1448488d50df1481616883310e7d480e0b792018f66163a8ffc7b3076147f61af8766a3f7181c3eb51f991de236c37d51f78f0a1a343458057085e11428fac5290a9947ce1b5838ea3e3112434851ef8f6605bc1d851ed8bfe1f428f5c71d0df147a62f987d0a3cf094c20d51e59042242a8f1c6750d15478645f8646a3bf1ecc0b785af0b11477633b8034a3b7182c2e951d9915e475e44d8540a3ab0d7c20f489190e222428e9c5f720d1474627a8707093d473e0a18550a30319dc8c051cd91aa24228e5c59f0a8214fc092843f03fe130411684ef0c9d0d6e29585e886930d241ad51c98e1a1f428e3c359083d471637287c0a38741643de51bd810601f48de51c191fa23628dfc351083146f627a849ea37708b420e51b9917e416c32451b789ba143c06e51b58bf246ce0e785eaa36314842ea51af80be21f48128fdf204e46b600582a0a357020c2688880a35317dc2f751a780a2028a7a5c48d092210b47a5514982064522721c0eb01c203a472151a5884e3c4e22d85e3a17a01c2128c4e7042e15dc78985e304a218ca8d1c21d0206432a8d0c05d0ac623fc7b28164a33f0c4420583f0a33b00fc8cdc0e900e14666188840b232f20048cac86707e1464e2ff81fea32300fc22d918fa17a01ba8c6c0450145462e08c8e6aa31318b429885e89e27178c78951878192031c39d5185873205728c1c3650eb60b528c0c675006945fe108839d02b945f629885f30c4617a28bdc17702fe15c40df51798f761b5a8bbc2eb04d640ea33ec67d0f153f8603f805f063608347f051758ab2059235dc6b50d761e2a8b9c6030fa145c621b84350f1545be43f84589feb020418b8ff4a2db3f8c150516b873a) (q (ReplayFast.packedGroup 6 0x108c01f839b278a1fb47fc8ffb08b602f415250bb87360634085803b2176057405c80ad27a30a947f1806ea17700ec4068f631fbe1fcc15280af21754f3e1cd89cca79b3f9403753cb8f120eca9e4c42308b94f1e272832d0e711f7e6f487dea78b063403953c384d20a7a9e0c4eb277f08a431b533784de4cda759c05302a138f65e787091b1938c67188e3d1d6537662fd854c832f065c6ec53bd8e3e1c7469853bb95ce4ee63688ae0a76f0f6c17c8f78a76b4ed460183c715894ed61e283c915494ece7e58958a76302f405d829f275f202c0b153ad84d20c6c14f518d81e646329d5c52b0bd54ea63c5909d274f19ec01a4f178f2a3c5c3eb53a588563ca223ec425092a11f29d1c6ad22b94e8613e8f84a73f0c6c1cb9004a73b0664073806ea737010c220539989c6179431b5161840e45829cbc22508011cde13a82b88e6b1cd406d8736a0e341c40e24f43862203c43a58f42a72b01440504e519bbe0634728539380fe01842ab820f0fce44e2530c04b1ffd294e5308a530b32293a530c59f0b2a29829c8c3df06d23c8a9a8c6a326a14e3e30281fea71b148429f520b8a42482a9c5c26926b512ae06a80270956122a93ed27d0c9d4e2632b85c90c654e1e2f281d48cbb19743e8538585ba21048064e3183be0764718538380ca01a42c380d501a2484431b538184264dfe2b1815ea6fb1294795921108a14dee2fb84bca6f31a2c9bbc7850aa14dd6011801702a216e40a45373873a23b29b8c6730d154dbe38f86a4a6db01a403287850efe163a9b5c7890f06163a9b4c0e9061e220443c87ed000601ba9b3c26f1fb540ae18a902aa5631ecc958535f80221182951c7110fa11f8682182a084e7073c9ab427184e609c43f052138aaa18e2903c6730d1946463c2877f0b153c4e44188328d970c6c85246c78d961dfc3634f038c0247d276dce0b040a381a76cc80502b93b4e2948601240d3a9e3ca87d69d430e7418d90129d3f082c9514e058e1e122a6f4c013000a3c4a4eec8c3249e1924092822d03691936702864d0f6a1ba49b287c10f52277451289cd26ce37a40758ed30e82019c74f8ed920fe1fd446886d89d3f035406980690e7e3a826fac70d0d1537a603380631bd237d26ffc06500c637fa702c6e926ca3a7a6f4c06500c637a4702839b1db53a7e034806700ca273478187c10f5227745128e991d3e1a7c7534f0382b6284c77ac7ab0f813bce28f853e9d3b108c8c84dfb8f56378603480650a52162a4eec0d501a21eac31c494d80d201940318e011bd2156c6fd464d8c9a1f0c3268de101aa030c3d487ad0f8e1bac28c8e9d129a27726f0c0d501a2484c31c48f783223782326c8f70c9937fe6f28dff032639360c48dd89bff01946f280631bb737840c28dda9bcb06640ca818d1c992996153880b02c923de06a80d10c7215bc7e7464d91ee193406a80c314ca144c8a380d501861464387851294cb01940318dfe91ef018c326818100ca17043d587c114ca37fc06180d50a32144c3b188f7222d299632681810b821eac3e080d5018629946f24edb8d3e2772769c0d501a601a403386950e7a3a8476c8ed30d323b6a750cea11de61a6c77a4ea18d3e1a8c7814dff9d4206346ff4ed58e3e3bfa74ec69501aa034c061806900ce146439e8ed51dde1a8c77f464d8dd21932532c6e50a312536033806526bd19364a6864c92cf495445e494da6ca27349b280d101aa16d431c80d300ce01944a684011d3a0fb44f5494d81a203542da863926ce16443e087830f261ea44a68a650b7616445068a1f0c8e22fc20d8899049606bc9278967071a04b44d44a6581a2035431c806714c2299432388bd1e2a1f5c35186991db125361f5894d143d4d9e034806700ca3a7c1cd8ed2929b1e4c84487da8c9b16444a69365126a4da43e087830f56251c32683eb26cd19364a680d101860f5c20d81c1045a097432681cf117e25244569064a6d324d44a6859112760fb49b3cfaf2113422449053658f5a1f02748c5f90fa137ae033806506d60eca6f2c06500c63a446f281891bd53a460cc818d1d214d8e034806726c319cc364535f9daa0e6c750428f84d221dc43e882f1fbe234414782a307761b529aec7f310f61164003806ea33f081c8cf535b861e3f6a870c18d21c11f7e3ef82a0a6b31e143c48286a6af0dcc1eb53558bf207fa9a9c26926a30c741505109a212224a2a7c01f004e00b40198f0f0a9d4d3e4398884a69b3d7c2354a8f95262a3c1e28a8ca697036406481a904c54d2606480c70e7d4d1e21684889fdf081c2048feea68b101c1a1534381423c9c05253418b96071299fc20b021a059299ec05d0426200299dc533267310ec3c541a1834205e22c6c5e50b194cde18a82a6a66b09f41735333823a15ec0bf533184220592997c5f709064622996c4e50876122a995c3c5187d22c646d88b0a65301940bc802901b94c9e3cb87bca64b14a4991c7b30f154c860b787b30a6217a4914858ea63f086c93d531d8e02182c98e87770eea1bd47ee87d6a63b182c380925f20e94c6e3ca87bca6330fa498a53178f9e07ec0fc804d01494866346868b00ae486298ac70b01224c4e477888b09454c463d98584a0eb182c2e7449da0ea1272987c71b0ce21bd27cdc1e71f36150a986c5b924214c2e02880a8a613106419b874ea60f) (ReplayFast.packedGroup 6 0x52e61dd8b8ea67310e499c54b7a94a4ba424554b591de236c60854b38dca1d92a58c3bb170d4ba626c84e523671b9c3b24c118ce21c8c37a4b718e0a1c0c5ba4a818d9e4ba43b249ab8e321b0a141c3e907c62dc20d0c9ab14561be49d0808b1502073c8d981fb01b603642438f5f0bd607f47c682830f02053c0d0824b182152be1ef83e5173152b61b48388a9570dcc1f983d6a9531ec49f349ab805e00c44d554a78122242c44684a0a94b10ec216948d8dce1a2aa36c4510d21315e62b8c35291a335262bcc5728d9528e15886c899d7371c67583c518915086485889d284139ce900931102de171a730ce611ce6076c71254a18ce61b6c346542389b2508aa4fc53903a617aaa4ec3f3083150f61f584188dc31b84a1e549b8b2a3462a4cc12d23ad525e1b99272a92b0f3c3c554938c224bdaa48c43309c2122aa47c4e50e7d52361db8c86a8130edc59b49fba81227eaa45c4d90cc9522611a8ec4a90f022c787854b0a9a10b4a42c1350069520e1e38b10a9034c3c8e09460a8ff18642e7547d89221364260451b8c92146c3de53f78e3a186478b4cdd99ca3c2c66e4b2ba7ee2caa8e7c01b003e075406c84908897180422591cea8f7152c2a885bb02260522a3cc78d0f22271aa3bc7ab1f663dcc7db85850b0e14cc29a849101b205da8f0c8ad23c147e6490944295930f141e38ac898af0f141dd8c5695ab0f1c1e28ad4804f009c8fc547586a20c22a39c533006951c66299449189951be3d083ed0fb151b660383bf17f95046124814ea3f3035424851cb8a421814a1688af115a226c45f91ca93131eac2c247718ce21e74a08476f93121dbc3b886fb116217524c4c90923f222ac4c4546b89521f42142c28504ee1a32a26c5210b3e50b4a2688ae96532ca41f18c0ca8d316cc2c24c8587763212a33d461078a33c2a32c16f0b0d518e2cf8d2aa8c31b449934cf3878a33ca673c3c519cd517e2cf8d2ca8bb1c7c3688fcaa8b70ec4a2cc21f023207527c7c6711f1d515e1e28ccea8ab1dec2a0545387ce0f7c5a05451965e0f8c609544f87d61f62a26c89b070a1502a25d4451b754766a1685210b3e4762a24d31d1889511e36e867328794dc636e9370a88b3c94a1654438f3a1c7c3eb5441a85a348aa1dd43b1b1950fe1ff83b0a87b1ea43614b3f87ce0f7c59f543b8e3e361aa1ccb6b025a3632a1bc71d0e4634caa1ac31b21c150ce38e87231b81362638e87231b1135ae30586111ad550c638e8723189d50be2cc8d06a85b148483a4f938a4241d42cf8f93263550ae01a837b285314d43c554278a6a05cc90054258f060f5a744c0f1212d14f629e8e88a84713943b454218b3e15121abc357061144161ef910508255046a0886fd8ce21c8c37e541f8c221922376c6ed0fad507613b8690a83704b49275419913a240c98d5417a77a34daa0ac71d1f9531661e28c58a8270f1466e4c1187661002596cb2d07c6304261ed0531879504647088d8a81f1e343c78c34a81b1c7c94f540b842e0372a04c3c514ed501e6e39405878a33aaa01c3bb1939404e02e9012a8031a7c78b4e718b3239c29ffc5910f894ff611a927ca7f7233c47d931aa7f3167c69c51cda3d61c048e653f787ce0f7c59e4b2b96560f8c60753f5846a07829f9c32d0ecd39a61ac84189ccf399c2038e68a7e30eec64153ef8226054267bc23519ed4fb62cf85931a394b7e10b82609dd704b4760ca5d0776274a744ce6f1d06190c7444ebf8f1e0f9c09692de98b30eec62c4e718e3e184478b4e6d865a1cea29ec5911cda18fc3228ec10a7a39c2736ce6d1dd6190475f4e858b3e3092736c53d1d0a190473653eb97f60efc612517b844e45ea7fac20d1fe901d60758074a2c306648b0539389a64e4a9b7c79d26dd4d76075935ca68b0c449a2526981e249a2761c05f1d85495e3cf92568a2f137428b45e381d6178a958c5af25613ff60768ffca343084c8d0516b863645aa41cc30f107124660758918a63b1c7498e5341841e4d028bac21322e9497e380925ea54b13549525293820a4a4a94ec32525394aa610e92a8a30b08448c245d78a46175a8dec70723794fa618b82dc922703bc489491181da2442486c4cd1219241618c890491ff018447f4a498bea292223ec4c508f94e661119398a70f088c9c35383a5c24e0a0d0c21903414c3e380930ea4ff0cc493f529187da3eba87fc22921fd46ce2fc9290a29308748a4418380ba060a6fdc5ad1bf5265638589948df31be451580a4950312342458439236528ae00e801f13570b9c06d848a93331a8c3ef49898eee1752421c1cf0bd61e241ed46f9818e0324173803309150bd637c82f50e1a2a0217ac9ab0df21c343c8898914561c5437f899911de020c03e80811086222c46d82f509421bec144843f0cde19c434786df144d444e273911294570f9438a870d1331261627a86468df326ac51589890dfe1be438a89849493073c9d546f98f22020c04083e50df2020c03e80811e3e0bcc3a38a4391de222c24f49898f221bfc04180810e2a1c343898a43149226241f291cd23d54f9e1b983aea5b304ac96c53e5866e107a911c7cf24454f8e3cf87d6a7c3152c9efc7810f894f763718f968ffb1ff4000800d231d4f6e440800d08b14f661cd93c29bd337a415153d78f0e1b229eac1870d954f4e07487dea78b)))) (q (q (ReplayFast.packedGroup 6 0x28aea9d81c10bea14ac3c884731b8e28ac389844928f635bc37486929acb127468041a5a5d2023c52485f5293e14ac2f581c1034a3684542ca851aca1c2c5fa4da18bea14aca9d879108e6368276ac3f3083536864858821111a34045d9950f169528ae6e28a852a190696a9d808b090a28ac0d28a7f8e122eca0d2c5f50a5611242a58551078a069409f9482834b1124389814903020eec0d24a2b8bea14ac224854b0aa21c4c3c883c507760f1c0d285910892262638982b3a7f61b3c368868b0ce634c20d2ca7f194e33d4588925b027e06947c982b30069130614991f0811f4ba4515808f089210b4247408f9ee611cc69584c1091a123c06d84c309b2139401984390f22023c6dc8dbb17c62a14a23898907ca36cc6ca8ad392121e7438f861124a9023e173879115a62a1404783e517862fdc9ee84f50c163b545f84a858e0e1c245e1408f92123c544558f0b011e511c4c48da10a4f182ca21408f9216223448488ab17ee2a146b384f50c1641d48ed849f1dbe1dd4293808f01223fd481b4ad38f2235945fa8dd107ca1c2c4c48ad30a46369a260cd2b0e263dcc3c884c11b7236ec5f193710e120f946d989090f3a1c7c78a87d70c2236548e7c5291311130630084c10aa2049469b8bb30e120f943c889091156243c429871308e641d43bd8389051232748f85115914622ba260c6010e261e1429686910922032426c84c1009e4d0a678c5231216186488a4c8fa4b60fcc09e93a10aa22cce3c093e695a7242c4599074958353146724a2b94561e44974847315a64bfc246848f01b600cc173925b07760f1c63b8b8f194e325c56084f50e0e0f94485888d1166127c7858091191e3e8c5994cdd85263c3a64ec6010892154438980270f0e19dc21d951f0922044c06c84d908960752569ca2b25d211ccaa08ad3091e10ec1e28c5919ea33141b993250e0e3372569d54125d21c4c300844915a6124421c843b0a961a2c2c886cf0dbe0f1467a8ba119e21c243cb91c295a71124300871325d2036c06480d909b23e4c1b284c1078a0f1c62c8ad306e63c9c9a182611062473c14c804d059e06d41d283dc94575014aa18601253228ac24884390aa2152c1dd83c7193a2c1c92d83f3034a4e841d64a2b81b228ac2a883bb078e327458394ab026604f40ea4a2b8f021e241dd8c9d24b60fcc5155543891a123c06d803305ce496ca01554187be0f945d04cdd8f220f1448488ab19b954fe09e8552aa7b32741dc8b06953f16ec54f553b87ce0f9458f45e796ce179c599550d9ab62d94a868beaaa73166468c42b385660ff41d6553787ca2e7aa9ac3e5173926262d68988aa671844a81553183d2106aa97c13d0b8954b6a6383d4aa57182c94855238f42548aa94c3df07ca2e92a93c7b10cf61e2aa92c4011f192ac655883c91819548e1f6903696f730341f08b7a88971804045844b006a10b4260952183de1542a8fc3db07ae547619582e6aa370dcc99255198b22470e3c691c2aa2f0fac1ec51478e1e451aa8ac3b918f5543e1f4950ea44f16e491355138cee0a4c34655118e1a19cc36d868aaa1b242c0488821111a5432a87c0912a1b12840f2843f024a1542a85cc111b8551963d893a89adf17d4295805700a6154257bc5910b4a166457b94651add3f763918c111fba4a7aa59c70d296554261b987ad0f153e4e7c982e687ef037417383f707a9541e38195029183230498d550586e60f72a81cc111fba53f2a62c3b7192d2c5e2ff8b16a83b147c6cc4b1783aa0f6a141c283162e0f845924b1987be0f9c1f28b18a5d31c3497451cb8f1e2f0c6ad8d5307ca51127c9c677283912b63ca85210f1e11cca168f9323b2472c45786cf070212b4470866f0d1552963ca942d0c16167c7c988b3115a1b3c49088bf11b31f5ca6286468dfb1e3c7928bf707ca512a1b3c5210f1e19c4391879d18221bf446c891b11c20d9c3ec46fd8ce214843c788ad11ae23c48d894a50df953ee3c786ed21be0f9438288ef078a236ca7d5501924253f2a7fc90b1e4622741c08540a9fb1c8c3ce87d6a9f7304467154f98a42396aa7bc3bb17191df61dd8b8a8ddb14843ca878f285a182c8ec8f2511660e0449086ed0ef952a615894a8a9eb0e047914f258f1e50b4a268f24a9e70f84485436787d60d9c1ea54f181b600cc17354ef97c647645f554a585b65292a76c09103cd53ae0e083d8a9970eec5c2548fa0d6523aa5bc5fd299552960e0836707b54ba6a5b94a525d21242a5bc70d296d53a62b18e20a9cf234443e54558b225152a72c77b0711538e1b9925b07e61eb4515d3a1075d179e3d8808b2956496c2f38a2b255a525c01a54e18c221f5aa5bcf9d296d4776349868d089a4772a6fc3bb18fd53761f98e58a0d741ac3b6506f8dce1db2241d06f0ed902562fb949f0906073c42185eb0f0a1e247bc83d70d220cac256844d05ce07ec04a8025263d536e3c38f78a9b30dcca6bc7b1076553563728ef4a5a71eac96954a38ce61ec4a5154d38bce1e2a72dc78f1cb553460958a90a823496c1f994c6812b02540fd941103f95156a2a8388a99f1ecc0b78588a99b1424334436386c6107aa65c5090cc953262848764a1930d8486454c7a7424f9aa62c4ef29871c643b254c1809e02a2a5fc3bb18e12e261dd8b88a97b096433354bb8f061f02421c5f91085) (q (ReplayFast.packedGroup 6 0x7043bb87750df640dc16d95168baf175c7d18b3d19360f1c55e45d78bae1c4c224868b0d9e1c7458f8b3d8776349a58fcc9b19122c0e30885991e2d290e64c83bb1b79210e52483730e0a0f94301879108e61f44389848d091e036c019843908760b9ca4b878b2a360f543c983eb1fba40dc30590be89f329247b9808f25d211cc27c844b10862e345ef8bed07762fbc8e78a2b97ae2626291861924be173a421d2e91492023c27c844b1ee61e4423983e50e0a23bc48488db1e2a22ac42191cf27ba30442ea94331b5a366c3d086190fad210e3c8890911563c5447788db0c0611cc2ea8843091e10e42168551027a0eec1dc8b0a908711cc38984490bae0eec34586df2a15175664f85d519251c861e38abe8897496c225848d29e2123a2eec3bb193d175e3c28c9c8897112438980272956496c0e58f93018e036c17284910872146422544f99492009c301879108e6175c5ce8bed07be1c04834848f0066007c21c843b290e23bc48485dd0b5a236c78a88ab2a1213e22ebca490f2211cc1f2870511de242446d8f151156175c3908ce10bab1c748f582b30dea0b6c1f5877707b207042ea472188e60f943c8870511de236c52485d7121222ac78a8f730c0617748e7872109f347ac15982db07d653ac27c472188e635bc37ec3eb056517761db85dc8dc7148ca3f45dd8f2223bc46d84730fa21c4c2478439078a542ca4b8ca08baf0f943c88705121222ac47788db1b6233b46088dc10ce6175c1db8c9e8baf0dcc3d8951b0f16367c28e947e89f30fb464985d7191512b62dd953e85671c7437a87730fb108ce1f9925b0f66531a0d0c6e31ea1023e0d0953b056610b421f808f0f224ba423984ad150a123c27c87211a6e11cc3c88a852a7608cc09694210bb913e65f58b65294e356a256c2b30e2651aa0d0c2b3085a023c8ac848f0bf2068442142b3895a54ec047879125d211cc27c8d2b0dfa2a143908d3705661776542953b0f2211cc487890b113622342ee8b4b025a262492794e3145625ec5d94a2b98ee352c7d983b915e5179e2c986110c8d1776a9d8791119e23a448588c3111a2084487889b292211cc2f3812d249e290c11a83b727ea28ac0f381c10bba2c0c5e18b8f17b24b942c8931096071e4419c8091220a31dc57bc3eb26ad290e5d0897b198928ae11a93f503ce07040a98bd90122352a4c4cbf71ace25ee27a8091093d179e58f8b3d16da2d4419c84f50ea21c6438f944716cd0ace2cf94912a761e449fd890f12160eec36786d110a623f444d882113120acc3e7949f0bce04b42a0851d0ef617ac1c481c105120784347822d0ce6106c1f98ca28bcf25ec2f34989a8ce528c62c4721950a36345e78d4116a613d40488a428dfb474c27c46a186721d42159c791056513e697484ad011e11cc7b98989091a123c54280c901b213642728031003e02840ea815109f22bdc37e8fbf29561a8237eca8508e61ed437e8b6a89f32a14a9d87911b0236bc6e28beb16ca356c290812d0122243c70b8ebf1c3a38847128e19113613e439093930a81262623987131456262471e8b031a6e1c245f18bf70c1650b49b888b323f22fc2581ce3d16061c2458f812d29dd2c0ea1c91d91b7126263898a2b1ee654ec3c8847315ee26245ae8cf12896538c6b28b63192e04b4487889b249e0ee46ca8fb3160535963c88473288933c66c78edf26e21cd25aed53b0f2233c45ae944a99e3363c5aed3711ac926267b9953b131128aea9d879108e636046d78dc517d62d942908709025a33c448789091b3a226c4558541236216440e08b5d28ee371a256c08f095a02562fc884303421c4c04a44ada5d2023c2398f73145612b48ac848d091e2a1406d84d909ca00cc1738fbf24b62bdc350c7911dbe472c27a8ff507ca2f8c5fb8b8f0a42182ca16944706d21e847778eff115e2fc435088e09feb242445594409dbf1e445e78edf07ca40ca57bc79117ea0f9457b4fbf9ee61e44239954115ee55043c889091e2a3b7ca2594471ac93b7e6c79447160d361e6e8870917ed35be1b987ad2a593596aa0879112123c544559441160f35e42938d8695ef3634a228db8895b4ba40478a2b160e359425686fd88e612342478a8501b600cc173925b0f6a0eec64186fd192d12b62398af71ee61c4c4c48e3d0e1212b45f14af787ca2f3ca268be293130eec4c4859f15ee320a4c4c79113113596974808f14561ed42398d650c0a2a145b54d65a5d2023c51587b508e61f4437f8b6b878a334437e8ce4960f11cc6c68db91e4a1bfc2568a8494573dcc3c884731b0236bc6e28beb0a420f943848cf1121e24246ce889b115646c40e08a2b16d6371c3d585850b2216d42a0812b160d2dae2398daf07ca1e443848909115646c40e08b5da80a2a7ea55940294571e143c484391ef2123c3898690918f00d41bc93a884672d4424e8b6a834b1ec4a08408f834a4ba40478a492a7617d429585eb0f2211cc5158233087e11245428d651a6d08ce974808f149217d429585eb034a28aca9d81c10f2211cc2a8854b024a35bc54288c71216208444688c316ba07841198edf2a1e2a7c5fb4edf9ace16ec5794b5d8b222d445b684f50b5a191c3088b5c9adf023c2fa9068918f16446e88b6b1ade16b42dd88231b4e2c444638da18c223efa6b7cdd116d616ec0f082331621) (ReplayFast.packedGroup 6 0x2c147d18d9688f7182c3ca879103ae1bec484890b206e020c23c847b1e2a230c5e18ea70c8e19241e3871d0e5203bc5238fee9777075c5dd8d2317b30f143ca87910c162ecc1f28909121640dc97b8f1511860eec1e382071d4e191c18f80ef07e208e4430882495bb169456e8fa31a252f56338872324c64a7a5e1c5990b4a33e47d18ad697771694a9c8fa315c513de58984f6973b2e746dc870517c92e76380870917c52c4e3018fb89623361c382870117f12bb657687030e0a2f1a576cbf70e16359a27bc4f70baa180c5768b1107be0f945f18b9b17ce538c3e88b3d23922e2c3898bd517ca1e845de86110e3a1f5c27a89211f02230c36786470b224f82588caed09ee17543c8860309f245645888b130e3a08cc537c6110f3e4242119c6030f222c4c38e8233167a351c5ea84f511de24243f48f150e9a1d443678337067248bc66b42338f22180c5f38a7114de355c6cc88ef0f9a13d429487e910aa1d442a8874d067204940a186cf19d2276c3478233051252b464d4b139b76354c59e8909121613d46ca8f1511861844a2186471b6616440d04b118f22180c6dc8dbd167a24246cb8f150c2253f49ee8db495db13dc2ea808f0f22180c30584f914da0f7c1f28a9b15da2ed438e931d08f22f1c5cb8b3d29c62eec5c3879f0a460da43eb891b123a23c445186711f122f0454c87a9260d2bb6301906895370f945fa8bf70fa21c4c5e184f527ba1cd45f8871f0a223bfa536c4f90c161e4447789091216236c78a88ab118629b454d86fb29fa11e45768b0d8e3a1f5c3ee87730eea0fac37b85d105b653aa576cd6927ba358a54dc7911216230c48488ab1e2a243c451860b0c062a6ca218aed09ea3e9c3238591033a152c2a98781027a2c4c58686dd0f892bb66b393dd1ac12a6e30586031ba22cf46d3852320ca414c0e083eb1ade0f5c65387891f12152c2dd8b1094db180c3898f83097e13bc32385910a96154c3c2878903de3de48f844f78c063ee40d2c5d509f245640d284f707ca2f8c5f28bbd0e3a13d45358bd51f460f1c54d4a6b8c2216643bcd0891d4d13de3c88d230ef213dc38e8acd0f2a1e4430883c714d613d447789090fd23c543a687510fb21eec19b83eb237649f2535cd471f462bb227bc79103ae35545358a6d1212242c78a88c3173a365c308859920a63a9c3248647063e1c9c1e384f71fdd2e767d183c716091de63c88ce70e3a1de43088acda0663a9a3bcc3c7078a2b347d18cd6834b180c5ec83df07ca2e743bc8c5917b20f945e28479148606944214c59a63a11e45d34779972e11e43bc4b9d973a2f663058791121240d478a83eb1d4e0eec5ec86fb29fa1c7423c8c792952358a5ecc60b0f22242481a83eb078e3c547538bd9083608b41258fa715e613d45884bd9878a1c6462c900f17af1ec415886730dbe1b125cec3e517652dae5f1870b1aa52d8e5d0870b19892d4e38686031f0612fc88b868b0d261e143c395211ef117562ea8d1e95ff1f641f583b90836092c57f441da576107251fc3b7192528ae1f993e693b7180c3c286770cea52142a845d58baa28ac2248d2b05f613e44ed87910c062d8c38e88ef1212236c78a88ab0566357c51f8a4116a62d9622784470c0614a48e785ad23ea04d45b287ab16cf00d41bc878a96cb19dc339934c96c711244ed87911aba372423c87d111de1a0c46d8c1116bb3e5c6e04a2b9a560bec27c860322b21b8c1f28bed17de2efc59e847914551b8e4ed87910c061b8c38e88ef1212236c78a88ab0566357c59e8b539a9218649f142b38e3a11e479082b30dea0b6c1f5877707b2070478d4acf998251bc63946e39aba372423c8b3d1212367c45586e28edf1a2ca6d86928983137c28c42fb89f2276c2608449089e0bec2eac3e5175d0bee4ed879107760f1c567876f05f611e454e88ef12120dcc46d8f151156175217dc60318e62bbc92d83f3027a092c0ff82fb082d1dbe6ae8c9f08f252ac92d81c105b61dba54ec479239a23bc48482db11b63c5437e83d493b71c043828bec8983180c26083df07ca2e741dd83c7171a323c54e44c18f2a13e40478791159e13041dd83c711de242446d8f151156276c38e8ea70fb218641f58b5318e611e42ea4b53a4b60b6c9d08f2127ce1ecc6a449db993e2c241f992c08983180c38984bf010a026c1dd83c716a6276c55f813d0aa21e142608f0e96a752ac92d83f303d63e4c1908416959f1e441e383c5159e33b47d1871d1212336478a8b518c323a9a5a5c37b0f152cf629485ad0a952c7e38f86d10e992af636486c50baf13a423444f98c064722047c08b011e138c9cc86370897035c1148f8c811f0df404792e908e629247b984f90bae112c8e79159091a1394a238a4317ca2f545f087012a65290e305931d178a541c5f9444b8bae13e4524808f25d2290c5f390df08961df2521ca490c0611cc98e8bf90ef2112c421c3bb17211de698e879117461f441ef86ff0df5175e27c8a491ee6023c3c892e908e60f9438288430bae473c8ac848d09ca511c37d88ef1212236c78a8c111b6a32546c9871d0f4253822ebd2e9011e13e44218a490e0a0f94301879108e623bc3e688db0fd2215437d8a430e3a47342eb86f5091e19bc3bc8439085a1544092838905120bac34786cf0e9d1bee48488ab11de236c30591db20ea))) (q (ReplayFast.packedGroup 6 0x4f42dd854d0f024c1a0d2c4ad026a069427cc6030a5629240e785ef09c618220d2c07d026a112427c8be7034a3e8c30187d10cfe546c34241a593122eec0d24bf189ea30525f2cc2516e630846018c1b0f1a1c2c1f08ab097871e344674bbb984a2d9e2cc8c18967b2dd41f08c04938719c438d86f68adf2dcc1f08c028287152ca978550826b01f430181350a564b5452481cf0a96154430385ef0896164409e814509c618e459e856d0ade10f4a8f878706e61b8c4e186cf02862c4c6128b658da2307a589c6c90d860abc39d41438286314a4e1cc23184a2eec6104135826a12b61b68145071904d609a9159095a180c59e91c900fa26244e189db954a166c60c49c3826a01f43018b3d239245644c481a59846069461043f58c22182c61b41a5982a30640d28c1a826b01f430183f50a523e8c2a8814509f245645f381350d0b308460e8143182a286460d41438d0a2aca09ac52906e61ecca8d843d026a021ca8f41358c0614a42a88143026a19dc33a89db1ebe03444dec63726d90fde5be83e1181d0fd630183f5027a2c4c1fb49a187822682342c3c117fd0fde1fa813d0c062f9403e83f5027a051427c915917ce26f41fb89c303821b3c1eb83eb0d0926266208c3918523124625847913112c4e3c48be4956311e437d4a6d81a60b9a4e1c78507ee1a3c0e08f78937b2c4c557859d18711a165f38bc3263623e478a8c3d282a414c61f43f787ea1e243c287810a3a01f427c8145027a45645588c2b16261a141fb931b0d9e1a3c7bc8087138651844de8a6c87ef2ac41fb83eb2a620f5a589c5a50b322aaa342c07d22b20fd40a284f90a3a2ac4615878d01c62d9c47d813d16261e143c08b650d1e1a149b18a6c937b4d8c4de4ab1988230e46148c4918962ac423c861924bd2ac66208c291e3631221fac6030aa60fd42e24a6d85263022342c9c328c22ac21fac6030aa214b43c48785150a456427c86310a221f44342824b03fe0fd4347804f05fe107a1fac48f0dbe0fd21fbc8f91e2a23ec4568c3d07ee414c61b43f7a0ca3c6c61343f58e6a11b4276841b083e0fd417f80f7003a005c1fb46858c0613e48ac85510f0a1e2453687d1038214742a98591150a01f4342868f17e23e7c5fa8c2b98a631446228c2f08f251225fac52d0f0a1e0428e80e30f1a2d9c47d8bf526c62af413a8c0985323c3a5facbf513870a644e14bf5a8c2307a4e1c9c319b92fc67cf8c1c8d0b1a141c78b6517cf31446228c2f08f251c25b2c6cf16c92f962e2854a978b499c0da4bc3988230e46248c4d27ee312a5ddc71d1e2d2d963c6931b11f622b45b38b6516e22de63858c2a96cf22b44678b6507c2303c6028f1b18112d965be8b751e362de25a9c3d707b2022454d4b4b810e02241ec4b158b4a166456d4b138182032c131916496232a6c01a81cb2a3d2c3656f859d1a292a6e1bc837b00692a16043808503f9069627a81a494db04f430181fd2a3e3e9400e80a4948711e45cb41a588f2069250bd47d097d1de619082e688eb0f7ca9a42fb992631cc48488ab1e3501f603e852b0c06073c2f78a4909c618242a8814325aa112c31c854b0ade10f4a8f87870dc60dcc09a8591167a3e8c30382fb0ef22c444638035090a265c50b83e51a0a2fe45c984f50e3a1e8423a4a178f22285c97c951515e9285e58a83b91951265e58887911ba2359c5fb84f507ca423a463c9e3077225623bcd51f06e61c82394c71d09ea1de2390c3bb078e2ae2371c70d29190bee301807d149214ac0e785ef09c64b5422586390c122cf47d182fa8c13112423dc42d09150bee2a5856f087a547c1b9808f16160ee465042338e3a3a9a047c3bb0e4101f6047807d0c1218c411986e305f6285c27c80e308f63414693879108f21bec98e83e517f111ee22784470a521ca423d83e5174e11e498e8a43132e266c33987af118d285e27c80e3177634e217dcd1f1a5601f411986e305f634ba371c44f088e18c429486070c063d6432685ad0a9a04d421e80351ebe032c31b443d86f219dc3c54233811e01f430486310a5215543018b3d0a9615b42b78a170dc613e4071843d0e522f9c6de83e5046510f6071843d14da0f945e38bf9143311e498e443d8c0615440a1813508f60f945d38479263a290c4cb899b0ce610f45b346e3942e180c03e8631167a023c3048d1f09f20bec37183e517dd285e03e86310c062cf404786091a5613e40718bbb1b762fdc1f28a6c8c1311247c18b531e7917562dd87c6895b180c25644f78d9e3e5a0d2c60923c23c2a03ecb1300f9038e54287030e0a1c045e2407d89ee17543c881a500fa13e40718add12123c5450c86110f3e285c3eb4a199a26349c50c8a1b16c9255627a8d24918f2d2c46340e388921e4407183e518b22ed223ad0890fad038e30588ef12121bec46d8f15115611e458684491a0501f60d284f70baa023c27c8d230892144421f87910c06075c3058a9b1212242c78a88ab11862f0c5f193131f4e3bdc323807d011a038c116847503f607fc0e0813d0ba21dd481b87d7063e06744aa8fee97c713d469b4bc388923402394ccfb0e522b761f28bac8e531e444848f150e523a9c50bc71d1a491ca63088add0c22185c30a879112123c5447787e911161e541dd83c70e521c7427a91bd0ea21f645d68a1724fa2c1619d91988e53) (q (ReplayFast.packedGroup 6 0x31ec4f08b9313ca13d438e8fa70fba1f5c3a882070ee60cec8cc84770de92a7e6548faf29fa1e841f58dcf0fae0f641eb871927421e243c186cd292217ba4cbd3f9132d1ca66c78d910e52321a421c79101c62fbc6e38dc919420f94394c7a10bbb1c74848451780fa07c40e782f5012a181ca5591592456145c2ee83e51752167ca5c884307761ca45c345dd839e52ac3c880e30bf201f42ee859f25ee08b40fc81fb009a029407b841e8bbb1e449f888cf123608cc642451783e2073c17a94ab0a2e0f94a7b451783e2073c03e91592456038c17a94ab0bba1e4404a8607159a2a7a17ac79105ea54a457b843da2b201f40f8922b012a32ec2fc87d1039e112c3038aed087a145c5f284f51f4e08b498b80c1018e54925f2cc7b07da310228bd523195110f603e8be5039e112c3038aed095a17e41b983db07ae547c1f5832b003a30e40928c3d188213d48478593087a36a428b863917ba1c7406484eb06720d94771443d8a621ecc21e4c419ace1c74467891b0fb930f692390371b561e4c298878a97cb2bb46c78bd31a8a33546c8833909ea1c7495c4af785ea54a48ac8aed0f2233bc467891b00fa07c49158dc91b8e073c04a86070e3a4a443ee8af719412a76271848a8c2b0f6c1eb832b15390bd603e81f1039e12b42fc9159187a31042cf8be50fa20bd407183c5196e1854582c3e5172902560e785f9012a17b230ac3c50f2a1e449fd88cf07761b3c474891b19563114624871d09ea27a45ca87d91d4e1d4493e82150c2a2c12624cc5b06e614f43d882b10a6e14c455e4c4599721b4465a4be5839e12b42fc8be498830f146594c3d80fa30a2615c607046530a61e28cac97cb1c34373921923ee17ba37bc3d905b61bda566c71d15992e265cd85cd19c52df65de85cd1aa11dc6339868e86cf14841b382db0ee12cf612591d48efb1c34a5045cda55e1c8c338926285cb1c3434941f183e230940f89159183a0b9460d8c15184211e498e8c230e1a5292172c2e503e307c48ac807d167a2e242e683e5176e0f943be8b7d07ca1f2c792847917652df61f294b08b9b2f945768d270f22242478a890b11662f9c2e68b7d1a7117363c88d6718f61bec3d0860b06d2173437887d697cb2f941dd8c27984e1c2c3818b8e984f31dc3828b8697cb0eec63283bb18be31ac23c8f24971334bc1dd8c66967b2cf45c48c7d077635f25c4cbcf17ca0f945c48bd297cb1e445f28d8f156235125f2c791297e0eec5588c82979f2f943858703179d2f966a0870517712cf6a6f8d8483e301f40f8868522b20b9459e8c1c96fb11e4a164b3da81e2df46048be516792df65b88373121622744598c1b16e214845f394f90a82070421f812516f312b47bc951f0d2200743e78c3896e32dc45bc8b7c85cb01f460b41f1a2b207c4604807d184e2bb43c883732a52242c484889d11663c5446a8d2f185630a4a8f801d00660b942288f930f9e1c346938521187204942a093f91a0a0acc69d4c3983f207f407a80a49853242c4598c2898572bb43c8890b11660dcc1ed8c2983822f9c6934c2795da1e446be8d851b1e2f4c6a283e5156107c60f88c09a4b64e84a5581cb038e0fcc9f383ad0f664b040bc4bd98a423c6a54ecf9305ce27ee00e803308a11bb602582d283e31e441b9915900fa075c0f886ff0e1a302437689091e2a0f1454e8cb10f2a167c792860b17b211e43eb871d198d07c63c8837322b207c421f89fb0dda0f1461386cf0f76290c0e08c2918562dac9c68f9517cd30aea7c8cb098532eeca7c8ce0984f32cc2cf931b27f623ec9058b6a97331dd472d4a43895a3de434649fb8f22456403e94af078a33346688ccb173232f423c87050df514f6339927083e30dcc8ac81f113f6290c367853c948724ec521867305321a42376c3e507be11d4aa08b97173611e43764c0f8c0e53f25b5cb6b0e061c145de4be78a424b125ddcbbb0e061c145df4bbb9ab61c2c5f549fb8f2201f4a57893b01c62f9a49dc6e70a7b0a6434941f186e604d48ac807d177614443e88c0f184e19dc33a84ad13122c440f881ed0c6216fc031806513f614f40db812b078a24ea613c3730d161b3c36f8a43878a038c61383e508ea5504a7d8a4321bd309e1e28791119e23ec54e859f26352a763c8940719da330454e8ce0981f038c604c791295e2f9e1e28be697eb19dc33a8b1097cf334c6688ccb153a32f25ddc373026a1b8c3bf86770cea2c440328067076509e625687130d161a34222827916212c1ea948c1307c22e02524ca4915cd2a1671e87010e0a2f42536c67705261a4250bc6050e26007c04d844d142d29262d08d2e93b70f9495749bd960e36324c4c1cb038e073c04386770cea3d7c4de8b108a8f3fa479c44ad8f0e19dca8f437987ae0f642a3837909591a1660e8e85182d19fe9da8c2515ce0f0c65d444b8196112a304c0850116030406792c68a8f021c0108b5287eb0fd49f6942f1a210a1614284ac87eb34241fa8d2e89f307e493381b8895b29b458843f58b2a34520d2c4690d8d04d6043802b2a3d009e06180d5004e146425b407d895a04d40d28447089e01f41fa85291bf61eac21e89ad16210fd609a84490c0606948e4851109f2113c223807d0c62262461183f517e2193430489db1df6151c2a48a85162210f43d487351dfe1c7461046098c06) (ReplayFast.packedGroup 6 0x4d69b2879106ce04d41f28bb9170e0d3c5de43678f222dac5e78c270e0a0d3e5f385210f420da47c78bc0826b1e4448488d5026a52ec5be41358f2204d2142cab11af5009e19d807d0dc2009c0e780950896071ca5d8682838f4d9419d402785f60cec03e80270f960f941ef94af2a822e6c3059159172e11e4a16931d2a0622bc5d18b9f11361efca888591087e4e32013c6e106ce0de41a786e105f6009c0e34279895a1ca20e3c791038e038c467891b04f20a146da8c9519c61c74a3742858e4632c4a378c6484f31bec305847929fa330c9488c74838f01f41b987770382038c48488d5119e23a40e38b7d1712255413c8db517c21c7435042798b9a2eb20e3c0e3026b242c45988cf12361bec3058be708f253f469f402786f20d3c37082fb026a01f450b82790382127c0438027087a11140e581c7050a2a6c4eb83b713e90a163898a17050a0f5420080d316220a4c8ee443d8f22233c485891b1166182c5f394fd1b123204a378cce826b1c4c1bc834f0dc20bec19d807d06e6290c0e0849f0269009e50b86050e26009c5fa868a826b1c4c1b98a43038204d450b879100fa10f448488d50ba21bc45fa89890a4d1bc63d6868b2a1210fc28e93ff1cb517465e485cd1aed10f61b981350c16242c32688b317ea174428e950886f31b8419d8f9706764724302834f0dc20bec03e923b06f21e445b58bcf184e1c0c382860b0a420da43d08b971782496494843798f22233c4858909087a246c45988d503821e441bc87910de20edca5d8b888de32e2c64a94bb0b990de637d8be70c1611e465e929118e10d3e37082fb06760d3c1b3cf9706750d3e37887910df20de407188cf12360d3c1b383b719c90d9e305836686f301f450b827903821bdc5428b9d0c162f9c82a836684f31c4c3b78279088a0de237cc6f100fa1e4437c80e30eee070437b46f986e61c4c52181c1142e04d43d6807d0dee2a145ce860b17ce19344578bf511361a2c21f93ff27191bde467890b123622cc4de8be71a451bc603e91c90c0a48ec3788b63076e309a378c43d03821e4448588b3119e246c3788be715811bc66bc8cd12a56320a36ec6830f121e0c1bd85ef09c618e4245801f18723ec40a7468387b648c41eb46158f3a345a293c64d0c22297a24fca85173a1c043828be70c162fcc459950088eb0ce43a741af839e12b403e80950bf20cec1b987ad2a121854a8f85390d06127c00e87c316f206bc0a7436786ce1e84948900f0fad0d9e653944319450d3e64b8ca70a4e328a17dc33b069e11d421e91591776538c3c8807d0dc21bc417d83e5177e2f2c5f68b8d06d21e841b38bdf0bf202543038477123a1b74338950311c211cc37c43678f2211e41b386dd9f2e2fa217dc07d06760d3c23a9159087a1b843788bbb29c61e44467890b1212246c45988d50dba1c7417d82b30ee6025430386f68ee71e44467891b19261e843ec87c107d6509217dc07d06760d3c23a9159087a1b8437886dd0e3a1e445dd88cf1236538c69e8c730f4211dc3ec860707d602541ec8d4f05b60bec2e591cc8dbb1e4419d91591776242446a88cf12360d3c21e86e10de23e5c36e46f98a3a17ba378cbbb0f222fac6e283e5119e246c3e087830f520f5c6df83eb28191b765dd807d0dba3704607809488eb45645dd8475069e1e4419d807d1a5610f437088cf1216242448d88b311aa1bc404a860729fa2d7438e86f78fae1f743b983eb0ded1bc65dd807d0df21c743bb8acf05661bc23bbc4ad06e61ca67bc951f13f61a3a37cc43d1a591b86374833a8dbb36c46ae8dc108f2304221ec70d0dca52ec521437981a2034c200837884f31814389876f089a182413c434f8f220cec03e81c1039e071c21e94e322b22eec3bb86f9069e0f945df8bdf171a11e41b4836727ba2fa21a7c1c10f22233c48d82fb19261e841a78db10e3a2bfa1a7c08723920d3c0f690570fb10d3e372870d0e321c8ca5987671b5a0d3c33988f50dc10bee3c8890b1166243c44d85211e360bec2e883690c324bf46a48d590f563ecc36e93ff0e511be63c88bcb07ca233c4858909123622cc46a86f88eef1e446c08daf17d614841f2890b1166174430c8d9d1f6654f221ec1cf03821e4419d807d08ea45645dd88cf1216242448d88b311aa34ac37c843d1a3e1eb41b987910a423c6c5df85cd20be356221ec475087a28fc670443d8f22242c45988cf123614848d88f1b0ba20bec6608acf0fa610f2394c5211e3615040958aee8df335d469e8f1b08f20acc3bb85231822360c37a8d6d1afe1c3438c86730dc25444a508465226d1bc6670946f192510f63789390867707c40e7807d22b248ac17a833b18a6313461784f518a20254303843d2956300423b892111861a14323443d80fa0bd419d8b81189a503c21e83e118250cee19d807d03e2456491582f5012a181c60b859f18463084119892111862fc4323464b87d64b0228bc59f25ed127e22581fb262e021406380c91f1a450437c90e28677307417ad15900fa07c491580e3039e17e417a94ab012a181c28b884306760f945e98bf7178e2fe45c984f508ee246c49088891186191c3258593045a127c5ee433b8f22038c0e784ad0bf21ca4467891b132e2a7c23b833a893f07ec298808d0bde11cc24f44778e3a1e843eb433b92122354467891b11d2))))) (q (q (q (ReplayFast.packedGroup 6 0x33c641b87f300de00141504cef830e4d747b188f30022000c8c74ce980fe3a7a673c0491f69339614a920699c716c43e24ce180aa114266ec103209d335e38686e70d1933462dc8dd888270f8419c8412999f0c9c94b4ccd8b7252f2665c34b082d120e241876499872a043118cc1a8c6343248bc9171ba21c1c6b349178e021c0c6b44357922e4c6a049c09306ad32c606b80d90e75328e14b8b88993f021404584be993b05cc2c58bcd0b11326e3d882b102e60eca64ccb791715325e0b383b2992b05bca67878923fd324e3c087830245323e386844d12752fd689e8bf482d32a6c01a812f039614d40b44bf58e1a1b9c63e829506aa52845fa4c8b8ce63212644c3c9078a24ca642c7b105622af2079c0f30149320e33a84470d152bbe5778ee108223af2567c5f9159d3206349868d0cea114263ec70d13c931e665a8723196d31de386844f1275250e51185a512852f165e281f698eb0eb415d868d18e71e1c3bf83b0850f19dc14982a9050d2fd68f68bf4977f17e45df49e18f2a2782638c6bd0f15316e129919298b314842a14c53855a1cfa628c6e70e1a528433982b118920a648884acf959e17bc8c4822301b931263d886c8849f093c20f4c4583fe07ec0899280977f4b0c5df8034803b19dc00e416982d2048a620c3730d410de63d98378987b32b42ca8cae82a7188c0a94c3988f23f72613c13d2619303e043808907b50076386801c80b304e402c4be981162fa2178c51f1a250bb61768edd1c8a0bbc76442ed85da0bac1788e4085db38fc1768ec698032de4455c5312645069645581a497ef438c2f6449f818a127a5facb7d26921d9a5f7d34916f92fb610f817897d7015c345419598aa0f0456241859ca206540c28de697d310b401a448f891e19d42168690803b0074019946c97cf057c004888097cb10e42444be180ca089408e947302fd2f7e3c286908eef03143bb4bdd8f22503a4f0c79f13c12f4e199873e979b139c2354bcb8ac63a7a5e4d16722ba1daa5dfc5f90a7207345df8bc1953a17ba5dfc5f9159e17ac24581cd1ebd142e285941d1af907260e485ea977b508c2464bbb98c2319c2cf8c6e96fb1db45be8766975b1ec45bc878a962b10ac9a64b0d962a2c325cec3b3173704743c54b8d8e0a396a5c5c7b328512e26973868c86e30dbc1b8803496f30dd45bc4b8780a243425bec4df0a252de61bb803496d713742894b6396c62b642d28d0896c7168c2cf8ade96bb017c9b44a4994923442588c7b30a6a0ddc3c54aad8d0a0f1455647dd8fba4a7c6db860b1b852bfe0b783ac95ef171c90185be955b32ec656859f19652aae556861915552bbe20384091d751ff603087fc95bb05d49004acf8bf217a2566c62b02ea163a560c3c516e522c64588cd29563344457385971a392a7e68685a315c52a06a4d8d0c894f129c3e848ab8f5e1b122e7c7a70a4611e430c88ab222a173a521c3bb18bd28fe93381f8942f186411949f5839e17ba4f2d1ed004d0fdeaa083f693c31e746d249bd818e03142004997849a19b24c4c42b08d9259e16b907305a122ae30c88aa91b31e5447d891b15021ef2459c325080122c61e28c32915f1c74945931a9157148c7c348438f3e1bdc3eb482da7ca1d3a3e9c79f0c32148c94387d68eef032431d47738b7a1f0a3b7c3ed0e5340cca0646fb92361f62285c5210a4635ca281c50b0a06037237ac3c11549174e37a88b10ba51be63d7878b0cf24e9a37bc8a50ad11bc644a882c8dc303bc84b46dd862203c47eb46a18f663ef2341c30d2709179e0788747062640e22eed2eb11cd17463cf85230c324a1c3ed409b81364e3a2e6c1c103f112b627a927c8897259c324441d8f3e17721bdc52311c10cee09e85bb0a990ace116841c838f139499c8490835f01a4880413587ca53e204ad17108e101f62c4858b09ce18da013d1590566009c19d81cf0bf201f404a844b026a1b740d781c6826b01f404a833b039e12b42fc85cd0f563ecc298862d0f1617bc1bd81348b9b17e43e881cf089601f431c80c909c64c5c2f7824b0f024bca159c027039e0aca293c70529e5127e06c851288ef11cc7e4443d86720f8495c4285917e246c14241f189c61232013c02703e20db61b68fc686f314cc3c5434f8f2a0f8497b82fb881240da17ac8d71e2a2f52013c6e9004d0ace1b68f791ec1009e013807d22b20acc60e8c1518362dc4610860b08f2540c7cb8c1e85673eb413cc7c10f8e1eac2e0402780fa0df417a86e122b2009c0e78278826b122c00f814f1871009e01383e51766009c09a807d06fa0bd437082fb07ca1f2c1598bc90c1611e4a818f9717990ace1f28add08f2148450c8bb50e1a50b41f288af116622b444d8921117e0acc5d5859305090ace1f287ab1f661f142c8854102562a5a013c13500fa0df417a86e105f6009c8ac834f1a1a1e4469182b30e162eca159c90911562f9a142c79f0c222362013c07d06fa0bd48ac86e104f20df40138285239207b48ea428583821e4403e837d05ea04d4381890911aa22ac78a86e126ca0bec1bc8285056631f423b8ef51ad50de63c88703119e22fc48488ab17b225542f387910e0624244558bd911aa3c543e087830f521eac5ea8d92826b01f41be82f50dc20bec8ac81351a010d9e3089442826b3e5c8ac8135069f070413cd4bb04f1) (q (ReplayFast.packedGroup 6 0x5ec06291309b6b138421984709b631a6c9a98daf9076234c369428f8d3e0a3c22d4dada35e116c6d4c00d1b4f004c7ed4d9f8e121c143974d9d887617bc2f5868f085a2a726cdc4d70996191a53dc70d14f529a63398a689b3343cc16746258c4a522c2f44d9782de06f26cacd8116f21a826c8c4c509f9361e14b94bb0715361615780dc86e30dc401a81310719360633c84650d9135f628f85951af350642a044318e1a0a5ca898f3b0d1a0e3c2188055026200d221dc7850bd617bc21d8a9c9aef0fac47493089ae73a6c1778e269ab729dc91c4d5985621ec462486c509d21cec19383f908312dae15883ac8dbb132410a86dc8487090c1fdc3fb082d29de1f58a7694f70d7c8144a698dbe1a3252fc35f0efa1b9c3b6876709be481252ed3dd0dd24d9478682d0923f092c20b482d8e3a1e5420d83eb2472247c3f4882c94a7015c5f44a31917e246c32387430fad27ce18793d293c7085c04381032029272e07890c49367016c84949a38d6618d24bbc495273525be269913892bf131c2ad9138929b03fc031822921952526044832901b91f0e266842708b1193608c93868a47082c0af449d8426443a0f7c0ff0cae2daa0f4c5f5275501b624e81ef00da27744d4806700ca0f141dd852303d2272a291ca1f07762734308859100d2019c03283ad1abe0fac1ab86cf0d9228c224ecd5903df07bc53489dd1f9d09961dc89e283df35f46c041e986e60eca036c0d501a218e44ee8a1f00ca018c03681bb03d207bc13289591b0e1932132c59b030907be3e18a6883d3019403181bb03d2251c2d2818483d3019403181bb00d2019c2cc81851b0e25347788ed71d46394c53d90ba81c31c1c24e406d81aa034431c8a1f0046005c0368151029e07bc308894d0c9a294c0328ea300ce3b5c0c08063037a0e6c0f481f31d6e392c0708039213107be011801700da053c0a88a1f13ba26cc1328d7300ca018c0f7426580ca018c3268a6903df0f146bb89f280db27740f78a5f0c9a01b44d98a6900ce0f141dd89f314562752036c1ef14be193406a80d10c7228dc4a6879f143e0344034806700ca008c00b85991de23b5c7518a7b0abe297403681d7029207540c08eb7200220347ef9123054602bc002909880db1e7c50f859900ce3b5c0328ea300d23bc42af8a5d04ca1934a3c80d10046005c036814903aa060475b820b021a40044038813038501b63cf8a1f0b32019c76b80651d4601a4778855f14ba253409e8523030e08141e29063000601b2291c79f143e16640338ed700ca3a8c0348ef10abe29744a68ec503d207cc75b8e4b01c2148c1e389488a4716643cf92ab0c92133445e8f1504e23f843ed4265929a1e7c3268a1f00ce01944e389b70b32148c76b8ea314ba267c132895f027a35e2132ca1f01a2008c0eb81d5295609920f7ca1f01aa034431c806900ce019429585f50bd625bc3268d850f3e25340f789c70b323bc476b8ea30abe29744cf897712be356c132c2652912268a4bbc0651d463e840f48977125d07be50f81ef1b0125de0c38ec483df25343cf852b0bea17ac0e0812500d2019c03280630046005c2cc8ef11dae3a8c2af8a5d03de075c1f38149037a08b40f092350c9107be0338ed700d23bc453d852b0bea17ac03281ef1f4225dca6c896283df01947518023002e05240f481ef1d8a392c0c3820500720f140364d858c9a29a46accd59136525be50f89dd0046005c30889b312de075c0a4930714d235661e28d5913e525be295861112de3e846c383c71ae71f0c6c249dd93ba35cc4f58525878a26a2085c10b0a4a15a26bdc4d504d233e26b9cd731af626a44ee83bb139a1ec46c883eb06ae1b3c518c06700c62894a2e82d706be28c26c9c3ad05ae0fac36783569ae7287c4ee8d730b32284a6c8c06700ca0eb26c6c3bb078e24d26bdcd731af635f63088a1e9af726a44ee8d5980ce01941dd8d5913a9275e1dd89d69af306344974a7b8d46500252ecd791f760e6c37b49dd9ae6287c4ee89c71366184432649dd943e35ec6be8d731b0a0354068863914ba29a4529806900ce01946c68ed71d463bc453d891b13ba226496c895894f71e4c3ed87d7073a1a8c4f187b114f536366bd8d7d1ae616fa4eec06500c6246c490889913b935f66b9864d1afa287a52fca1f0c22182c52f4d878c22251a6bec611142535ee6b98781143e035406886391afa1f3c6c08d850f5a35ec1dc86110c16251c52f85bb0bd212ac9114d858c2229a26c0c64d146d35f651b8a1f0c9a18443058a5f0bea1f426bdc61113a935e6033806507320e5c74c4d6f9ade26a26b6c023002e35b26bbc24b037935ce3d58d73146d35d609685449ae726a43d98d6f877627326b6c1bd0376092c0a84d6b8f6637aa6b3c60706ad359614b82ce9abf019c03287870efe0eca6aec36b1f8d356e03380651ab30fcc1d64d578dd24d923f5c51f0fd61ef26aac71106b21d9a53bc3370831294e2aa8a5314ba164c53b4d53a8a651426a8c4c726b9338e189926890730e6c41c4b198f56338a4fac5f913e90cee301833a92771c3449d428396320a0a6a7c71323e1054e2f981529a9717d491647738f5a1dca6a4c05f1d41351e02e90089a83081c8cc4d3f864e460a25dc30f1fe112e625d87cf097134f61cb93ac9a1b0c44400884f268933e6351901f26a1) (ReplayFast.packedGroup 6 0x13dc0a989c5004209641e28a048043292c541870325aa296c116878d14ea167c0108a670a3e0f14502824b12fa0f9ca4c402194962a0c3818021011600b400c802b010e14c45df85f112fa181c1f392f682a717b496a8021011600b400c802b010e1b3c75781530e524b0c2988bbf0f9e17c430389790ce61144345497989ee1b444df8a5714e625e42cf879514620f9c737472982a61ca2522c26114030214043927893e33abc4da8a63147613d479e927d07ca263a4e0c9c10b2a167c53149c194a2166452a4729819e032c04580870c721ca20a9c5ed09ee1b4406780cd0116021c36781530be61cec2f7843b0f02033c0168a2908d21b0a2f6c9c1010e022c2fb85ed010a3d1c389937a938317dc71a8a88934b47944b249a1860a1bba327c4f50c9d25961f28091025a079a377c3c513ed077e50d8085010e07dc27b8bf712ca25844e08e2b03be1bbc379878d0f2a26844d2830513020fa4467891b191126863c683e32066327a4b2d1d5010a021c0fb92d509ee26844b28a0113e238ac0ef83e7025a1bbc3798e610f764b544f884f70f1a37bc52295109bdf033c066873e92db4b544b680870b2a167c4b8815312e937761e289f0993f1e54644c7d907d62d2a607c51f0b2a15025fbca2d010a021c0fb896903be38ac37989ad25aa033c0428087141e04b45a58ea31cc1291621f921e927f1c4c49f41db9c62076a0efc08b010a021c71d8a451d62077c7174b13810a021c8b14a45811602140438e3b1cb925761f2895c927f18042248c9e926f3fc427b893f1fe213dc043893693430f1427b4937a956268449983bb126d26861e389a0927f322449f83c7134926565228995174d13de27b8a389513033c065808b010e2fda394c5f10f12303a27bc729005a00a400c802b09ee4d32494c085010e07dc04489291bb929f62fd91c8940f04b470d49e7810e5412394cff10e5127263c187870d8526ae1a88f5892b70ac416b47299be637bc4e489e7140e256c6f789e713921e445a583eb1be225fc1f38729060a26745438a7b0e0a1c643d092cc8e53256c367872900d62d2c6f789c90f2237c44bf83e713561054066802b05ae0ae40678089010e0f6c3398783162526ae8ea841f15122d2c1f589e70112021c1a8899d07b61c243d087830f0e40cca0687d9135629f26f8d2dd0496107c1a8802692b737bc4e489e70772256a6f7c6cf0112021c3e0878307b51eb63d687c4925302247158e651c9e061c49441dd9c6e077475646098e261822394cdf30e51297e3868a5e94f3077471947298d9e37bc39486731e7a29e433980cf0112021c1ed878306be2c4a53cc0cd01820d943be82971f2e4af2394c6cf1bde1ca4044808714f20f6a394c08501121ca438a8295060d1ca61638ff1019a0304367872906ca1c34346877f0f824af2394c089010e2d2c1af83eb07b638e4a5d89c9133a29f4544879107ca1ca26f7c089010e1b3c5a583eb1be23fc480483db0f061f0454389c9133a29f43c889da94f329e43c18dee9be3033c04480870d9e19cc8048ff107b63e5c3c189c9133a2c4c3c883e50e1a54443e889e5087e1db44bf84ef095e4c545264a79819a033c39f802b057237c434f8a78a013021404492e29feb1e0c9eb4df78c7217cc2f74df386e6303a6f7c7c114f929e606680cf0e7e033401582b9011637cc0448def1bee1a6453c4def9bde1bcc6fb4a07876e281a7f8c089010e483a7f7c8ff1fd342e49a04dfd8a6217c26f8cdfd0d3637c27eec71323b93f5e389868a9fab180422493771a9d3f3e38188ce9f931c5c7934b53806a074c5a94fbf8f1a1b447554fbd87d2233a7dcc39b1b893ed63218209047d3ec627490dc9f5f0edc6374fad8bca3d4a7d2c26905453e561298666985330a460b4f938fda01ba7c7d0bd00e53e2625991a696af0f1460c412b96ae04ac5974f8782ee00bc15c4f83869a0ab416b4deb81e237aa2e9c70308f2174a7bcc353061117862b68f5c887310e42f084909eb30a5438a83089e7b0a5438a868c9e7303ec12e4f318c0211242a54c99993200d2667c4eb199d3c9638691b297cb14c45f24de380b601740308de29e4303a43a58dc09e371f3c0fd4e859d0a41f2785c5291dff1ecc0b7858a8def147c3cf90530c22164c37b4efb8be617fc0ea40f3884a11fc9a78440808b01140794ef78a52477a77ad2e10bf616ac777c0550a953b8e0b781ba99cb1c546724ee18eb64f1a76fc7130d253b7630185509daf0e5c7644e2981120cb466e41d983be07647144c5d872e3172587cda5161e165c6c54ec986360a92763c69f1b593b1634f831b20413af626a89989d77136c2374e8d85620b42737c78f119d398e34f86a31d19395e72b8e0e9cbf0b047134ccb81fe3ca401680dd07f2332a0edce1f1cbe076c7374e579cae076c7314ea386661cea750c8291099379e0c48199033a379a74dc4e3268d11ee252847a9d33213c19e4e85a1020cf2728c7d109623942729c829047d39463b081050a2939361f591ba9c8b031406c85149c8316e40df447b89b211ea20ec41d1a7538fe113817c9c7b064c1168de51c99389e1d284169bf7410c9a94deb86263f546714dc784d60bac9374dc5840a41840ae4dc381020c341758fd69b830c341a14dbb84d20a826dbc2271e6108ee077823a97db04645f6417b82fa))) (q (ReplayFast.packedGroup 6 0x1afc7078f5d0afe20e641c8e06940f1ab471186bf1c1e1a54199832d0e663854708902b2086212c7a38e1d0e964d12502ce0725124292500c22d040a080c7038e09271e19324ffc4e30116019c100874701e2131c4ff845b204a224c4e58501092618f454e9399006238241068203041638547058e07065e0e9406e939704aa05da4ffc42108462a747ad8e170bee4a624fbd213254926fe4df8dd693df109c70d84231c2e0044003800d06261d1c07884c700c2200c05f9097112a205c24985010c7a27bc7108e9b273217240e28e0893df03c43a38501062618fc4898e1f1c1643d44d98dd687c327bc67186990e8e131c1f089f188b6237e4e0887c87c31d1c18980f113de0d041f08699098e018400688df08be21f481288d11176224c81386d71b3e14041f786172069237e0068747062603c44f7834107c21a6426380611ba627c444988df204e14046cf86130f3e0fbc81b49f18e8e1a6446286d293df1a643a380f1098e212c4289025112a49ac22f89cb0a02108421386110926386c54e8e20938b384c3a380f1137e388c4e289d990fa1fd4856926a938b1a644e0c8d10da526fe18980f11d7a383c3a382bf1c1a00f403887f5109e0d0417482eb274238424ddc2c50596383c6bd8e0c93730d0c4dac4111c1526c626e89a18cae18e24bdc4c709aa38747128f55265a14348c342df84de0b7c9a88e1885bf09bc18e82cb1c1a0bac1508fd90d2a0e4c9148e1b0de60b7c817884912f6387479780311cd63ff4705497b8e8e25ea45bc99308d11f867128f290afe38843f087d51c291f867128f290afe388426b85751c3e3cbc34a857b0aaa136c07f8065044a49ec7088319134217244d886b30d62383c1d0811b04de39ac70582090c8218843f088b69363389411280ff09b6019493d8e1106323ca42bf8e2109ae3cbc34a857b1ed2388c01080dd065e383c13782a1107621a439786f31c364a8408c8ce7134b36c470649a19c4a089407f84db00ca49ec70883191e5215fc71084d71e5e1a544d08e230042037419783251c1e384c13784910542386c41d86f310d2449a4d0ce25044a03fc26d806524f6384418c8f290afe388426b8f2f0d2a1acc1658e0f1c1a3dcc70d86f30e5e37ec46f499b81f6069c7ff80190036007c735857f1c4215ec4d089a50faa38541d0899a934b385c23384db0972125467f499b80d2266a4d0c57f1c4215ec03484e10faa38541d0899ba53a1ac44b349958d46108c26a8460932715fc4c8c7d51c41263e26580eb0e8e454c83f498da186163a4c3cb631491126624c8987078e0f0c6644987980a0f24617498192361f763ec87950fb925f62b9856b0f1515f62bb857d1f8525ee078903a91ef23dc6f6818d1d2523de0cf88f692f31cdc16c497599aa2d040968c128bf305d43d98588839317e40e4449b8d7e4a5224ccaf5154e0f145634495892a39fc24c8e1c892b126c24a8e1a92e70c444d9497181d64424377496d830e058a4b4c42324d52586102855b02c5257626386450a0124de0b785be8e53135c44046fd80aa0542377c4951b2119861f193fc87ab0f6c11083d48c2b091433546098cc241ea2f6c6371512037228bc79f0c2913de922938c83eb379471e8dda83bf12a42ec8e9a8043008438686cf1946077c4f7851709ed077e010870d126e033c06686cf14f60d7c90e92ef23aa1f4439f9511095e41ea0a9c259082d0086010893703ea077c0a98609150611e44cd8a5b0116021401480191fe217b44e2815112fa024450346098042054c0ef8e3909ee1e3451684790c12233c484891b11aa38e437e8b4a8c13077c49b8ff112ba17b695f802682a7054c51a4543887e3f5a0a9c1df1c7207d4010893709ee1e3436786d1130e054c5058ff1135a37c41f2890b113a150c514415382a627ba2a1c67312d23f5c507843f0a4204b42a141f583be054c4f78ff1126e28d40fa8a2d004224fc5058479130e13dc4ca878d12ba23bc4458969126e13dc0458085012225ec51187bb0b72391a0fac24b1625077e27b86cf146a1b446728a2882a713dc7f8851680433fc404280290032021c0a9802103ea054497d81de8a2f0f144d641f5a5aa077e4dc84f70776276404483c524b627da010c15300520064010815125aa286a010c1df126e054c09284f70116021c12681f5049604f428b8ed1210617bc3038785135a182427b89c1045a24dc3c686cf004227c44ff8ddd1f52303a0efc153126e13dc0ef824d03ea092c54485178dde26e20efc153024a13dc014801902a24b5449f89b9134225cc1f38a3d045a13dc4c889950122079c411878d0f99054e27b878d0116021c0ef822d14364b542f681530e5225e44ca8a0112ba25c429885f10c0e25844b689b10a2e26ea4b6c08b010e14c42f8860725861f3c4ca92d509ee1e34367896d137e167c4c68fbd1f4e246c27794c31d4d25b64ca92d509ee1e3452a8a41134a264a4b0c96d137e25d24aec96107ce25724b0c96107d226024b8c4f7045a4b542f6872902a625e450089c1140a26544b88a31136925c696a8971131e28c4528498f8f1a04b44c792f5147525c64b88a318c2226fa4c7c12d242a493c4d2898e940b26ec52a8a63148225d44c9851f025a48dc4b249ff878a27fa4dfc78d25ed25e606580c1060a2912394c1530be647220a9c5ed126e) (q (ReplayFast.packedGroup 6 0x327e07d8555193e381c0d38cd514c2108c70b4c9f8ab6158c64f8e1f1c420b3426e8e1317ee387266ac219034e05e400d8f2d1c3a26ec664c2cd1c25328e21384cd0f86116c4488e250d4625de1628e0e912315544488c9f1c0e08644bb4c9f8aaa03ec2ad85631c3e38840d990f50cb243a47a985c10c0648224bbc0fb034e05e45f6817d2652006c7048393064e0ccc19683311e5a384c70a8e111c1e3874078826f1fc122462aa80d909d638842ab85631c3e381c0d9817900363d3a246c423098e0084587828f1c2603c43a589f10d3e383c198848d08b232242728e1b0dde22444bb4c8981f6018c86e80dd1c0e0874a74448d8086108c43b887112ee4e6c70d849310fe1fdc43e88d1185e375c587828f09ca384c3a5848d0da530be0758070891b1a64712869f1c1e0cc4033887f0fee409401084c700c203c48ce848d1bae03ec06e82010436409c1888e14851f077c70f90f51c2e108c26382c71c1a010c1478c058582383a587c1df1c3e43d470b8423161d077e0ef8e17084630ba587ce250e86237a0efc02101f6018c2638061185e003400984271c36077c60284e5161e1a7c22a8e0f0662437406e8e070402087410d8e211c2a18fc7a18e131912203c3dd8191115216a2587c0fb00c6131c22f85550ab6155c7038e210432069c5f69329199e3d5470483311c2638541068e0f01e24d6a0efcc2f084e386c2c886cf098e114c71283e10d32384c3dd8c9f08be15542ad85571c0e388410c81a71c7e05e40ef87ad058204742a686c7161d327e3a18699193d30be6178e250d3249ac3a18c9f90fa23448bc4c2f81f6131c602845b08b21a7c2aa855b0aae383c7038e21066208640d384eb2651301601080fb00c6131c43d887d204a3d8c7ef8893185e32247098c051825322607d8063064e333c94e80dd21ba388470a82171c0e49dc1cc849c985f4094449887d1fbe21ec45384c701b613ac71085570c7e304c70987bb0b5206441638e071c1a0b04707869f1a7a09a48928e15072610549cb4c1381e21d2c2804c058c7e388410e80dd06160cb41988e111c1e09bc34f82a097ef43d470b842307c226ec71149bf9c3e43d470b49bb937626fa246c69500fe38240418e1b010238441f0869f1c4a383c27293c7091a4e842efc5df254527fe17583408c271354472909b08be27bc70d861313fe38825b1c4db09b2137c70c8e1b1c4a0b047098b63058a388a5b1c42716271d1446fc69911be49aa563cf5d1c312a0e0c4900094cf299c6eb84111c262a0c704807f1fb609a4544c2c71c192a0e5398a7587a63842539c08126cd299e02f861694c715c431c46178332185c1cb8e15147a22047ed87ed000a4e7252bc0810106384470d84d924f5185e15290051ff600047c943358596388c3a280490d46135419a80ed1c163d3470f87bb0dae23347fc8ffb14ad0cd61658e230e8a0c7426a86a314b6212c07f8063066e36b41a1820107de385430b85e71c4233e426e842724f60cd470d4a5b8d461354812904314af116c52ac01326a129461f08e2313ee292e1658dd693ef03c418e8ebc866b384c7088315066a375c0748ebc933711ec70b433589b2384c708831504de1a8c1509043109620ec38c829b0116018c07f80490596388c3a2899b1c2a0cd448887d501ba382c10e8e20933721fc35184d5133638844fb8e0b1e9a387c2ab845e93ef03b41048a409337136411489f71336382c1018a011c121794246499b90fe266a471c2eb11c5291626e806301fe0ccc7aa802120a2388a514c4cd098e386c70e808b129927de186826f0d3e0a8441d887f045202043a283e109aa28b470e80ed09ba382c4cdc65b13ed21a62f28f728c3f02b434d902b107621a452286f31c3628a47b94617861e1a6c2f382a11076225443f87450536135c520820f0426082430b861f1c12381c705850108be069c70e8e1917da435c4cd45e78e8a1a6c010830f00be099c0058013000a09bc708832b05ce0ba41e983411c12212c81287f124d601c470c8dd70bce388426b820f1459179e034832b09ce08a44a6927b1c3a03ec26585e70406382a522c7450d360084187912709aa132c26b8e191c3a38840348229149600141378e110656468c4a68e0b1bae291403882a50fea0e4c42790470801292e3a2869b061e36bc1504a49879241fa522d04310964212520c7450d3628b451ec08100fe28ee7088a3187a63822516c30f00be3f6c81c826704de0ba4a8e8e109453080451484ef14624a147058203041228b2518c43309c201a43a2869b0e32008493d8e1104de40ac7b888371ff60bac7b187ed1c1a52442528e17233a375c79490730fc23da42aa85310302381c673839b02120582514c69b0176080470e83e11c3201a427084331ee628c470a8a2924f63844815883b112a272c51ac493091528c610a820d145b38842f28e089453387419b86cf0e8a0a6c5148e090406382c07d82d694531a6c05d85e51c420f4c708902b10762254511c6170a01286e70e8695061e282c010806b066e1fe426384cb099238647128e2100d2281c70581071eaa38549b98e070afe3d72505c001001645b2503c695043a139c03486bf0d5a383c711830f0042281c8d180dd1c3a03ec6eb8a0f1416386a507c083098a1fe2505c4e7043a01a43568e230042281c06e80fb1bae) (ReplayFast.packedGroup 6 0x82431085c908b21f0c21084231c36122470b8f2b095219a2124c16f13423fe41248e0b0412060406f80c9018a030c3fe84291c3a04147198e131c1e10447138cae8853190c68a4249830208b494282490202095412b81a91c26387c31f855716b6354466c913908b2229c20684291f36169a71fc0df20fd38f60358101036a26840b7818101be032471d912b1c32109c6654e3b820a38740808e0b01be03240628e17251a41dc3f687f710de225423e84fb0b9218f432186331c4138be10383111101332e22d90bd20fd071e1d28e1506620e8c1d589a102ce05ac03283930116139406e80df1996387c0d48e0b1c5e38442ef81c726ae1adca694e2f8812081c0408317232d177e198827d278e071c9ab85df05cd38ae0408317204d332e06f84e5011601ac19881810b2206fc0808e130622101c60287f30fea2174427900b0686388c3a08ac78d5e1ce24d0c16b00ca06041c984c30752375c4d08e2f158e386426684d51c56386c7128e0f01160cc406e4ac782de130c237806502de0ea44d081bf1c7238746eb80b102d606041c98ccb1c4a134426b8e1b1c42022c56391a3056e383a665c6951c521afc7088e0f19964cda71cc0b10176131c26284c90996386470d8e211c4a022c6da8ccf140e384a4d0c3a91bae02c405e84c302de06041c989a11c3a131c26284cb1c32386c712912b1b6a385c34a86bf20ee383c3f68ffb054926861d48dd7016202f4261816f02d6060471a8e1909a626847104e35872644ac75d84691c2e1a543d89171007e0e8c9e88e0e875306ac1d44ac782de38d47108ac700d6130c277816f02d606041c98e39134206fa71cc065250a38aa71ac4d3158d38ce18783151c2642d470844bb89be26821d4c16f034e38cc70e84bb1c2a0e841d48e351c32135471bca290666389271ad1711e5138ce0b78e329c5f05bc71781bf01fe3874719c4c7098a3864718cf5d1c3538be05880bb250a040426384c50992132c7098e191c3638847128a071b6912ee25d80ff037d12ee25d81be9c5702c405e84c3099a135470d8e25011603741968e1104de0a7c665cfe320fd12ee705816f02ce05ac0328181072602ec2618e1f0812153c70c84cd09a6135470d8e211c4a022c06e8331065a0c9c7078e111c2609bc25d883503ae4e1c704454f99963ca49d28ebb0a9e30f40d08cba9bf7427493a4c0580ce41f40378e0d006e09d401f8035213a385a4e7c181033e41b470f489188b61a7c60247e7a1ea385c0d986591bf6386407d90e91c563874263842300c2018c7a790730032006c706906d091a381c71181fd059a0b147128e131c1e3d5444880f11bba0e6c70a83ad08b2273c10887e69c5707bc89e8f449bf749942b693dd0b8937be10082050406381c70481ab0ae204640bc49bb81de0184262808300c60b347098ddd1376224c8138207041208141018e151c42381c70481191bde25746f8ce1f035641b26f7c0870e821d1c71291871ea936c61d28e0e93771314213902508b61a540778061010637744dd8e210412190c440888f122636c43a08747018e03246f6c73d1c4926ee6ee90250f86155482189bb040e08141018e151c0e38249338393074a383c6f2d3c31bc926ee4dd8de5859638324ddcddd00c2020c26280ef1102211c21390431bba0b144dd8e0f1c4a104469e938b0686385434a8741225937761878976994709a418784c700c203c406484eb09ca388470d80831946382c10486431102409c44790251b61376e208823e9b63131c27d87c3251a158c2ab8a611b5f381c0d58e1e9947020c2638061194621f48128fdf204e0a7c109820f0726381c8c58e089947109c6518d9f88b61a7c711497380c2384c078803d00e21fb47fc8ffb12e6383c187826913ee0a7c712839309d613947108e1b1dda1f0c109820f0aaa381c9338e0892e7384c078803d00e21fdc44a87ed1ff2130c6cf8695138a389427584e51c42386c04187c30aaa158c2ab8e071c3e06a47c38bed074a382470a820d12e5367e26180f12136386c2728e250e8e184e30985009b2300f48d24cf982fe381a673cf5529d128a62698a291c41335666a8e0f032233e467380bd06220c4c70a8e250f86117c70d869509ca2f4a67cc06710f621fc7b187f7267e25840b081631c12382c00180ad0422084c043806f1c2a38846eb832f01f60b144a68f551c462c3c70e4ce799aa383c0c88ce71bae03a483e87ed100a05840b1801101761162673c19119ce131c0788459001a404c70582c503be388a673c0670322387467280bb09aa133426981631c4a386c710880d0662022c514884f10be468c70a8e0b080e244487783cd20161e543848f8099cb164489c8e1700961f0c22c8e1b08424df266ac191061e0e6c13493c3276220dc41d8f6310fe05840088458993f003c14f41fd8e32327c0fe8e07059a384c66a818112ee0c4c26a86a307360a9441b883b1ec621fc9af816099ab03ec5308e170846335479689bb1c39335607d8a611c2e327c0248e0d12ee2fde4ca86a310fa3f7c9a941fd9c4a327c07d81a714c2385c0fe8e1d05963cb4706801b059a0b147358e131c1e39dc1c9899520464f0a0feccc91c4a135464f80fb034e298470b842308b2409444984ef04322fdc3a380f11396387c28084950c7a18fc12e8e2109c618dc9cc85d903f9)))) (q (q (ReplayFast.packedGroup 6 0x130c36782c11c261dac07888c51c3e43d425c928d1a0523163dd863f0a021b6644988c50db1403e890816288fb11f427f5009864a086c07e8063058e0b347068e2304d2008473582a3253a23d441d84e91c3a234c712874322f13fc687a82c7059a1dc27a2d2291c353ac6235842b1c2d39961088311080e39946eb80e9031a465480d4e65866e03ec0d987e720e63ffc7108019003e399406c87d508d6389435686bf05a1399603483370faa3894274915d2746037415782d09c53156c0c8816299130c34100821d0436085c10c8e211c2a38247038407073249dc1f888632022127445d8e1894c313a407d806301124c7c1968e1501ba437418d8201043a085c7038e211c120e7493b88bb101a219c7ef93c31c1a0b1c709840707e122ee99f91750aaa387c7a7801f0bad18361658e0d1a7a20dc7b18833205e0b347098397063609a40fe8e250c1a3844044832d1176036410b82191912399470448bb865a022407d80631c52387465180dc8c1b0b2c7588e0c89ff03ec1658e0d04d20a6c031931f1c220c541668e1311760bac14f8833205e0b7223ec97709c2136c27384c300c603ec10d8f451c4a332418e82cb1c1a09a414d805f1c36020c7108e1d01e21d1c5308e17251a22ec14f88331076410c4418895204e11f430684fe94c33834134829b01f629840d388bb1c0e0a7c7ef933c9e8b0ccc9d184e9005a0372735c0210d3e1a6c70c91031c4922ee1c980fb1c1e0e6c45bce071cd6069c898472f81da382c0788e1d015e037c031902b054a0a847088269011238341cb839b1c2a381c98f90f109b6389419a8e18894f38943a384cb01e21a5418580db0aaa22dc703805d04223c0c70783291c22403445d872f0de61f5470d8e21094e3dca781c21100ba0e745329027207e410c00782a694cb00240058a6499871d1c078830b065e0cac7078e1114a238348158f6f13fd22de23288b6953b0204137935a894f11943938e250aaa15fc7038a9d0d2a17947048e891c261764040830b0926330c2538e1c9d130c2c19183251c1e3854137839d11c5330e105805d10d1238e153880b267d21a63a38e888e4f389406384cb09aa135c2688e1d1c32388470d856d1c3e15b4a488f731e06188c7a287bf0e4e330c69c418f8d2a1554707826f1c3e381c0c78e1506661ebc1098e210d621e142bb86cc8d63381c1098e210416382434a855504de387c0c78e15064a384c1998e250f5e036c06980cd0b1611944348e1b0de6238c706827b006a047c358861f1c45063e18580c704220e7415388371ec6058c0c781811ffe375a6ddc6950616012c02b8dd71c1a4a24075907d0fda3fec7f88e11065236ec7074ff19c1a1a547cd82af1c1d3f8e3a087471f53146470e4fa7840a081c1a0ce07074a385218bc0810d7e386403086af1c46037c06480c5018e030418b8dd701fe03ec2b08e1d1c16384c263874b061a0bac81c83410412214471088951bde257470f431784d6037c01e80710fda1fbc18b882f1c260bac1464317820a387418b84c70996386435f8e24862f040470581051c3a037c06480c5100a3fe401e869501023e9c70c85e311ca30bc2aa80110fe620a47d480b9062e0c6470a8e250d6e1af47f08e07030e158c0ae8e21072643fc31c84030c7a08fa7f0c3a502fe2e6e08d8b9a9f53016c48a88811c0e080c1038e091c2a0e949334fa7820a387401e8c2f0d2a1fb43fa8ffb11a23e6c70786bf0d66389471187430da53e6e135831505413e060828e1d098a131c26484cb1c3638647108e25086615fc2eb4f5b9fc601c27acc0fd1bae00f40808e0b020a387406f80c7040a061c7ac8e0f1f0213142638f5b1c36386415c8db5072615540378fe512d93e0606f80fd1bae04047058f591c1e061c102803d010203240638f9b1c323e0415c839300de24543f68317100a38540b1839f074e155404a4f9b8202382c07e8dd7030e0814040805b020a387406f80c9018a33bc2b1907d0aaa38843f687f70fe2220444a8e2b06323854712912d0e8242a431c4f81806603242354f5b898a131c2648e1b1c3238842be8db49eb3081418a90e09e8f06040c38f4382ee381a768c30d1d630bac16e4cf98aaa158c67c4eaf8426083c1048e071c12382c8c589731bad3ab6197802f023e3ab43c58b8b0f5e0ae2756c031005e021c19780670d6e0ae48ae94271d374d247aa4e7f9ff2201473f8393074a381c749c18d02c539fe78c8f0d1c3239de34a845e9ccb4cfc7034e618afe388272ec4c92119393e2658e1c9bef37dc31d4e47a1c2383a6a8ce1d01e233225f3c555063a33645f3869b1c460b2c9ec8e0c99b320dc7b1839b02c52f9e18e839b05492d6e008801302be202c1504a8390f621f47b18fdf02be22d600782a0914f224c447901117cd19366f485a78d2a1a7c39e875b1c45158603180fd01b912a61c983a51506381a138d1930c99092671082490aae387c0d48e0b041215742b08ffb13420e4c0c0805b01be12a470a83a51c1e41fc3f987f710522254138888100160a7a138c20901be032406280c31ba60c3c719831d1c3a190c489823f09f6103c38388cf121223a4138874f0d3e0a8a254c20910c226841c9818100b6037c20484291c5e384c0828e1d0c86410411f442981660fc2124ce211342092471088b51ff2032431e82571c16) (q (ReplayFast.packedGroup 6 0x3d8c0b185550ac6388411189b081f703fc1cc80431c1610241f5815501f6385c16082c51c26105c24681fd050231cc5c182eb1f0a3842246c3110732102410282e921de211c43083f083fb03b4204820500c20a2434693a10e1a12c470885150986370a07dc3990086382c20483eb02aa03ec63982c5034310fc144868e81f7010c160841718a9010e07d81fd1c46063c0d08e19057a38342468e1d0bae010c70f8b630cc63b7c289433f8732381a021c18f057a38342eb8e170342386402181fd1c46123470e88c51c2a008407d8063116e0e6419f45d7831e0b0470982bd1c1a068470c88c51c2a43d43978e1f034e381c1cc84418ab63352021c1a11c3207f4711818f057a38342468e1d118a008403182ad2346388402190f50e5e387c3d68c950f76155c68e4043831e0ab40d08e1903fa388c15e8e0d091a38741608e130042018c70b84230086381c10c8b128087063c15e8e0d1c2e010c0d08e19084607f47118063091a387401082ad2346388426988c51c2a0e4c07d833f0ac6387c22c866310ee21c422084930faa144c26f8e24867f08442ad8e2919aa203c709887f064625bc8d18e208343063c0d081df8582384a0d0c0fb03fa388c010818f0342077c71281a70e5e231470a87450bae101c19f45d79c4638943a28311066e385c26184e709b613847108e1d0ed6386c25c8495042a020c5238868867f063c15e8e0d118a3854188821901f6018c4a48e1105d609ac19f883f27d1077e1988fb08343063c4628e1503fa388c01080fb1c0e0684710821d0fce139c70f90b11c26175c1cc840703bd175e0c7806301f608740fe8e23004203741988e252162384c3f38e1f118a385442d884b10ae201410e82110732101c0c88ce302c638742aa847d8cb618e20d0c18f118a385470381a1051f1f5471241a18342203442f818f118a38540fe8e230582384c1cc84071cca387c0efc191201506860c788c51c2a07f4711802101f6018c19884e901ba085c7049277073222ea0c7c0fb1c1e179c0c78e1f0366068470c8a611e9e41cc708801f006e3834137915d0d2a40ac419882f051a0bac7f88e128343063c70f87e71c4243d470b85e71c1e07f4711802101f6018c34f842309a6116c43e90251fbe224c8158e11065a0684703821921ba33742728e1d1c360a3c70980f10e961bba0d0ce0f03fa388c34f818f1c3e43d470b84230fce3884269845b10fa3f7c43d8f6307360a8c007849c831f179c70781fd1c46008407d8063031e385c0ef8e1d09be068470c842308fa384498f832d1c2a468c86e8e211c0e134c1ce8ec488fb383c0fe8e230342386434f85e703be387426f818f1c2e008407d80630bae035c19983271c2a384c23e860d2056381c41d887f279215542ab817d17da38841c98e0922ae100c41a460d873a3f6441d887f0ab64f222ebce0f04de0c5426f8cdd2346437430641df8bce383c0fe8e23004203ec03181df1c3213a45308e11062a09bc2eb80dd21ba0874306c21b042e381c7108e151c1215641ce907911c5175e2f38e0f03fa388c19983271c2a384c078874b072e4d147b78fd88343179c27481fd1c46008407d81a11c0e069c86e9073064e0b420d0c5e703fa063c07d81a120e63ffc00f877122b9068670785e714c2384427481fd1c4600840c0847d1c2643f41938e09042e15820c7c5910bce383c0fe8e230e5e069c703839b0f76063c70e81df1c3213a4530842b1c2245742eb847d0342384c637900915fd063e0fe8e230e5e1eec70781a71c0e0e6c2c887c7031e386434f855b1a6a31bc68e8ff50d41063e2f384df0e5e069c70381810096164470781fd1c4600845308f37274a384434a855508fa40ac66c8e130402063c47a45e783fa388c30690f51c3e1eec7078e250d36179c70693531076234c36a472f80961ffa2f3c60d21ea387c0fe8e231c1e389434d831d058e384c3a285e68c1b07f47118e0f1c4a1a6c18e860d1122387c4d282c71c26179e3dd86d7119a3fec76b82a10e5e179c70a48919c4a18340fe8e231c1e26940d990a28c1b385c0fe8e231c1e1a6c3a087430e8a387470982c71c1a4d4c41d887f11a613fc70f87e70cc6388479a84d71c32108c44844ff8f761b5223ec26f061e07f4711802101f6018c0c081a71c0e0e6c644829f01ba20dc199885d1c2a101c80541fd88fa38640fe84ff1c2911f64bb80fb0596383414d847d1c2a0c6c1668e13072e34f4203883720863d8c42e884b137e389453093a31c22007c1758fff1e9e0cf40d38e1f1aa2183470349bf8596383423e8e151a7a410c425883710ba3d8c1668e13080e0e5c14d8ce31c3a26fc7038e650c1a387a4dfc2cb1c1a11f470a8d3d2086212c1668e13080e338c70e84db0432069c4c991328c1b38540aa819104220eb41e681630ab23c1432d8e2089ff0b143068e0e83fb07f471288c51c1e0b2c1668e0d1c2613fc26f8ca31c392316809832f043603ec03182bd05820b147068e131c46008446280dd1c322c3c26f8e1d091b12340ef89be961f00840318e25161e1a643a28e1d23463d3426c8e211c3e386c3dd85570f86539c36b5013865e086c03180190092012c7068e1705820b147098e23118a3864211848d1c3a2c4e66e8b131c49231603180fb0436008419780dd09b638742748e250e86138470d84e71c42) (ReplayFast.packedGroup 6 0x5ac414885d047e402c1e6863d161d2e0e10c82171c0e40047044b639272375c01e8393040203a403787ed10c220144668b131c29233610d82250442382c4668e069627101c18883f092730ac41c9820100860b0415e89391c16383470380ab1c4a0fec58981b916c6203480081631c12155411092951c2a03ec70c4b638156389470982b10726219c5b1919f1c292d8e06c8bd29627010c7058e1308222b12587c7b50b8a387a49cc2b10726010c70582c11c26104407680d9044a389c1d183ab02ea05ac70a89391596025449e8ad11c32115c6a04ab7831a375a533c1891c15298601e8e0c948f33247114a23844e08a410e8e070456382a4f8c219033a382a4dfce1f2512066c10c8e0a936306647058219134b0634703496f9c0e08640cc8e0a918b135426b84d11c3220fe71085e11c35207e2b1845e815702ac10d82210452382c7048e21103e01fc0c388351bad02ae70a831f0156010c16282c11c16388c709818908161d1407683990686212c80890011c121f5446240ab9c2a375c41f807f000200240558e09042e382c0c3806f11c31fb44029184907f375c0c68e15107e382c10e8990907f375c70a831f02aa08b41158e2305860afc70981b5082e38342058915107e1cac568481f844208a47048e2100fe207c41ac4d7058a0b047118e1306261d140768411267a213c1a1481f8452388426b82211c1201fc10080d91bae039c3068bcb103e3862306c313106a183246fc3991c2920fe6eb822b122a388c26a86b31c3110e63438e16845738541cc822b1c4a375c07382010872383401e909900de38243f68223100a38844b685550ac6126c70c4439845638946eb80e71c2a20fc70c843920fe38843f68223100a23361da8e08918b088c71048719bae3854205831101ce21c47068e8505d222ee17593351c2108ae6eb80e70456382411188919322385241fc8710726375c073822d02aa385410086bf0576384c20b81b52036102c568884f10be0f3436893448873039c100856309a61ff418882bb1c2508ae70a88350456386426a883e845708b40aa81c1045601fc41a80d91bae224401982750afa383423886c1122a3f0c26884391c3522460868e15106a375c41f84cb09a2387470d88911c1a00f41cc9098916f1d141a148918866080406c80d10042375c4388393256e385c02b8f3717d22de435c8b8b08d121c611681551c2a0aec7098417036a102c1cc8ab6907f043403f82010732351a41ac0d9018a035c06886cf1bae02bc18c831f0626384470a8e1304fa4c7c11282210452382c7038e0924ee38840c382bb1c1a00f403790990fda0e4c40282b911e64e042aa8e190d7244ac347481f80fe33a48638555007e206e8958e168fff016c18e869b1fb622040028f928c3f01a401080dd24f60cbc1928e111c1e384c040826f1cd603a430f935a8fdf0c7426184e709b613847108e1d1c3603ac5118a0e89771a647c7845e862f09f470882751c1a00ac01284bb0d7e0c5c6738e18897709f470882751c1a1554019802b004a1f9c70c85630ab6388470f84eb1eaa08a47ac92a90976041a3f3c4e908e11eb618c8e25061a384c18b8f588abb02f4057830b00ce0084213855d0d2a3c3415c87371c2200bc706830d007a384c03887ed1ff211642aa869d1c0e158c7ac87499eaa388234ec22502fd1576057869d0aba384a34ec427017a116c43f87f7015e008418691a520fe384401b827d1e1a1af435b818d1c0e2f84a4a4697804202bc1858105216223d426f84d91c32389470d86990582375c2aec2bb1b223832207c69f1bd10a3608090dc84db00f461787f511a209b471287430d321b4a136c0d9007a30bc3fb88950fda20447fc84e509d6386c710909b0f86155c2b1855d0d3a1a5c2aa8e1f1c0e09b44898e0b03521eb2136c0d9019200f461787f310521fbc41787ed10220c8c6e987410e921eb40d48e0b0e5e100c20783651e460ba4136828c8f5b05e45f6810926823822397c0eb03323ed22ebc33109de0b1416182bf0d5e375c7098e431c1a00f42eb8e19185e1fcc41486ef01b225cc2758e0b1c42066410484110c8608fa377c3310e79175e35785d68dab1d0c3a3860d9c46179e1618e128baf0cc427487388acb385c21188de89630b041628e1307c2388a087c0431c1603bc0c4806309621a54351869f1c4a388c4dd8e1b0aca03f4709830f08224f0c08788368acb139404583331eaa037471082210ac6382403f90fb1d3e38441878ee11c2512c613480431c1603bc0c4820500c60a8c41b8f63021e058c0ae8a670822158c93b831d1c2638840438e2501fa3d5211cc26926a24f0c1518e2506160c3c26f85a71c2503ee07d8e1d03bf01840218e0b040a062426380ef091a383c1cc8409021e12c4406901110ce217c41383cd079608fc11c83830c86157c03f80bf0622077a2afc1e510363c541f8831f1d4d12c60218e0b040a01840b1815d0ac6002493b8e21017e021c1118311063e384c71280fd21b5043e0218e0b01de131c0c482051ba63d8c414885d02c6057480082390796158c2b2855f02120044087927703ae0f9c710938703ca386c40f8823137623843e68e230d2e1d244f8448d873209a418d829f106e410c7b1902703fb00240ae40fb8732010c7058189040a03ec707826906360a7c8b588371c12))) (q (ReplayFast.packedGroup 6 0x32c6eb80431c1602ac70782cd1c260c3c07680cb1bae0b2c70680431c1602ac70781a10312381c112821f044e1ad470a8e091c42410c03f87e11d8506860558e0f127238843f0855900fe0024704821f0442381c70a81a1073a1ffa49cc939044e381a49cc2231c1208a470a80ab1c1e0e7483387ff90161ffa3f0c4d30fc238623ffc0ab1c1e032c6f28dd68ab3032c6eb82cb1c1a02ac707805f040202fc4008f631fbe1ad42ac8e068d6b02ac70782251c2a0e5c9e145598196375c1658e0d0156383c02f8201034249dc110848d1c2906860558e0f04024542065c0ab1c1e068470a8225044207447038e0901963d8c88e40cb8196388c0d08e15045238840e882210436382c07386b51c321f84704807f0156383c02f82010fe641f47068559017d1f8626b84cf0e5338943948e1a8ab302ac707830f0ab11ad60d08e150442382403f821b1c16039c1148e21044a381c93b81d10196388c0558e0f0402134c2b1938116ba3d8c70987f320fa18361648e0c8343032c71180ab1c1e080406c80c506361834703821f044e08647048e211c1601fc07386b50342384c3b184090fc2209411f863d0a311f860558e0f00be080477688811c36135c2698e251c321ca621993a283431ad43068e070432382c073821f1c1201fc1138e210196388c10080d9018a102c0d0823f0c7a14640558e0f0636017c10087410eb224447128729108d068635a860d1c0e086470580e7043e382403f82271c4202ac707831b00be08044128829110233c426986950342386235ac96f0c1b26c40558e0f073a0c6c100860d1706382c07390e08c1b20347ef80ab1c1e0e740658e2304021b2c9d680e91c1a15661648e12819702ac70780cb01ce382c10c82170436381c7048e15073a26c45c1916b1ec600143f98072819718340558e0f0402032c70c869f1b5a0c6c70a81d117c2148e7f2907e819726c406541d18436089470581871c0d032e0e88e1b010602ac70787e11c42183410080d901a2032c3ff8e250a46387c2ac907700de385c01b912b08563cdc3d7856b0d6a2a6c3c54559810602ac70787ed0fe220147618e15044a0884703911d1c11148e0558e0f0fc2388483f87ed0fe220147618e15044a08847038e090ab249dc29141d188661f8406c8f5d1ee60744950460d81621f8471084d31c3218343f684cf1c3610cc83f8071137e00dc01f8e171eba1294859849e8fc302ac7078201044e08a410e8e070fc2385245dc39d1c2918367fd8811100a02f40558e0f0c1a1a5415082a5001e22ec703839d1c2a086c1148e0b1c4223cc26785551c6122ee10080d9043e089c7048e21099e386c2198891a2961242306c805016202ac70782010c1a38540d08e21044e087470387e1a7aa382a306c21b044a08841148e0b1c0e49dc71088f3099e15546da8e1a8343133c7a240ab815606847058043043226946eb41a181560804116860d1bae0b1416081891c46384c703841101da089410f82271c2a105c7048e2100fe068470e84c90c861d2c6868a0313f219a4115c7cf0ed90686055860d1bae062470382c11c260b147118181018a435c7ff801f034238943a285650fc238620d0c60d1bae0af416280ab0302435c70b819d1c3e0624703821f1c1201fc1138e210582089470a8e1301da383410080d901ae08ac70c806109a6068468686b70e821ce2306c199015508ae35f85751d7502ae1008b8b100a224470982c30582388c6eb80ab1446016c49c8e151c421fcc3f888291176382c0738409047e08ac397863d1c0e387410f8e0900fe24f43ae8e250c1a135c813493d81b2031428c48bb84320cfc5c148919122187607680e9062f382c0218dd681572e2c402861d040208941108be11c0e49dc70c80ab02be389418b927e9123224420884071c16086c70a48919716201410088bb109621343f888291272375c02182bd1c16383411f893d1122386249ec63d0086382c19b820101b203145f08e15082e32247108643127a3874665c7410a31322611382231c0e49dc8c2493d80c2010c70584d30c82343470f893d01f606ac70348918c3a322435f8e250156381c11282271121322606c80d7057200cc23548bb866e187464488bb1c32332c70682d90d663c34708830d2115332e13a82bf24fe388c45b8e24917732246eb89390fe2016c5c588050c3a080406b8be11c2a0c4419e88bb057e1cdc7118695144638842699027001a332a45dc2e901ae22ec7064c899716201430e80d700860b1415e8e0b1c46383445b8e251796384413e8f191c322f8470a90ef05d20b9a5f0c201044a08841148e0724ee4dfc7104b8b8c3a08043f68825108e24e46eb804305820af47058e131c1a1044076823f0c7a2e2c7868e1117970c341758ffc97170b1471182c11c26010c705841101da035c1558b8b068a370417482e71c212e2e06c80c50e821d2c7d448b7862622da587c0e920f924e649c8e130576383401e8072927303a483f461d9272375c58782bb1c2603a430e8b638fda41fa30ec939161e0afc7118a231c42375c15d8e1301d2016c1c98805119a2e0c70a8e0b07f6101c1158e0702ea05ac565893d0c3a38ba587c9391bae0e4c706803d00e61fb440288cd1c2a24e47068b631c260b0c7118dd7007a0e4c10088051706382c073840904564e7470387f302ea) (q (ReplayFast.packedGroup 6 0x191427d8a09111e22041028e07223e15fca4b817e82db37740218e0b01da49946f786ad0d663894707874700be421a087c0ab0866386c041842b1c2e108401684e70086382c031807b021e387425c849501d6131456b816d24ca37bc34a81d101fa42c42b08f6d1c1e0c2c5398e1083a3282470e80eb0d9e018c709874b1a1a340c70a876b00f23d520b6ce1d01d61b3c0218e0b1c3e191467e84fb112621cc9cd8e0d058e384c3a58d03045619b2087c0ab086610d4215803109ce010c705806300f6032c70f810f1c0e447c2bf817f0a9e49cc20483a11c29043e055842b00f610cc06580ff003e3ffc02181550371032e273856d0cae07bc3198f350e1e17dc25f40ab89ce010c705806300f62f3423485550ada15fc70f8e070156383c35f86b31c4a388c010810f0196387407f8d848197132c065410f80f60c2c189816c8197081402e80eb0c8a1d0c453850081572f340218e0b0156387408781d11c461ab4712831d0195074608780ab1c3a139c0218e0b00f60084065830b061e05b62b08e1281972f3434a84e708d215542bf8e07040a032c70a80eb14e633a451d410f8086382c27384690afe381c1028555179a1a5405e839b201d032e1ce93af1d9102ae0218e0b09ce11a42bf8e07040a15545e6869500c601ec07f80ab1c4a4e8c5228e231c2a00841ce80dd02c60cb44068e11018b3f7c99b40ab8086382c703820517cd01ee03d8e1d018a131470d84c91c42032c70c80ab0bc2387a055c0ab1c1e01ec70e80c5099238841148e15044e381c1ce821d1c16088c93b80eb0c8a062c2048dc4818b01ec70e80eb021e05b470581d11bae031470a82251c0e06241148e210c86088493b8e090156383c1cd911d1b8a20342088fdf1c260b1c7d28e0c818b01ec70e80eb021e07446eb823b02da382c0658e190156383c02f820101b2031418d80bf10520a7470382271c42190c204823f03020c5c2ba823908d10c5e4f88e1e853b02ac707807b1c3a03ac11d82010636434a11dc07b1c3a03ac0658e190156383c06c808300fe02cc70d8e090866087c1108e071c2a3c0c10bc55508d107460b68e0b00f6387407580ab1c1e074403f80010012382410f82211c0e38540c393cd22fd074603d8e1d01d6043c0558e0f04021fe418d8e15044a08840e88e071c12068683f87ed100a44720c7c4391c1905b603d8e1d01d602ac7078201031e086410d8dd71c0e50d470a40eb81d603bc18b410f8d2a043c6eb80431c16032c70c807b1c3a02ac70780d9018a11ac2379229003e10ac21a85551c3612e47ff8083251a06040b68e071a92385411082291c1217c471085cb19f5043e34a80cb1c32080406c810f08d648a42158e1b1c2e020c01f89b2821f02ac707831b053a38540e885231199032e0558e0f0196381c1128e15063601ec70e82191c1603bc0878dd7098e1f7c3518e2500f638740658e070432382c077821f1c1201fc10080ab1c1e017c1128e150636089c7108e5d0e82036406b817b8d2a1cf2087c0ab1c1e017c03d8e1d0196381c10c8e0b01de131c10f8e0900fe08041128e150636409c8219025018a06840d5810f1ffe0e4c025817b1c2e155489c41a180f638740658e070432382c1138e210c86387c33581a10aae2b7c0b68d148343387c06589f11c0d032e03d8e1d098e02ac707805f0402068470580ef0196158c710822904463854704927706360e7403f90271a8e410c0c081871bae043e0558e0f018a41cc9d68e0c819701ec70e81a11c1603bc26380cb1c2a0884704810f031233a2087c0ab1c1e0c3c70980cb1c2a01ec70e81a11c16131c0778cef1bae02ac70782c71c1a0e6c08740cb80f638740d08e0b098e03bc6778dd70196387c0558e0f06363c0c34f8e23059603ec70641a180f6387426380ab1c1e063c10b821d0436375c7048e211c2a03ac2b18906819701ec70e84c70156383c2ad80cb1c16063c10b821b1bae382470a80eb120d032e2ad807b1c3a131c0558e0f00be080407786450316032c407901110fe2254454882708b2117c95284fb12ba16a411d823f001a1c1c1f19027061e3efa065c18b0156383c4b08be1117501ee3ff85591c26032c6eb80ab1c1e01ec70382251c2a34f4544407b80f6032c6eb80430ffe156470981a11c4602ac70780c502aa0e6c0dc82c71c1a09a415186b50473007c7ff407b8ffe156470981a11c46032c6eb80ab1c1e036406282c71c1a34f41348e15044a381c1cd829f054608e418e86950d6a3864712801f08de1d7403d85188fff032c6eb80431c1602ac7078201106e3d8c432885b1c0e062488e839b1c12088470a831b0ffd216e0558e0f044a385418d80cb1bae20dc43280431c160804426c3970fff10241f845598196375c0218e0b01da068471180ab1c1e080406c80c50ffe146431e884d0302156449c893d1c2a102c11f882710b60e5c76b86d1079924f60c0863d0086382c07680ab1c1e08941108e0724ee10447dc49398302010c70580ed040220dc4148dda909b03143ff8e450342032c6eb90d720e63b7a35ac6950d3e1ad23ffc7410ab11ad67978e188ab302ac0658dd70342156419b82d08ab3010c70580ed0156383c1878201018a41cc0c084110686212c4269011208620a411f85591c42190470f81ab1c0e0e6c64f815c8ab308a46448e148343) (ReplayFast.packedGroup 6 0x5cc01886b90fce11c471284e713211a5e08e811b005e0ae434b8e1910ef1ae4360878a8d2f047408d802f057202dc71286950232382400a845310ee08846eb88cd1176083c71084e309ba386c70e86971389233626a810901d6387426c84dd1c3638842138fe908b522ee05b82211bae389426a869500fe1f8a110ce2509aa0184229807f008608841628e0b1c26388c101841101da200442788b690ef047408d802f057202dc7128023005201ec06e88771bae12c407f8e1c90ef00a4011807b01ba037c08e811b005e0ae405b8e2509aa1a5408c8e0900fe005443b87e29153388c453c2bf1c1921de014802300f6037410782031c42382c9429297138921ce03d938102be38842aa855b0c72387c32c8657020e0d742af485b80860b0407f80791c16384c70e81890e962b92408c07b093a05740b28e210aaa156c31c8e1f0cb2299a3f7ce1d250a03fc7058dd7030e41fa34bce1905720aec34a82211c1a36446eb40b3804600a407f90ce802b00541858109004600a403d80b31c4a0c7c18c83131c2a384470993a107a60be47048e0d05860d4c1608e2301ba375c34b803d1c3a09b46178e190fda139c27088110fcb38849a08e1a8c371fbc0b240b3802a0c2c084802f016613a427584e51c32388470d861b05720e4c3f28e070ac612743f7cf650f851f9601780150616186c15c867b86ee04641d283d68c3702cc2748e1909ca386c21384eb1c42005405e81090062006c01180290d2a116c43b881315364d0405b81211c110d261b08738816700a41858023002a00c400d8a9b01661cfc05bc6b718e102ce01880150616042403d811d0a72048429a8e070922382470d873f0d2a1afc70c8fef0c76388200ac30b004600a4017807b1c1e0c7418783151c4a384c708801505ce0d2439d40159c1e0c7471284e51c3613a470c842709d6388401183151c220c3c709831b1c2a02f405b80b3021200c400d802915360f4c7049341102a40949db8e0d04d2005401e8dd7059a367a140c31d1c4a01ec26f8e3284ff1394950427ba78e3842019c27b0afa388413f828112fa387c13e803308d638947088319010203ac2708e1b0de6186c1628dd68c3718fc265805b1a5645f49de8d230a02186c3f2427b806611b20d2c69b063a0a8441d88950fdd009633d86950e3200cc017807b01d60094703817f02ee4ccc23387af03024ab413d8fc3034a38447068e0f059a375c4538f9a804b1a5401282ab1c1d009642d80eb04ce00ac012807b063a21cc04080831c22386c190827709c238342b080dd1bae040470582a1030e229e7fd87ed20f921ce18e805d099603ac133902720860e6c153485b805600941098205042238847058e1509ce4a72407c31d0ac61a8c47143cb80ba017c6d88e0680eb132c26a84d11c3a386470d808b11e90046198803d01d601ec1618e2300420f2c03890b10fda1fcc080836106ba3fe440288291c16066403a8e070abe0044407873c80eb382c0cc80eb00f6216c70a820708121cbc03a823f1c42387c31e8a6290b70e944de455f9c1608148c2815d1c2a0e4c4de410d84221fc402e80eb1c56384404487ed1ff201ec004801100060434440831b0622383c70982c11bae203c15d8f0d0586383471183cb072642c41c181011c150f2e274826d1c310e0e3f9885d10521fb44308211030e10248b0872f079a0f2c1c1855e901f1a5435f88e51c311ffe01e875d8576383235ac4cb063e409a2f0ce1122aa38522d4c0eb09de386c24a84c509f512e60218e0b1c3e191427784391c26181c104866b099203ac25c92290d2a1afc7078a21271512e627784e91c3616a470786bf08d610ac25c928d19f916a604184c901d6017c187938b1dda1a54447846b08564a3427d443989d201ec1938561004210e22acc0211c4507f670782691c324d4441d887f254a07f471085570ac636ba0fece0f1c3209a49a888371ec6410c26a831d0302017c0218e0b01963874075846f1c3e06ac6f78e07204e0e6c0fe446f81d6383c70c826926a220ec44a80431c1625743a38743148d10e61668e22862f0c9c827429d9c56384211dc0e7033601ba11cc71908a61b1c70786950086375c26a819f04564d4c306422b90763fec43f87ed08b6001c0394225835240f2110c2cd05821b1a0f7ce2304da38320e8c40301d6105470582091fda1cba087c10f02db0b0c707410f8d2a1a8c71284eb1e81032e07f84dd015638640218e0b00c601ec0658e23004203740878e1301da05b45228331065a38547078e11040e102c34f902b106e410c414884b047e370431e8cca82db388c70c8e250d32384c03180ff00f6008406e816d12920af41578e11060238341758bb082db38647128e131c1e0cd4168410f80c6137407f807b1c46008406e8e190086382c858913f064e383c70a8e630d8e0d2c2048cb4819733241658e0d01fe13740558e190086382c0768ddd058a383c20880cb1c4a29143ac8e150a32081c69e863d1ca620da065c0431c16104413480ed00c601ec9a88837208620a44258bcb068638447f1927b0c7a3854103823e8157010c705806300f6139c0558031003e10ac219810f1c460b34709816d1e5a032c0dc8e1f082215fc2a7817e82db0b347098ddd0086382c07684331c36020c2158e17086a00c403d8e1d09721254262816d1c3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f9c6eb86bb02c24a24709880d1ec601d47ef87f31c1e01bc00282a68fcf010c055818b1c151aee01884690d5238842b680ed02c23d8c94487f306911aa6075803108d61a5423485350aaa03b470380150212084c264903f00fe29947048e0f023e21da1a4c61d20fd01d6014807b08ae0c8c8588075069117c62f880708d2f466c2f8c005053d05860768e07021215542b6928902c11766505900488af03b470381090062115c19183250642383c70a8e1108d211ac2aa86952662122e405933688af03b470380150212008c014807b01ba158406f81011bae382c0c3820502ba351c7b180010fe601ba1a4ce250d7e0d2219fc0ed067d09fe43b846a841b139c2708e210b96386a0fbc2b908e20e4c2aa933e823b2054821826f073a0a7a076c015021200c408c8e0900fe03b410681f71c4a0c9c1988e131c1e187402f811d08ae386449c8e2104fe386c9a084cf1fed115e07681f71c4a0cc470783331c2a0cb4708914d01da07dc71283311c1e017c08c8e09064e384c30e820d01b601fc00a8109006220cc8218813127a409a08ec0ed03ee38941988e0f065a384413783271c2618741998e1501b60464704811d0236005434a86bb1c32258440c82a083ef03b40fb8e13064a0c841918e151c22383c22b883309161a541cb93368917115c41980ed03ee384c1918e0f064a38541908e11091638641cb8904891703b406d90ec88af046470480ed03ee384c1908e110646383c137820d01b600540848031205e204c17081c50de61f9a0fbc4571c3207dc70780ed01b600c4157846a88af07dc70784571bae016c08c8e0901da0cbc70a83291c221874106807f002a1354400884f080e18746e388b71151115e07681f71c1e0cbc1948e111c2a010c705840b0c3a371c15e8e0c83ef187410680ed01b60464704807f002a00c40fb8e2109ae115c6eb848b1c3244d430e8a731c220cac9cf8e1489171874351938b1c1a294419a8e1c88af083402f81191c1201fc00a9027204a20047ef807b08ae38643519351200a004c002839308c2400c2aa818102f9115e10681191c1201fc00a80ed01b60b7e3fc89b30d2a08e601f8eb083ef00c40fb84cb09aa38742f88e1883ef017c30e820d01da0464704807f023a046c00a803110023f7c0fb8e15041a0464704807f01da036c018911b11c507de30e80db018e0cac5208e111c4609bc16f93511bae07dc70c420d81da036c06381191c12047408d80150062008c01480ad0176083c101820d1c42382c70a8f5500860cbc7128dd71c1e07dc75e8e1883ef01ec30f857f1c461aa423840ed8232382401880ed047238640fb820f223638820fbc029004601ec07680dd03ee382c942848b1c4a0a3470987470996037c4668e1508ae383c08c8e0900fe176451641f78916389434b81f68be315fc79445d9847238640768031226907de08c8e090406115c707805f0232382403f80150052008c03d80ed01ba037c05f881703ee386c0848031112108e62458e250052008c03d80ed01ba037c22b8e0f0232382400a86a309aa08e470582031b5908e606f823180863af46eb41f7891638942688029004601ec07680dd01be115c707805f0232382403f811b002a042411c8e1904623ddc0fb8e208463122c71284d108e600a4011807b01da037406f84571c1e0464704811d002a04241188df71c4108e62458e2508ae383c3518238891703b44668e15023a046c08c803117a61cec34a86bb1c3208e470d848b092238142ec87d0847300a4011807b01da037406f84571c1e04647048015099a36b41018e0b00861f7c6eb423180be01fc0fbc20f017e205c9a040ed92de233470a84571c1e0464704811d00f603ac4838e1d1c4a136c26e84d91c3238842f88e1b0d46172c0768dd701d2039c7098e0b082a089470f82391a4103b670480eb1c3a136470d84dd1c42172c26d8e250086382c0fb80ed1c2608c416686c68463010c70580ed1c26383c0758e1d09b638643518b6104620b1c58081fd1c1925be26184571c1e0464704801512de083c1018e211c1613ac27380431c4a38644cc8dd692df130c22b8e0f00be0464704807f002a02fc4009027102e3f7c812896f1c4a26442708e190d462954261845a93230464704807f002a130c22b8e0f00be02fc40b896f1c4a409c81281091c364d0471084e71c321a8c4bec42708b525be08484eb09ca1f924b0c20d002a04240188a73127b071426687e78b92124470d448b8922122c2fb85ea84ff09fc3f349398afe1f9a483c023005201ec06f80eb01ba137c70e48e39c321a8c9cf48cd82320fac08d83d68d2f046c08c803109ae132c26a8e211c3a38647bb8f2888af1a5c1588697074a3854011802900f6115c06f80eb01ba387426f84dd1177264471244579176386403081191c121a5c1d28e15041a0e4c03f801508ae3874263880110ce23342038e1305760b047068dd7007a26ca466c20d002a0fc222bc1191c121a5c1c983a51c2a22ec70c88cd1c4a0184106816702e601fc00a8023005201ec66e84df1c160374204810501fe389c6eb819915a22b2c22b8fd2919b0184106807f002a008c014807b09aa200443387e31c3a233406e9285020a382c8cf8e12919b387426e89908fc713542588dd7138a0b0c3f186991c4522ee34b83a51c2a046c08e83ab0f16) (ReplayFast.packedGroup 6 0xe7424e8217a1ca467a08ec61d0239070e27281d3092104760768e07002a084c87040b3a35e36a4230401b80ea38640768e0700ba005403f820b0166383c2c68e13076a187434a801b1c42158c269880310fe369c230401b83863854014858d1c26008c30e83f1076a085c71280b301da070464980751c3200c400d811d099a131c70d8e1d12f61b243ac8e6d07b50476014858d1c260474011807b0c3a0fc406e80ed1c0e082c03f81c100ba0054084803100361fec4098a9b038a048c2e482208387163470980b31c1e03b4703839d0385163610b8e250166383c0768e0704160054014807b064e241c1f8856121c2375a1f8c2171c4a03b4703820b00fe01d470c805d002a130c27284eb1006386c710887f084e158c22c43b581da381c0598e0f07360ed21edca9b07b50ed6709811d0166383c03a8e1901da381c011802900f6070c70a83b50986131c51480dd250a375c4768e0a876b384c0e18e150c3a085c71280ed1c0e082c03f80751c3200540848023005240fc2b18e9b1c41070e08e861d0166383c0e180751c3203b47038023005201ec26184c701ba387407f92851bae4dcc705411d8c3a085c71280b31c1e03b40e08c931c0e082c03a8e19002a042403d80db06660cb470a8e11073a04742c681c509a6131c2e48e211c3a18ec82685352091085e0598e0f01da381c10580751c32005435184d507e21ae4709861d076a0e7410b8e148d730fc406d80751c3202cc70786a301da381c105810900f60c841928e111c2a09bc744839d101e15542ad8905076a388470f883301d6204c70e938903890fc603a8e190166383c35180ed1c0e0fc41cd815e87e303b470380b31c1e0e6c1dac0751c3213540768e070416005403f80b31c1e1a8c802415f80ea38640768e070212008c014807b01be03ac06e8e1d09ba136471091a11c3502ce03a8e1901da381c0848023005200bc03d80b302be037c075861d1c3a384c19190b1062e433415c84d91c4a38841c982c31c36388c34c91a082bf070405983b501da381c0af8329065e0c8c7088e151c260e642c6415f82be389403f80ed1c0e082c00a805d038202cc1da80bf1ec601d470c8109005e01ec15c839306ee1f8c81f849d024638742aa855b1c4214e470f84dd0cae18ca0afc07f01da381c105801500ba070405983b5017e3d8c03a8e19021200bc19882b90726057a1dac0751c3203b40118029005e01ec26184d509a638947108331057203741bb81230a72088629a8776816707041da832f0d7203b4703820b00fe01d470c805d002a0fc471280b30442135415f8dd7110238343f6818d20f90fc61f88e1d03820ed419786b901da381c10580751c320424011802900f6137c66e80dd1c161fbc07f87ed1bae20140c3887287e30ac41f88e1303820ed419786b90d2a03b4703820b00fe01d470c805d002a131c3f1880110063894427887f0d5e388c3a5881f0686388420190fe87e307041da832f0d7203b4703820b00fe01d470c801507e2387415d87e30582383471280111bad0fc60e0807501da008c014807b020a0c5c1f846b980ea03b430e89071c260fc616180b2876b0ed471183f10c3a179a1f8c3b51c46179c70a83b51c461abc712833f00ea386426a81c380ea38640768e0700fe082c0848015207e156c70f85631c42351c0c0805d1002219c3fd88131a820fc40e18e0b0806075c873458d80ea38640768e0700fe082c0848015207e156c70f85631c42351c0c0805d1002219c3fd8813228643dc0eb8d410806439c70543b59c2a070403a8e1901da381c011802900f61b3c0598331120e163426184c701ba387494287ef020a03fc70587ed1c26375c40283b5030e0e4c438458d81da01d40e086cf01660cc44838e07041601fc70c805d002a042405f8f63067e057e24e8e2109d62042059cc9313921b0c3c2812280eb03b4703805d02be02cc03a8e0f0b1a3824105801500fe1aec3fd88130d821ae408480310036008c014802f00f62a6ca1588770a7207141068f730c761f9235dc0b300ea383c1578023005201ec06f80eb01ba1aa626d8e1c8b1b047c09088768a4703b41cd8e06842f0c941958e131c221874539407581da381c1cd807482bf01d40768e07042e237c0af8dd7098602cc0188023005201ec29180dd06661c9c7128f291c9d148e07f80ab1c3a1324710421782be375c0218e0b01da0624703415f81da381c0c6815f016241fa0afc0310986042405d80ed1c0e1fb4402821702bd115e0768e07004600a403d8456816700c4059846a88af44fc0828e1521620e7470742a78e821d1c8968e2482c300fc075897109fa386c249858c816701d41c980ed1c0e00bc06d82b90736383a03ac07509ce38840768e070986084c26d8e1d01d6042400a84e11c36020c6a381810192006c7ff8ab680eb03b470380150062006c03d846908d6155434a80751c3a05846eb8043016603fc7058fff040a0abc0c0900f1c1d05861538e13006211a429a855508d603b4703810902c215b4710821302ca3d8c0c6861d0d2a03b4703801519e2383c43b86bf023e389470484d719d105861538e130c3a00c423485351ed203b42c492890a460582153c0751c3a00c42358469004600a403d8457020a23d418b872680eb00c4235869508d203b4703801501d61aa4710856d1c3e)) (q (ReplayFast.packedGroup 6 0x3b470380751c32006c70480150986135426984cd098e38947108e1b1c3a17942448f332732382c32b85031c3e0cc419383330316383c7098e1501964dcc6eb4015817e047471080c51c4a070c0af80b701da381c00a8109005e382c10283da805f02fc0628e2503860474710815f016e00bc70780751c3203b4703805d002a008c0148043199e375c70990ab023e21f443f8fdf0fee1a5c0ab907e823f01d470c802f1c1e00a401180c51c4a04747108ccf1c26010c6eb89f30d3e388c34a80ed1c0e005402e80b7017e057c0e190ab04223854896875509d6006c70480310f86116470d84230bca1224a358e16818b02fc08e8e2100ea38640178e0f0d46057c05b80ed1c0e005405982050462382a05fc0b7005e383c03a8e1901da381c00a80bf018a047c71286a31e063854192832b1c263844661902b1c3a20ec43f92a7132a386c7958e16818b036c05b802f1c1e047471080751c3203b47038109015a03ac30e8e1d1c26115c193832102ca3894708880d0d46031208fc0b7005e383c0768e07002a0424199832d1c2a3844108839d218102fe05b802f1c1e0474710801b1c1203b470380150212179470d8083017e047c71283331c2a0844850411f817e006c704811d1c42179470d85c9016e00bc70780751c3203b470380150d463c0c2408e150de60cac70840bf81b602dc08e8e2101da381c08480ad01d6187470e8e1308ae0c9c19081651c4a38444038883017d02de0178e0f023a388403a8e1901da381c03d85550ab6387c05b80eb0c3a057c70e8e1301b6195c22b8327064218cc7128e110d464cdc78980be816f01d470c80ed1c0e156c70f8555005e383c08e8e21002a02dc1028e0b008611846eb8ebd1c4902de0768e07005e383c1cd80751c3203b4703855b1c3e155408e8e21002a042405b8e25038611845338d46816f02dc0178e0f00ea386400a86a3200a0474710801b1c12008c014807b0106386c27185e50eee037205bc11d1c42006c704807b01b602dc0418e1b0bca18ea05bc02f1c1e03b4703805d002a409c82180b71c4a0cb47ec8e10816f01d470c80150d460a92017c11d1c4200bc1948e110662389404080150646384c30e80ed1c0e01741978e150422200c44380bf01b6042403d80b71c1642dc1ed40bf8036382403a8e190b9217944868e1a816f00bc1948e11010200541918e130c3a03b4703805d065e38541088803110e0cc471280db023a388400d8e0900ea386405b85550ab6387c32c83f11ea6386c2e4890c816f010c6eb802f0646384c30e80ed1c0e0cbc70a82110652384404083311c4a031c08e8e210036382403a8e19002a042443c8181251243a44e281cd1e663872017c11d1c42006c7048121023e03b470380150212008c014802f00f6057c05f81591c4a02dc0e184eb057203741c9903f0422385475681d30eed056605f8221023a38840af80751c3203b4703833f1bae33bc0ac8e0a83df063483f4159867e375c03a8e19004600a44e282bb058607bc94b40bf84420474710815f0036382403a8e1901da381c00a85550ab6387c1478159017e389419f8dd7030e382c32c83f11c36020c3f140bf81da381c147815902b60474710815f00ea386402e80150212070c27580bf1ec62042147c221023a38840af801b1c12048408f80ed1c0e0054084802f051e375c0218e0b040a0cfc71280b703860ae41c98d46867f01d42588e18851f01d470c80ed1c0e156c70f855504420474710815f0036382400a8109005e0cfc14782051c1619640e9863088c313ac95443f189c63eb219fc11d1c42006c704803100f6020c0008e1b00de138c2f284890fee18cc24988950c7a13ea147c05d1a8e200c863839310fe001c15c869511c9088608e8e2102be006c70480751c3203b4703805d002a008c014807b1c3a468c26e8e0b01ba081407f8dd7030e08842aa855b1c3e195c31985e51c36020c44087ed0fdd088603a8e19002a1ff20afc023005201ec06f80eb01ba137470e411d80363824090811f00ea38640768e07005e158c08e8e0f04420cbc0af8393057202dc712828f0c3a384c15d82c3058238347118dd7007a063425d428f80363824110815f072600bc08e8e0f065e0ae4090811f016e0f4c70880811c4a1a540768e07042601d470c856300ba0054084802310f2200c3f1887f1c3a23fc70d818913c6382a0afc11d1c1e088419780ed1c0e084c03a8e190ac6006c70480150212057c81f808114e9057e03a8e190c3a241c0af8e13051e3892110c11d1c1e01d470c8023005201ec70a833f0442037c075861d1c3a384c18b83231c4a057c147c69904b70b0c71142219c2a01d470c810901da381c19f82130ac6005481f81c3051d0476291811d1c2601d470c82211c4a1a8c12d80ed1c0e084c2b180150212057c532903e84b701d470c80ed1c0e042419083251c2238541ce848b0939088608e8e1301da381c10980751c32158c00d8e09002a042403d8327120e070c43c903f044206041ce8e0b1c2a105408081cb04b5070e00d8e090062020c0e18e1a844304747098327120e03b4703821300ea38642b1801502120f6a08ec0ed1c0e084c03a8e190ac60054084861d023a375c0218e0b04420f6e0c48878844302041108e10876b1a8c05942218036382403a8e1901da381c08483d31c2a) (q (ReplayFast.packedGroup 6 0x12ee31c8e2089630ac47098411033208b403584b1097638541d281b507e62b4225dce130112122a258c08907063854245c1991f4e0e4c30e801506e6467c43188670fe2406c60283ab1c0d0e0e20881991f4e08b41c9861d00d600541d283a7073e381c0da901b109e217c1e683831c2224a460284818fda20148008a308707104430e8dc117961b4445440118202382c0cc82bb1c1a00f40808e0b020a387403580df002a0e0c78680111c2201bc7128f590fee1b5470388951226115e8bd8e208707041470e81011c163e9c1c982bb1c1a016c06f907f0fda1fc443083831c0e0e9470a840908521ad40088e248707037c0828e1d0576383483f87ed100a04047058393007a3d648008e111c120e0c1f7c3d31c290f6e1338ed11c210cfe709833f0fe62174367806b0b22031c0cf87bb12f20e4c80584071c2a0e941d381bb0f8a2b9a19fc0df03150c5e71182bf1c1a0cfc3f68ff91c460afc706833f0fea213c03580df019203041ed828f062e385470983110dde101c84a43db9c460afc706833f0fee22540738e1d098e1f0c22c8e1b0797108406480c70e72037c0648741146a13f219fc03d067b037c038431786621644033801500f615542ad85571c0e38840bc84eb252e06fa147c01500f615542ad8e07074a05fa11dc30f0c3a005403d87f1208641fc34b8181251208c61c98176845710ac30e8c130a02388c3a393a31c490896277830f0c3a016c34a8a0f1416386c4408a1b0996388c3568e248443385c01f82a712e23d120e6ce07042228120e1c7f7112a131431a8e17251a00fc4b889cb0e8237b20bdcf371c2d047601e83130c3a3af40388e0f0fda019c825807b062649b475e8e111292383a073c0e71c4604743ac9186823b384c3ac84df00f6047470f8221038603740448e1102f62b1c70741c380c601946eb81bb251225020bdce1f044218743ac84df02f63fec0e687ed0822382c02181c282f705ec81541cd861e18740e642218c3a0c2c199832d066238547088e0f072e101c7ec81cda0863fec42587ed067a0bac70682cb0387375c0c5c19f20fd04763ac84df0a32384c30e86570cc6388470587e10412062c707805f023a1a5439c8333065a38547088397208a38aa0dbc8391bad062e1988ac6823b187403d805f061e2a7430b8e111bae0224196806301b9039e711875909be041408e8695059a1abc3568dd71c1e386428a851902ca062c70f86570cc6388470587e101ce066474e8e511c2d062e0cf818b1c2e129470d84cd084e116c43f87f700e60b24530418b807e108c03d819f278a01cc70387ed00ca3fe4015801908b5059628a85fd0a31047626f8e230eb23d02062c06500d6187470980eb1c3a037c03d802102b20c5c47a80ed1c4a386443e869911a204740738e0b01d6387403d80c50449048600a807b0aaa155c0bc81a91c3d02c6010861d1c2603ac70e807b00d6056447a8e19016202bc70389a50242158c71090cd00ce383c34f839b04560a92090c9a51c0e008430e8e1301d6387403d806b02b223d470c80b1015a02bc0908e21219a019c707869f16b62a0c22d4121934a381c010861d1c2603ac70e807b00d6056447a8e1901620484076881f00ce1a7c707412190f621fc7b187f702424e02062c0210c3a384c0758e1d00f601ac0ac88f51c32039c70580b1082a38540b280c51c1d059634f822b1dad05666eb80e71c16187470980eb1c3a02c406f801500f6036c1938323064238947078e110d3640ac41d887f02b2386493592a50456109c21185550302386c70b8179094a4a24331851282b3375c30e8e130646383c1938e250d360c84708902b1076234c1928e1501ce382c0ac815f035204720afc01500f6264c0bc41599c0e187470983231c1e0c9c712869b064238448158ffb0fda20dc7b183251c2a06348c28121800601ca08fcdd701ce382c0628e0f0042187470980eb1c3a037c03d8065062e389434d8ed7107621fc46980ed0696089408ec4ff1c3d03b603d80df01d63874010861d1c260c5c71288f501ba386426c926b084e386a062c0210c3a384c0758e1d01be01ec0338323062e433445d40bf880e22da05bc9c10fe901d682580b700ea384205bc4d10bce020c30e80b71e1a0e941e58e071102082c51840b79ff21a54359897d1c3101d637985e724da229a017c07b00ce1fd442787ed00b6008406e90b106620cbc7098e251c2a18748d583ef116d00ae08283168053375c05880bb017a00bc00c807b00520c9c8664019802a00ac00c802d0116008470d8e23099a3864356934c805f019c72340299c16375c7098187016202ec0178e0f0052385420580b7072601d431e86571b8a08fc70f8003104e1fc411d40758726382c6eb801b02aa02ec261807b0c7218dc03a85550b9249dc704907112d902de6eb801b030e21c203ac4c300f618e431b93991c36133470c86bf0ada15f415c80b70e7900a67058dd7005e383c261807b0036055403a8639278200a49cc8e1b099a386435f856d0afa0ae488680b79c3e06dc908923b130d00a603d92770052382203ace0b1bae061c0aa84c300f6195c28191b71c3e06dc89686bf0d7a3864266855b15b6386c5f2858a805f02c405d80bd21c100a605d84c30c724f042aa85c920e223ca00dc3310666383c9b98e14802b01ec01480230062) (ReplayFast.packedGroup 6 0x18740068e230042010c705806300ba383c15e8e0d082202d47038205031208fc70c83e103be099c1d48e251c2a190c03c8748847f0034711874b0c3a010c7058471047e209c4159011109e370448888b71c2238547128f1907a612a470444718086382c32180ab1c410ea602e8e0f0086382c05a8e070312081420882bd1c1a18740068e230042018c1f081df1c4a385413386431c423d5442d91d51589099e263823f0de2304a05ac0431c1601747078411001a388c3a5801500f611c405a81771f4e0e9470a83111222099c4288e19112a131c60940b588e2010c705805d1c1e104415e8e0d001a388c3a5861d030206ac70f87bb016a386436c895c816b13bc0218e0b0156388433584c9041212e45108a1d1bd6389202ec00d1c461d2c0218e0b002a01ec187805d1c0e11c405a8e19033a214444a8c13122638842bf817f075205e2138c57502f1067630e8043137102d618784c70d3e304c4499025208644ba02ec30f0c3a003471180431c16081402e8e19098e3b1a02ec0431c160814187805f001a388c3a5861d00ba02d470f9087098a132441f40b580ba010c7058205061e017c0068e230e96187472e87e71c4101760418e1b00fe38240408e11016a0c3c30e8f5d2452155434a8f0307dd00360218e0b001a381c02e8205033a387407582cd058a0b2c7098e0f1c1a06246ee841107364f0c41b90431fbe3d8c414884b02ba140c1a1800909e620020ceccc90d9e039c712800d1c0e010c70580ff0312032c71084d705963834102805d00c601ec30e8ddd058a383c1cd93c3091a410c70a8a57204d003636782710aaa003470e82cb01ce3834712819d1c3e06ac2ba90d71c320b1470b8bf71c1d0676367800d1c3a039c712827101fe13f471084e3059638340218e0b00c601ec0ce864109fe136c1668e130a0620ac4278bcb1c221f5493d8e1489ff010c7058271001a387427e8e210c82067436780e71c4a135c27185551c3213fc0258e17227221ec4148cc90a0718746ed44ff8d9e039c71282cb1c1a03fc7ff82c503f913f60218e0b019615c424444e38086382c1048e211bde122e0658489833a387a006c2710086382c0068209040e080c7108e151c1215fc2c08e191376386c2718a010bca12241e8933a84f71394193856084e3005403d817909163874021827b1c32382c4dd8e1b001a382c03d82090406388470484e304e21794319448b84f6386400a807b02fe0ea40d58e1f0302010c70580cb1c4208243208557059a384c30e8411047e209c8128ce484f7005403d817f0356387c0c080431c16018c0558e210412003470e84db0a9e1044664400d999211c46ee80431c1603ac277800d1c3210441338181035602ac710866b0992010c7058411030208fc4128ddd066e09ec440805f12ed09ee040807f13fa384470483d3082d099e70580eb09de005403d81790aea15fc70f8e210cd60674264894f12963faa006c0431c1610444dd8e1b04f6385c216804b0116131c03084711bba018c075801500f6099c00689ef11023894412888f09ca08fc27d8181092605e40bb932d18021222238c0431c16005432186451be23882133c0431c1610444dd8e1b002a09ec70b806300962fa4133842d098e01846ee807b08e2409482184590aaa05fc1c982c5053e383a238c0eb002a01ec4138893204e08fc27d8a210302067424981792166387a13dc4c700c237740218e0b01d6005403d842304f606ac165817902ee38342aa839308b221f48128fdf204e10449e189ed1cbe383a13dc0431c1626ec70d84c700c237740758e1f0c8a067420882c5047e383c413882b104a296c42788811b5a0d0c71280810d2a1d0413d42319c32383c1188e0d04d211c471289f726a2375c82180431096382c2088ce284630c3c03080eb0986005403d8a511c4a13942758e1b1c42020c21382311b5a200444090270d3e3f7c3f690251c46116467c83930be2292a118c01500f608241098e0b1c0e010c0908dd70f8621f443f8fdf0fee41fc2f88181046111c6187833709ca386c2758e21010603ac26180db00f6328c6eb803d12e626cc1048e0a86930cdc71284eb1c42099c03080eb098609d413e8e0d1c220bac34180db00f60a9c75743419c261d2c27786cf0c3a13a42708e250ed6386c1a0827504fa38349418e108683138470d808309ce38842748e250e96130c30e801505720a9c0fb8dd70086382c41a84111c0e37ac72f8a02854f084c10a834083ef016c0418313098621a44d9928d006e10ac7af41c382c2388426480eb0576383401e81c309d213847128e1b0586388c3a1807112e21fb43fb8e17100a225421585010c7e387c23685550aea15ac2b98e071f86084c15c83931d250586273816103870e0c161855882c3499470f84e700ce016c03d8e13038611c42aa857f0afa381c94483490fda1fdc3f88805112a122c15c81f7072638240b180870176084406e8e15067e0a9c71181611346385a245c0eb065e0ca41988e151c22389410880810d69070e2158e17007e10cc70d84e701d601c44b887471c4a0cc40e1438380f60044858406b9c22384c0358e1513ce122a035c30d010206647d3822d072618740358015074a0e9c1cf83831c0e06d4404841109fa3014158895289fb130c1c9807b0fda1fcc402882902c608fc2aa863d0c1e)))) (q (q (ReplayFast.packedGroup 6 0x1d6c1a68e2500c21a8c70c40ed81da38743e7800d1bae009471182c91c1a00f40158e0f00f603cc70c80691eda0c1c1b28c2f064a1782079c0ed1c3a1f3c0068dd7004a388c1648e0d007a00ac707869500f61a8c0878e25185e388469f87ed060e3fe47b68ee100ca386c70385630f8503b60128e230ec60592065cf471c15031610482131c16381c32f934a816f18fc8a98c2e816b1bcc27784d1007e125407940b18e2612fa057c269007a4514617406180d2018406e40ad8d2a01ec0738e250d46386426d88f500c300b4235402b84b600960068dd700f60084012869500c2383c0338383057638340568e190d32389401580ae815b0c8c0068dd703861aa2030c025004201ec34d869f1c4a386419381ae804b0094512802500d2019c03286cf1fea535c03040ab9f4a00f47ad4061804a019c7078065279e381a012c0611c4a0084367800d1bae01ec05680251c1e1b1c18e80ab1eda03747088159064a40ac70a8ffb0fda41fc0c0815f1c0e4a24108839d118a1762012c0ad00c23894010800d1bae005403d90b1004a386405b8e1d09b2386c213926b10fe1fdc15882bb1c1a00f405a8073016206040bb40b781d602d43ae40258646008400a807b11ea118c70e80b7006e3d7c15a8024816f00346eb8323004201ec47a8e1d0e8602dc61740ad804200346eb807b015a383c1c183230576383406280b51c3223d40e18e1c818b00346eb807b016203140c08f87074a047c70a40b5801a375c01e91a51c361364057c26d1c3902b60308e25004200346eb807b063a02ac7b680dd1c2205648158ffb0fda02b470c84d50fbd02b60068dd7047201c2055c31d004200346eb807b01b6130c05587df1c3223d427384e11c3a388470d8743141e0694107821504de382453a8e14815700346eb801500f602c407680c510fa06047ef912902ed0186010800d1bae01ec01583271c3a037407584c309d213942758e191c36388484d808310fa409443f8fdf0fee469401e8e0d0576383c0068dd7002a01ec761840f20fe38541c98f470802017e20a8e0a80bb3f8470a40439cc2381a006c00d1c4600840218e0b00c601ec02e8e1301fa017c0758e1d0056389403084db11ea0c941a685191c2a1f5471080cb0cae1222030c05d1c260b1c70682c11c1e01ec0068e230042018c02f80eb1c3a00ac712869b26a620dc43280ad015e010c70580610ac20c944268e1480c3386402e8e13058e38341608e0f00f60034711802100c6017c0758e1d0056389434d9353107621fc00a84d909ba386c71092a711fe155470381fd02f1017e02e8e13058e38341608e0f04d203f40068e230042010c7058063002a01ec03085610986017c05c8281063a0c6c18a8e1d1c4a3854708843904f613ac7358e191c363884213864308b621ec43e88b91fbe0a8c1c98cf90c42172c518405f801a388c010807b00ba384c030856109860b0470780431c16017c712843909d63864710869f041236b202fc00d1c46008403d805d1c2601842b084c30582383c02f82c71c1a010c705869b26a6410c05590270412388426e8def09ce38742378e1e8157388c707869b0e32020c5138e1b09c21b1a030c05d1c260b04707800d1c46010c705830b064e0c941908e251c2a384434d820714e6132c26b88c51c3a122c710405d801a388c01080431c16018c03d861d00ba387407f806109b6037418580b51c4a03ec15e90731c1e060402f869b0822138c05588b71c42212c42784d7208646b440040fb801a388c05a8e250e8a0084031805d1c3a03fc03d806109b60374185861d066e010c7058e0d01f6383c4a4832f055e105c70883010822138c04082eb22ee260c81c8725173d03ee0068e230e8a0c2c30e80431c161a6c13482a11ee2410c175884b1c2224441958e14816b010c705800d1c460084031805d1c3a03fc03d806109b603741998e150662383c1968e1104de0c2c1cb829f106e21948cf406180ba387407f861d001a388c01080431c16018c00a807b1c3202d403080fb1c4a137c06e8331065a0ccc7078e111c2a0204137902b0816081c9ad8837099a134c4148e1b1c4208f40eb93872032382207dc0611c32017470e800d1c46010c70587450626159486b818101963884104819d1d42140a030c05d1c3a386405a861d001a388c0218e0b0c7a01840c0823721ae385c21180fb1c4a22dc43a926a81f7003471180431c1608dc31e80b501fe1874010806300f6137c06e830b06620cb47078e112056410c4258ccb068502d607f800d1c460084031807b0d3e1a647078e250662413a030ce19016a381c02e8e1d01fe0034711802100c601ec07d80610102020c5138e111c36136406e8949065a1b1a07dc4d301963882030c0431c1603ec70a840b0622018407f861d001a388c7178847033a22dc3a084c11c4903ee03080ff0c3a003471180210086382c031807b14ae43c47128745062613540ce8849108e220c4408209040638847048db709ba4e642e4927b1c36243470840b5866e010c7058411016a385420b839903120af470680fb0882387a0c4ce15073205541d68c54816b010c705820500ba387407f861d066e0034711806300f6295c05a8e0f05a20a0434f839b066a38dc80240b580f6018c07f8a57001a388c01080431c160cbc4a680dd1c42137c41a8e2480bb) (q (ReplayFast.packedGroup 6 0x6041ce81791c0d00be263800d1bae00940158e0f061e187400a807b0422381c017829f10763fec3f6919b20fe001c0c081790aaa45ba017c02b072e383a015c00d1bae009430e802b06160cc471283291c220cbc70a80331c3a00bc70c80711c1a0f8471186871c2e00fc055c00d0156375a017c0331c3a00ac1948e110662389406d800d1bae00bc4d186b31c2e48a405a8e1a805f00ac01283291c220c2c30e800d1bae388c03882af1c1a48a401740ab985e1fd4203884f19c501d60b08e2080e300f4175826b00e21fb482582dc806700ac1948e1106623894012861d001a375c0198e230e8a01d4706917700e61bcc4258e1b0fe211ec8ce8e1680eb009401580331c4600bc0068dd7065e38541988e250c3a0abc9148e19017e213c4ec402f84ea00940068dd700560ca470883311c4a0c2c06d80cd00ce005470d86f3005e467470b8057006a10ac70c8699055e34c2019c02b065238441978e150662389401280331c321acc9148e1b0de60afc708861d1c1a101c41e4033806601d423d8e1a80eb00ac1948e1106623894379803301b600940068dd70d0e0474706403380560cbc70a83291c220c2c012800d1bae385c01f861d001a375c15f80711c1a1fd420382eb1d3100ae033807b0056387480b8e1b00ea00cc70c407580563874033807b09b6037401680211c461acc8b3403380563874033807b0066388426e894901ba384401080e71c4a1bcc01080e71c4a388c26e8025001a375c08e88a680671334041802b1c3a019c012861d001a375c0198e2301ce38941898075136600f44534075801a375c00a807b054e08541098e151c0e01d40bb87ed00bf060483f4033884e009430e800d1bae01ec01080dd09be389434c874513b249ac42788d110fe22dc36b87f7149100ae03380250c3a0cdc0068dd700b601ec0198e2300421d2c06e84c300560d0470c83e11c4a0d2427584e50572388470d8393054e020c02f8e07074a343470a405f8ac6186c3e1800310fe1fdc617402b801a375c71180250c3a005403d805f1c321afc27384e108ce38947108e1b05620aac0bf802b03ed017e34a84c3001a375c012874b0c3a01ec1f08e2509d613947108e1b213621f4812887f109e224c3fb8c13122641fc31e8e0b0302098c2018f21068a384417493a0806700940198e1900be1a543578e25015600346eb80af185d02ae3a384c7001a375c30e87ed0fee3fe444a861280bf00cc70c8025066e0afc706800d1bae00f461787f5109e2714712861d0bae1d040398e1100be3c32039c30d13fd017e0338025066e00346eb807b129212c44b98e0a8067009430e800d1bae016c00a807b0d660afc0b08e0d1c4200f4264805f1c4a00cc1898747057202dc1c982a71c3e48a470d8083101203cc801405f8d6601ec27480608057084c703402580e63874709805f00d200ac0128e2300f60b241618e0d1c1e02ac3f68ffb1f364d4c7088e2509d23db2055c00d1bae00f461740739c26017c034802b004a388c0068dd700f6039c3b184db1c4a3db428c8e1106320b0c707826f05920a847068ffb007a1fb49ce8e0b0cc6387c0cf807280bf0094711816d1c32009471180ad00be1d8c0588e1b018a385c21180e701563892062c4a50a2902c670c802500be039c7128e23084e02ae6bd860c80bf02b470c802b004a388c03d8e1d01d602c470d80ed1c2202247b690b11c1e017c06280aa80bf0194703800d1bae426c43f87f701d6017c48c831b1c2a10546ff907e80bf0814108805e81db02c470d8e191c3a0094711816d005600346eb909b10fa3f7c81540b19c3a03b405840ab805600346eb807b06423db41b2806505f2381c706839b015502c6056807b011642c47078e19005602c4712810f1cda3842087c4c7001a375c07583150fbd03b6056807b011642c47078e1d1c32009471180c58eb602c471240ad9c3200ac01280ac81630c740068dd701d63af2057c03f007a063a056c0db01aa033c711800d1bae01ec16482c31c1a383c01e80ad1c4a4d4c41d8ffb10fe1fb49ce8e0b185e387486684d91c42386c47f92a70242381a056c00d1bae00f400a807b01ce13ac70e8e2101d6178c67c8393015500ae0128e23001a375c0158e0f059238340568e190d4603b471280e71a7e02bc70e40ad815a00947118695018a38749498f37245202c2062c00d1bae009471182c91c1a00f40158e0f0d2a031426184e709c213a47108e1b1c4a0c7407d8e17085611b404180eb001a375c4d98213041e08547038e091c2a160c2bd83d10cf903ee277849512e21094617871b0fda21bc23f40c5801a375c0128e230592383401e802b1c1e1a5403d8c2f0fda3fec69e8e15064a0182056c0251c460b24706802b1c1e1a5403d80c5069602b470e80ed1c320184075800d1bae016c26184e709c213a47108e1b1c4a020c18e81d11c2a3b0c8218d3c81db00940158e0f069602b470e835f080600346eb8e230592383401e810f185e38843f687f31ff620a469e872f00bf017c70a40c5801a375c0128e23059238340158e0f01da036c0568e1d018a0d94057c2e9015d031607584c3001a375c1648e0d007a1a5402d801500f61d043ad8e25063a1a8c70c922909ce386c7108083016e387c062900321c203ce0c082711c0d03b60158e0f0d2a0094711807b01da) (ReplayFast.packedGroup 6 0x10e007802f1c3200642738e210426381c23380708057003c0178e190032139c71082131c0e00346eb801500f606040cf81790aea387a00cc02f1c3200ac707800f0032381c1088e1500f601a493d8e1101161fb47fd914e8033010c00d8e1d003200bc70c8069004a00ac707830f001a375c00a807b02fe0e4c04587ed1ff63f6414f82a51c22001434a80891b6a442c06e8e1b1c2e0cb407d8e248117010c00d8e1d005e38640068dd70066206a021c02f1c3201a40068dd7004a00ac707861d00f6010c70a927b1c22022c34a902b1ff61fb40588575016b062c70f40b1801a375c0158e0f0036387403d802f1c3201a40218e1524f63844045869520563fec3f680331c2e003c703820b0426382471080870aee15b406e8dbb0d61022e0218e15001e006c70e802f1c3200346eb802500e2381c1098e210c6a0882038c01b1c3a00640178e190056383c012861d001a375c2ba857f1c3e388431f92290476386c44984fb04564a32021c00f005e386410882150085003e00d8e1d003200bc70c8069004a00ac707830f001a375c30e807b00e238440078e17007e00cc4d987ed0106002c7fd8e1b053e138493d83971c29003e0388e110112006c70e8019005e386403480250056383c187800d1bae187402d807b0856003c81380831c36138493d80dd1c2a0cb404584a71eb9022e0178e190106386c2708634801f01c47088089003638740178e1900d2009403d800f08d649ec06e84691c2a0cb4253400fa08600346eb805b004a187400c802b1c1e0c3c0178e1909c2386c04187fb1026139c7108eed108e006c70e84e91c4a1d1c1a1840301b601c4708807b01163854200839307a60a7c704800f041a0712045c0250056383c187861d001a375c02d802f1c32138470d84e71c423bb4423801b1c3a13a47128747268901c600d8e1d003200bc70c80250056383c187800d1bae187402d808104de29cc80690270d2a21043f880331c2e10ac914915d1c36389437982e0806700fc617401b803200bc70c8069004a00ac707830f001a375c30e805b00f6136c00d80e7004203741968e11010200cc8138a730fe21a548ce817a8067006c0178e1900d2136c03d80e7004203741998032803700bc70c84db00d200346eb80250056383c30e807b011600cc93d8e11016a1a5479b8e17007e006c44287f1208601bc0588fd8803700bc70c84db016a1a5423584211d76006c70d8e2500f601a4045803324f6384437980711c46006423f84930a2a44643af80c51c42082479f8e0a818b15fc32d8eda817f081470540b58036386c712802f1c32136c03d8069011600cc93d8e110de600ac707826f004a0c3c8158833205e0b82045c0250056383c187861d0036386c041800d1bae00640178e1909b60b7a038c01b1c36020c712802f1c32136c00c80250056383c187800d1bae187402d807b0d36187c70a8033235640141f68847116d00ce70a84db00f6084410a82071c0e3884705857f08f9006e0178e1924521a54712801b1c2a00bc70c8f5d0032009430e802b1c1e0c3c2aa8f031326381a00dc02f1c32136c034800d1bae00940158e0f00f649ec70892290d2a11ec8158e171ff600fc3f6919a803300bc70c801b1c3a006405a8e2509a23d1200dc0711c4200940158e0f061e18740068dd70066006c0e68e15005e386403484cb098a389470d808b1ea902d603d802f1c3201a400c8e2509a2386c80b87271eb900660388e21004a00ac707830f0c3a00346eb80330036073470a802f1c3201a400c8f5480e300940158e0f061e18740068dd70066006c0e68e15005e3864034807b0992135c2678e1d1c4a386c1999016803700cc70384c3005e38640348025001a375c03d88c51c4a01c471084c9099e387470d90172452006c39990eb1c1501c64628e250066381c05d802f1c32009430e800d222615b470b80711c3a00a4503929480e300346eb803f017600bc70c80250056383c2628c2f1c361fb41128db4806700bc70c8069001a375c012802b1c1e005403d803302ee05e41c9857b0afe388426484d7099e38747128e1b003210cc80b832d1c223f647fd87ed2336467401b8e1716f2519479b4033805e3864034800d1bae00940158e0f0c3a005403d8181134205fc2bf8e210992135c2678e1d1c4a386c00c901720fe43c419685e0805f005403d802f017600cc038855502f226840bf402f8056383c0178e1d015a0094187800d1bae18743ef40b18726005403d818102ae3d0a057c1a902f102b635180ac80e300cc03280af099a01c470d40af805e3874012802b1c1e0c3c30e80b3076a02b634f80e71c4901c60178e1d00f6405c0178e1d004a00ac707830f001a375c30e8ebd1c4a039c196869f1c2240ac41d8ffb10fe1fb422e8007233500ce012802b1c1e00340db402f88a600940158e0f061e00346eb861d00f627dc11884c71c4a1f7c34a869f1c4600bc7088089065a03740328e070066249402d8881204e26cc85587ed2086001483f815b053d00ce10880331c2900be0158e0f001a375c012830f098e18743ef869513ee38942298231005e2f4c70a4033802a01ec1058213040a38247108e0b225a1d543e881ed0bb60752017c02b1c1e09bc04084c7001a375c012830f0c3a016c00a807b005e220481390ab0fda410c2aa907f053e))) (q (ReplayFast.packedGroup 6 0x294c70b80190fda20140c691848033003c06f800d1bae005403d803300de4a1406540119c2a00346eb80071c0e06340068dd70012001c7038211001e037c1cc80248017001c7038e150422003c06f80c3001a375c00a83930016383c00c8081010600247088e1b04fa006c70b8a531c1a00449428e0b030e0092008c0150102384413e80831c36003c0618a531c1a01fc704800900020e4c0038e070422037c064800d1bae13bc0088107004a4a2401587ed100a4cc42aa912b1c321274710865907e100ae0068dd7067a003a012c15d1fca41f200dc019001200041c980071c0e084400780df001a375c00d8e130202382c0c392b500dd006e00c80090726001c7038211001e00346eb801b250a382c0c3821702b9006e1c980071c0e00346eb801b100a06340ae401b801a375c3f680328033001c7038211001a375c1c980111012384a009c2751bf50046008800e8017001c14d83ac800f003c0068dd7000e040470581990056004c7fd800f000e006406f80c9018e00346eb801b07261ecc0128e0f06a63f64708837300160c747128f8b0f1619342bd8e188017009470780131ff6006c1c98fd91c22003c00380190f6600ac0808e0b01be00346eb805b053e002c44093e7040628c2015c00f1f02001a012c01b001e001c008c00d1bae0ac4008401b80360094707401b80f600540bb800f000e040400c800d0036004c7fc800f000e040470581051c3a00642aa80df001a375c00a84c7254a1f0c22f8e251c361a5434f8e231dc2384418a87fd0412115a012c07b002a05dc003800d1bae0aec706803d001e00346eb800700221a540828e1d020200642aa85e3003706fc2ba8e1880271fb400780070202382c06f800d1bae066483f40078032001c70c857f1c4215d470f800d1bae384c00d8e0f001e037c11d88271126004c70e84c90c7e13ec280822b18264a343a387291c45004e00c80071c3215fc71085751c3e384c0068dd7001e040c705819b0412190428140079c26006c707830f0032155400387ed1ff23fec01280ad0542004c22e40258032155400387ed1ff21f0c70d8e130036383c187800d1bae003c06f8ebd1c4a1fdc44a8e1d098e27cc22c86950795001e0068dd7001e037c00a807b000e017c0bb4007801a375c709801b1c1e00642aa800f01be0e4c0038e210ae202d2003c30f001a375c00784d3004a08247059285185e1a5c003916f1075009600780df001a375c02d80b3015a00bc70e401b9c2600642aa800f01be03040068dd700b6005403d801b02ee1ecc1d283a31c2a0c440128e1900561fb460289cf0332388470584d3054e4a14017d0ab000230ba015c0251c3200346eb8e1300f6005400d8177074a385418880190aaa003c06f805b1ff200ac711802f067e387c8368e2109a60a9c9ed402f80f600541588176805701ec00a8177074600643d98555005e1a54355802b0f1615e4710402f8d9e21840068dd700f600540bb83a51c2a101c18883a300321ecc00780df00b60afc706802f1c3e41b471084d3054e370c7768e111c361f542ef8e24805f00346eb803d0726003c18b8b131c4a3e9c05592851c15009603d8015003605dc1d180190f66003c064857b22e209fa00dce130032003c06f80c7018603040068dd7002a05bc0128e190aea15ec2c1857f1c3e3f0c71082b924fe11943598e25006a388c26b80370e8a02dc00d40258302003c06f800d1bae2d8c7fc801902de15540128e21001a384c825800f018e00ac34a8979057e3c3415c83db1c1900ae2698ff908bd009600c8555001e031c00680150af216048bd8fc3250a0ae42638e768033003c06f80c1001a375c00a807b02fe05e40c080191c320094709802b1c1e0e941d583a31c2a30143f6886104920e4c00780c900f62c4c7d38e0b04ae18e2015c0250032386400a807b02fe05e40c0800f01be03240068dd7005602b4083825720fe1fb431c824880570094709830f001a375c00c8e19002a01ec0bf81791342003c06f87de804b006470c801500f605fc0bc89a103020e4c00780df001a375c0128e15074a383c83f87ed1ff637a400780c9018e1a8c2d38e24804b003c0808e0b0032386400a807b02fe05e44d081810726037c0068dd700b6081c0128e0f0636457c706802b0d2a1a8c34f8e251c461d6c3438e171c7641dc70d87f1278e0a72015c00f01be00346eb831b0202382c10385d8804b003c0808e0b040e00346eb81051c3a005403d817f02f206041c980df00b6004434a84091c7a386c71f81c70fda1fc4712886108521ad200cc01500f605fc0bc89a10302003c064800d1bae0064057912b004a041c71d8e30804b005403d8179030205fc00780df0192030c0068dd7020a38d47098f291d7638cc18886790f6201747074019802a01ec0bc800f001a006400dd285037d006600a807b02f2003c0068019004a384a00cc01b1c4a00346eb8e1f09de005403d817f02f226840c0800f01be032419b810704ae41fc3fb88950032304c1158e231c2e1ab46da85a88037387c015801b1c2500ae006801500f605e40078025820206fa00dc00d1bae13bc00a807b02f2060400780c9066e041c12b898f003318fc25d400f801a375c00a807b004a00bc70c801b1c3a003c00c84e709d2388471282090426382c703802b008602bc70f863f131d) (q (ReplayFast.packedGroup 6 0x3ce37280f281eb073ca8f40f38e1a1a32076c32f057103ae2db87c681cf01140da40df87d6181c64a40bd87e602f206dc63f2885033600586c48197180c0ff40c589d62f4a05fc7570fa102f61b991ee817745c423440b9834e0eb2026c1fb009a07e205bc2551f8102d615683f915fd02ce314866b09b6161a058c11303a9028e07a804d014502be8b8846c815b1f3c1af906e81570ac462040a18c16112a04accbb18de0edc612408b8d32159a044c59f2385020e27a874c81031c3c78e407b87e652ac08c83b080eb14a42968c8480e705ac1b9943e80e31c441ac876c80df1a3c3c3838e80d719e423286c28093014c02481ba80bf1e34755405d8e2e0c2202dc5fb0cd9010e277866a807f04a48eb403d8062007c0a440378e3e1f4a019c7810f120ec2017ce011c061f546fc401380ce004a015cde711ed00a62948f30804b16bc8fa401b87d21c2ca5340198e02270a00ac7150d2100463018142801f28fc0da400d81f20282005c7870efe0eba004c715052a29a2003c1850322067c0cb400386664a6a000c0071c0e004446f800b1c1e001c703800d1bae002470581870002003c06f80030576383401e87ad00de38443f6880507a60d7493b855e800700441c9800b1c1e001c703800d1bae00247058187000202f400780df1c26041c189830d000638947088e1901ce3c342ae86951c363a744cd4011800e381c0068dd70012382c0c38001001e037c0088e13061a0c447088e15090241fa008c00b1c1e00040038e07001e004470887ad0eb900460088e150016383c0038e07001a375c0048e0b030e003c06f83d31c121ffc84c4011801e041470e800b1c1e001c703800d1bae00247058187000202f405c80df063e1ffc712806f0fda043476c400b80020c6c18a8e151c2228c40038e07001e00346eb80091c16061c06f81a08013000400781011c260c4470a830d1c220c4c712830f1c1e02f405c80071c0e00346eb80031c3200243f68e7f0aaa0a3c2b18e1f08c23882004c00f001a375c0038e0701be07ba001c001062238541868e11062638941878e0f017a02e40038e07001e037c06480c1001a375c00a86bf1e320e7c1d38095031a15546028e7f0fd900060038e07001e037c0068dd7000202ec00180252509000e000800d0052003c08380091c36382c0058e19000e381c6eb80191c1e000c3f688051ff63d7491485550d2a22d44794009800e381c00684d1099e0022001ce0b0032383c0038e07001a375c0c38029001e041c00d80010016386406f806f0022000c70b8f37274a1a542aa8cf11ec623ca00cc0071c0e00346eb81870052384c00d80010016386400780df0056383413a82bf24fe388c712801921f2212a015c0071c0e00346eb81870052384c00780df20fa1fb4825802f00563842017c7f5109e00a4709801b0002002c70c800f01be3c3478c86b31c4a388c3a288b71222100c4de8e148053000405d80071c0e003c06f800d1bae041470e80258052391a00dc0010176001c703800f01be00346eb83930036383c01281011c16061c7f3402580020e4c00d8e0f004a132471084ef0016386405d80071c0e003c06f80c3001a375c0838e391fce15b49444025800e381c007800d1bae387494281051c1623b4709401b8726002c70c80bb000e381c00780df001a375c00d8e0d0052387494281051c16061c83e8025203601ac3f69277109e20140b1855520ba388c017849b1c4900be00780291c3a041470992851c161d1448883ee8053002c70c800d1bae13242658e211c4a1afc0b0401b80163864007800d1bae0aec158801b1c164a142648074803700346eb84b100d5006600780df099622dc94289b48017001c703800f001a131c26a84d31c3a4a14004ce2500523882000c0071c0e00346eb818d000e381c00d80bf0036002c3fa884f0fda3fe40038e07042638841058e09000200647078a3d0012384c0079285005e0e7c1d380331c3200dc7068a75001e037c03987410e8e461c7124037801e4a140038e07018603040068dd7002a004c70b842312be116470f8555138a11847124033801e4a140038e07042638841058e09001a375c0b0825110ed00be00792850036002c3fa88d10fda412c0038e070416382400080191c1e28f40048e13018e0f4c708802b1c1a1cdc15f86951c461d2c369402b84d63b4200dc0010032383c51e80091c26001c703800f01be00346eb805b200600dc001803f007a351c70b8e0d0726006a00cc00d1bae001c703818d0002002c3f68ffb100a001c703914f223a28ea005c00f01be003483f8dd68013001c703800f0202382c10280df001a375c02d8fd28003001c703800f01be00346eb8e150422000470981011c16061c00486cb1c1d00260038e07001a375c00780011c26040470581871c2a037c15d8e0d007a2454037800911c1000600780df001a375c02d80071c0e38541088001204e410c44087ed0016383c1ce86968017002c0038e071c2a08440068dd700b6003c06f800111021fb40088e17003200dc01e8e0d003709d400780c7018603040068dd7002a0ae434a803517d210ac70d8f751c3100660038e071c2a08440068dd700b6003c06f8001203900460068dd7007e0062000c00b1c2a001c703800f018600346eb80150102020c00080091c22386c0088e0d04ee) (ReplayFast.packedGroup 6 0x4b2a11ec3ab146d050620a83ac8277097411e838d04220b2409d834506f2050403643798046005c7b081508277097411e813b00d90d161c8806c84bb0e343678a37047a0de42c8931b075e04941c18a0d11f622646078a12847b0e9c11e8a1f146e0e34367821106820ed41af8351059229644c58709071626bc12e83451d810e2e11e806900ca04ec6b5838b12d6274c3c4878307d21e6ca8c858a876b0e341da83db04210ed611e8a1f146e0e3436782110682019c03280630046005c1f78151036a08b420a83ad076a1dd43cd83e10796267a1dac06500ce0eb44ee8a1f0b3e01a428d86070b1e14c430583b487df277450f8a370b3e0e34367834100d2019c0328063049606d409283e10a3a163c303835707d60eb46b743e1871a1b3c51b859f1af10f6e1648f608733147c0ce438d946e0e341ed8398871b0e341edc06700c64b221c6c341071a0ebc9ba91e707e635ba1c6c38d00ce16fc6208d6e876b275c4db439986f20d0403280631ada0e3611e806c84bb167c506421180ce018c1c6825d076a0f6c16b82cf1f56018c1a082110bf6019c03283990d0e071c2a843db80c60d0410885fb00ce01947d583d105ae0b3c3438551038e36344cf43b5871a09741a0806700c6008c00b902d07060b3c14b8148873b25042ce8a1284bb0e34034806700ca018c1ce8a37076a08f429493830b223eac4ee858f0c0e0b5c167825d1bfe0f441ed425d81a2030c12e86871db90ed61ce8fab00d90e7651b838d076a0e721edc06700ca018c6c9893487a30f041dd892e876b08f450f806700c6250416b85a50d9e0d141d5c3c113990e761c6834101a2030c03681450282097420f438d871a019c0318d650682008c00b81510752053a1c6ca3700ce019403183ab143e0ed40dd81b50b2216fc11682d70d9e0d144e6879b0a36181c1ce838d077626a21a2c06700ca0eb41a283eb1acd0f2e7758962876b0eac03280630b8e001c4a043ab946e019403183af128237fc00386590756170c1a28d8d13510ebe1a0806500c609640da43ab868201a4032838d083e1e243c18259131a170a1d4c24b083d0e9e2d98378847b16bc11e9382874b25644ab945d12a10cb619687bc873b01a4032936a82770d040328063049604ea1cdc3c113bd0e6646389c6872f16f41bc43838b720de61a0806500c609640de43438686251c2ca894486b717d490443598d9e058202ec09f00b90d2638292fc847b050411e413b827606d21a2c06900ce01940e392008687168c2ce8a4e86830db41a089eb0a4a28da1a0c06700ca0d040e38d5f2a110d064f589cd076e07ec4d4433f8bf6199219ec7010e361d3219acb3107762c9a199cb2107ce2dfa196c7990f362752195c35d04aa107a073d26701cd0ca638984490c024de2190c3e706150c76301855286370c249d043198b66185218bc3bb18d9021e043940a862b132c6f5430f8b6a3d42186c09100010c2e6ba812d046d07760ee8e2c85f31ddc33542f78f66162c8c8878905bd0bae857880685c33c3c2a842df86f2326216ec78b055f14e429b80348557086c1304117822e3aca153ceb30dfa1a42152c50f0ed1082e1e28c22840b3c341674203840a3a541018e8e840b082c1028eb483bb10241f5840703ba399a151c1df0cd1000e20c841f04aa000a150d46123820062134c2691cf90a7e1d280ec853b14c42c4428f97262e041dc8aa085031f3c4cb427d8bfa14243b684bd01ee09f213fc79123ca079a13ec4bd272a12da13dcf310f0a353a13bc37721b109d63ce860b0fb509c627a8752804b14a401285af041a08ac215854a81f30a541aa82e5042a03e4184426f8c5617e2136c7010e0630b2135c173024509a65e6919084cf3dec37e42638a5248f2095c263025604a40938c3484c72bec549812d1569096ea048b2e83b7076c128ca8f04a22cbc1e48b2484a32a3c1e383c31681093e284876c84931ba479e423f846a146a11ec9dd1bc108ee6e48cf716dd08e61e28cec846f4b5c1c4411b82361a72118cb57195d08ae099813f006908965a58f8c84431c2423a41878bea061a0bfc10302fd085e1f3815e82871e740a1407b86ee01ea10ac70d20dd084e3cf94e08423096472041b18be61892035c7af00d5011e0d88046841b16bc78541f38f5e3602051c1f3014507f62948ef483f71ba46c340f981f23e220fbc531159d07be1bb8b9c83db1c2421e41e18f1a4fea0efc5f3162d075e07491a483a31ecc566410d821a2ac20e6c3752a4d072668986111a3d071e3c093ca815f1dfc3c380ae838b009c0e1c71522e506de2dd93df067506be3889172834b10fc98c41a186ba093a0cfc35f2439020e3838082833b1e3c8eb419b8bfe49448f34199827a06fa0cbc5b91f4106462ff8f90831f04942e6418d880e23aa0c5c7131e3900fe3c7803e831317fc7ca41879a9611ec1ad418587d21c24487417f89be000a080c101247905ee2d892d282ef3144a88416d8bf633320b2c5fd2999058e38a8351200d058638088ae82bf04b40f0415982b2373c3918dd082b31c7438f8dcc82af1ebc2c541438ce21c8c35341218412081c1ab411f8c5e072208ec3e901223c7c17b41198e163ef2089c6e71e79043e2ee874c821b04342ce85a31a0d043656c859515b5041e331907a820319942a3866681f701542a48f7b029d))))) (q (q (q (ReplayFast.packedGroup 6 0x5fc73443918f6a031438682b50b7e00843678edf0d161e1c3bf893b071610040b382ad05760af40de83b1043602ac3b642b580421b3c641844906521a2c33b822a818b0314014c5af00510316009816f0e1a008436780c5019237d4222844d2a260ad417b40c98cea09a2062c0130f6a1c3401086cf0192111422683432a261a8401a82ad23de14d415a8af7045202ac0628f24856b3cdc8ae8764819305bc3d980130e1a1ed401086cf1dbe1a2c3c287870cea1a841d882ad05762f2457b8229015603143b540ab8a1a141406e40138e1a008436787b12a221df4339805700260ad40bb8013084d01ae06480d904c1004e3da95110efa015c339870d0d9e004c055951b00d50ad66418abd056a0e42213d5110ce61b3c2228c8482af12bc8e4406b8f6211448fb85c703e601ac23281570b09004e01095110efa015c22283430ce61b3c3d8853d1622004c21383b288bb01a465a445b8e0611e4a5a445988661c3c284948f04f9115e1ef8b7a833b0f9c096819c8117184404544379dee083421b8bcc88a70f1461d444b881219221f1c3e325ed0fe65f683ac84871e5496640b787f2090c01086cf09be037405b80ff213d047e298811e888705fc20f405b8b72096402d44418e62119c361443d8a6218bc56e443980a207fa1c8c20b0721081e906891a821718443c68909121640dc97b8f1511422274103810b04250ffe21f8ef28217303c28f8ef30216159c2b4815d1eca25a21fec3fd07fe03720a3c7cf0ca61d9209bc147026d10ce38794c882af1afc35b815702ea0e8c455904c88633bbc2a644298f9e19b2213c7850af63122212c0570dd90666126819888470dcc1f9945b295508e611c8c4a88434cac66f41558a3e18442cc87b108221e1c00583b307d6055437b44118f2a1ec462486c508a61c642b388a51d4d103e385811c826f04dc01a403f8a3e00fa205c35d082d0c961fc82b7082e03363d88325064e0332200c377192d0fc61f5827287df1c1c256408b8f6e1eec096851f249e225c78a88a101163a9a11bc51f025a08dc2a04145828a2ce41f38c0281ab03542b743e187c639ba1edc68507762eea021c60700850f465a483e7183d008e7cf8022849f1c3c12741018a5217ec08042638b56098a080d2e10b56040214ec623053907260e4860b0c3234521a9c3511b3251d2033c06718c1066e12992dd03360622081c10306810d1ea658b72832b0f1c5724017802e0eb2011c023032a32ea0fdc34706a60372063c0c706623ffc169409583f6025210cc21902f90f2e09e8603049a16e40ff866d170e0c721dac3b5076e0f0c55c43b597f60ef455241fb83f631541dd8c02875f0cdc02e43ab85aa0b44025913a80eb1e1403a43a7829e53421d2c3e707d22dca07bc0f7014d0b860e091a8800f001c1704087800e021a17bc00705ed0b7600382dc855f001c15742df800e0b7a001c0070005009600380248457001c115417f800e05fa0cdc00703350e7600390c88737001c37c4397800e36521c8c00717590e360038b528717001c8c04383800e17b21bcc00708610dc6003837086c7001c5df4169800e05a20fbc00703ed0d660038be8868b001c6004343800e2de21a0c00706c50cb60038a9a8593001c7ee4265800e4a3a12ec007253908f60039226844b001c89f4211800e3d5a06ec00701b900d600380348417001c78741fb878a4faa0a7c12d02522a920a2c3df07c62c9a0a0ccbb07be309209dc20b197103561ef8b0481a7019465b40bb86d602ea061c7210dea2fea036c3eb15fd01a61e28c1e80cf0eec60b4065878a3082031ccb718420f1469c402b88863f12011c02315ce0ef46374023877e0f2455c4017973605e2003c0170046001c4a089a90772355c4e64023800e0e5c7d9806d002f07ec003c13b128208441a08007002e28dc01184151bfe05141e389a8804728dc033806500d1005e51b8211068204ec033806500c6005c2e3802300561054034c3ad0755008e09d8940802f04ec4a08007146e0d04129813b00ca018c01180171bfe00ac0a780c30b85001e51b813b128201a400380c39ad60eaa034c017004604ec0a4825d000e04ec034806700ca030c4978d8d038e357c3d9832d0b22162a061c017004604ec0a483c7027608441a0806700ca0f446ff8141133d001e003826500ca019c1a08211002e008c09d823d02920b246ff8415075a0d7c1cd400781a604ec11e806d002e008c0a482c91bfe019403180070cbe0844033859104ca0cdc06187850aa21a0416a83590685034e0328017004604ec11e81490592018c068c5c3000d030e1328065002e008c09d823d02920b2403180070b22030c3c0821106820d7c19b80d501a601a4033873b06861b340b086d11449030e11e80650682084400b8023027605241648dff082a018c003806d0cbe1f4406190e906a2034c0688551095617a40ea822486870f1c61042c984ca005c011813b047a0524036806700ca0b240e38d5f065a16446ec8342865b0d040338065075a0fac108835f027601a41d287b10d9a312438c86cf27650b266c6892e84cb005c011813b047a052412ec9c702762564108834100ce01946ff8415075a099211ecd5d027628dc11e892704ba0d1419688fd05910d1609d839c859304ec108834106be255c1a8892b0f1a061212ec06700c6) (q (ReplayFast.packedGroup 6 0x19dc09b411399e6313a078cac9040101fe1158cd08027004c53e807e81a32dcc60a9319164d02a66988705176101fe5fa870d0d9e03e40098bf500fe02a406881c70d9e1c343b682bb022e0a64031823101e237d421f8f7b02260eb43dd86cf0e1a41ac792873f01b205e48fb8171035206c409141718e1a1b3c792906b0e7e13ac33485f302472fd4141825e8227004c5fa807f022e1b3c118870d00c6071c14c80a90eda0aec0688f2520d61cfc0788df51ef610fc27584e52a260b9c8fb8373024503c63da80210efe0e2c200867e81a31ecc367870d002602a48358f2517ea01fc08b8063046247dc39f84e909d6076a054c7bb00262fd403f81170d9e1c341188063038e0a6405480d10ece044c2838bd30e7e035c15681711ef60eb40bc82d70356069c86a87950e322bbc0788175123647ea078c2830f1a03c446741758cce3beca82417180161a2a089c5070a1e0084367811302de05d47ff810d9f060372068c50705321c3403182310f6a0084367834d05760b1c1ce817502e237d4133810d045e034415541718f0e1dfc1c58171076505d60ba8112838f004c5fa807f022e1c3436786931902012c0e3921d0ece0b4c2838c52838f1c34367868d0f0e004c5fa807f022e1a4c7bd843f00c647dc1189513069a0b9c0e88f2509064cb4275821f054631d4091c6cf090603641f581df0cca17a42c882830f1a236444c81c7119e2dc45e78387024614fa151c7bb05450ade4678fcf0e0a2e9a151c6cf0e1a120c5fa86cf0e1a1a4c7bd80d902f23c94275843f050647dc15181a90362097a151c6cf0e1a1a4c34687871ef60a8a12fcc2904be0a365b883c501e1097e72d94f905e1087e0098f2517ea01fc367870d090613ac08b868d0d26441c3bf8063046247dc0edd46927690746367870d069a0d84349801317ea01fc08b8c8100961a340318267261647dc11880210a0e3cdc06e81d1021a31cc117821b03ea0aaa086c7b500420a340b5821f021a170c0ed423180421b3c0bbc35f14f63964221921c80ff1b3c3d895110ce60ac40bb844500fe2af2117c2450369045e367845882271ecc38685090a0e47dc0898657240211ac79b91e280ff1df4367870d00fe1db4818951100ae1ecc33984410042045c1a28f4b04f901fe367867300fe1ecc220870d0042142428791f7022e037423281d084032aa41e48c06838f22644678545179d048e3bd85210a3e0c2c5ac407f8f621ccc15b86c480271c3403f801300c71b3ca89802106d60a5c79d868d071e19d409b8ce08027004c03f80632769044e38691f70192162c6fa842b022d03c66558703196d03963d98c9c80c71c3401086cf06be29ec3b6849f09be41ec1a040138d9e1c34a89807f17ea00840728063190631dc105822b068600d40b3812300d216440094069837206ec03c92de8027004c03f80e517ea0bb4367870d2a26018c641802118ee00d40b3820b04560d0c0918113050610dc3ca878d01e201a41e281c682271c340898355052a0c0c1e98c72838f2c9c60a8c1d1832071c11a86111e7a0f8c3858b7281e31c343a0878d0d9e32ac59c89ed196627a465782010c2237d43468f3d087e0a245ca870b26320474a49903501e213c41178d0c80c70bb43da801300fe1c3436791f7059208c41fa8062846305bca678eff01920c6c5e64063802601fc0728bf504620bb40a2879503020e4c3da83c5182e305460e825f1832042c381806284bf0bb40b782c084631e54176878d0d9e097c59c8cad196632d4601816f011608c218dc42b1be90bb601086cf06d60de2164c01300fe03945fa87b50b7e05bc2c882c18f2a1c3436791f70f6a1e340a2825f078a305460e8c1f038e37d479e811716e610ac3858e730c0e0d3a0e3cc7318420fac39181c684bf05146558b39195a300c09682011bea3cf421f8b950e164882100cc7318f232dc1f581c79f9e1bea08bc70d1bea44dc34640e58e1a1b3c1af832b16f902de29494cf179a3bfa03fc0130f6a01fc0e380b701ca0a5c33f40e58d9e1c34a898c8f01ca1a4c33d83aa816f1b3c3868bf500fe004c05b8117038e097c1008297029a0aac0fa9073058e14349a4876a85572b141e28aa481cb008436780e484031b3c3868b8900fe004c9da81c7991e1b3c1af8a7b243a137c2868fff1f061cfa08bc44924663cc2072c035071611146fa40c580421b3c3498445059102de03f87b5228e171a03fc7b517ea1c3401086cf018a0ad42df8391088a11341a19513006a059c15580b700fe06ec0dc8079057a4b7c0e3812280ff0aac367807f058e48741c8844d088a0084367870d2a2600d40b382ab00fe0af41d680790a0a0ff203fc7b517ea0e44226870d056a1b3c0108445018a16fc05b9513006a059c0de807f243a1c340bf8c7480ff0aac14a87b5018a1c3415a85bf0722113422280210d9e544c01a8167037a3f4400989891bc63e0c5fa834306f24fbc08b80b70e8245240558201043631d425291a90f6a0fd42df81c91d6e3bc47258ef91dca3ba403f84cd01ca343205bc70d0d9e0d7c53d876d016e3962155c391089a111401086cf0e1a544c01a816706860de43da80c5056a16fc5fa868d14be1dfc639840105560b0438686cf056a48743da83f50b7e12cc18d830105da109e5608b9485570b640de817f86c20aaa038cd5500e2) (ReplayFast.packedGroup 6 0x14d4072401788923f5a009c063002e004c3678d5d0152031c6458447008d02a65b28c2280df0a5c0374063878e02a403186d1002e1b3c05b8449088e322c68b8ae119fe02ec1be83e507be077a05dc7070f1a242478a87070da21e3469893bd046629bc5a886071a5234842dc8187067d02de05480630da20df400b80130f6a1e34010810b024604d457080bb016e004209ac78d0026005c1be80630da202a43da810b02461b3c3d8867305622f5c03a8c8526c232c4008846322663a8c5b541238042011c68b8ae1277a0f440628a6f017634a414c82930bf616e4105854a808f1b3c01087b10ce60ac45eb8075190a3dfc3459361230e32c40e6801f08c61f3c06e8007064e011a085c6cf0e260ad47eb8673277502a603186d1002e004c06386cf078e02a45704063878e018a05bc52d013f14bc0d4406380c602dc0098ae500260df400b810b1a6e346c09184491a0604ec38180130ce21c8c00b878d0042027c5a6813d0c06092c0fc823d038234b43088a6b2a06174c4aa84730a5627d204fc70307ce027a091c013021634dc1be80170f1a02ec14a8bb507ca04ec05d8295176a1c1404f410b8026018c6994011832e004205dc0210d9e1a3c34987850cea19dc3e7822b0aa102de00b80130d9e2b94054c5af256202dc3e78c8280c7005c00980210d9e1ec433982b117ae031c03a9361230e32c464284e901ba320c22383270f9e15447bf8047808e256a00bc01700c605d400980170245018e5eb86cf0f620ac49b084e900c602ec0ed8134802f0f1c00b86d106fa042c05481db1a1502a608580170da2342c03180130f1a008436787b10ce60ac45eb800926c21c648c38cb1150a32146838ad91eba13a406e842b086a1e6475183270d1605543e780a88217005c08583df07ca1b441be87b503b64eec0efc3d1176206c465a41db8f620ac40048a2b01a9042e00b813500c6042a0e8c4f5056612b2085c6d10f2a0e4c9de8d171a62165428f8701021634a43c683c5119e067465a891b1692513c8f341358f2a2f5c36787b105624d842748013230e008465880dd064e3a8c38c80090ce6018c3c68c851eba10ac21a8fd70d16038c3e780a902aa259a054c639119e17a448d81c90fad022e663870b1745005e1e3837d0026022c1f283df07ce04d4054801715f2334c5aa81b187e60d4448f413580262b945da92411971005e0458013002e018c6968d1b1a6e50dc1c292568117004c00b80630116343c0098135032b165468d4135826a004c3ca8d1b1a6e147c338818b1a061c0c0ca40f586e603d2045c0130116343a0cac78d29fd022e00980631e22005c0458134813f1c8c33892cf05b6496a045c0130f2a0df41c98d2d1a3634dc085808b0e0a1c0c5a68bb51a06027c4d5813a826b004c699401780c6004c01086cf0f6219cc1588bd726c2461c65884e901ba3a8c1938135002e05565eb86cf0f620ac49b084e90ce6008420082d1075a256c0d481ab034e10ac7eb868b0a2a10a209acbd7064e1b3c339806300263c4409a83c50832334a09ac2b1026a2bf4584851f0c22104209ac2b1075a256c0d581a7064a2bbc66f815519d9018e00980c700c604d40bac6d11aba307a09ac01300c6048e6ae8c2280c70f1c00980c70246018c9dc413186e62f52091c01300c60652062c7010e0e3582054c3e5004e0cca031c06305260a640b78013018e008405485b3019202d61b982de8153018c14b8013018e02a437f8713016a07441f58aff0576106409840b580c602a414b81748153004c0318299052a0a5c0b780c700421b3c05a80a9087e1a2c639838b07d603140d886d11a52182c69040a982461b4460f8d291a42342c5d880a90b3e04d2091cd251a5a343c6118d37176a14842cf83e5171902d600987b500c60a6414a8297018e05bc0108531016a31cc1c583eb018a181c739922903a637f2062c0c50da2307c5d880a907ca40d2062c78d018a308c69b89db176903163c68c4f1b962fcc3ca83e50e0a40da05ac53100c60a4c14c82970026031c3da80210d9e0d1416f868b085639cc21e862d0262008436780b501ba01e41ae825508160e7c16b406382de004c06387b300421b3c031871322b603142d980c90d1e27ec091807722d20d0c0e3c42b05ed031603187130dfe05bc00980c7038e31cc1f580c503a307446998d251a6e30e468140c5838e05bc63983eb0026031c031915b0e2a1c4c3e786ff08764c8411186070c5a031401382832069071e031915b0d9e1a3c38a87130026031c0ba81c703a31b446948cff1a62286469041c793f6004c09d80b505ce496a0bac7cf0026031c990862d0c5e0314098c13b0da21172062c7cf016a0cac1c1406382ea018c8f98131018905d636795130d1a19d40108013018e05bc63980c90b2216cc0ba80350d261ecc3c391690f6a0fac21f8f9d03621b449de8d0b1a4213dc3ee41b180261ecc03d813a82eb1b3c349802100ee015416c81b5045a097420a806b1d221edc09d86d1277a34a40508d20818f1ecc01086cf0ce60ac45eb936103e6119c58881750352031c39d41a985320a4c01a40c7864e1dc421280c682eb1b3c3d982b126c2119c5eb8ea315fd01fe105807e82e30964976841b0cce089433641238b6605bc6cb81bb049a099a08bc68f0d261e147be406f80421b3c347806f0cea))) (q (ReplayFast.packedGroup 6 0x208c46d8c1f164e4c3c19e849703c904062c88187020217ec96a852b2422352c21881e903a608f40a443b387660f9c1f28a8a87672a541f48a8c82031e341e883b30776233c48d8c650466285c303810118c50f463c68c21119e246c60d8233142e181c0808c188793290c60a40e186da0f241b6878d11de222c46d83d108f24c3c1ea8223087e03842508baf01222d1a1eacc1f077631a21e8cc1b077631921e4cc2107670eec63543a7a63623ec0c38bc2866b006c1b680e30f2a470c1d2833487432d9c60e43919a361674572403b87220e84779803a84fb30f41e2827c807700ec6a643a18e1215147798b1d025a2dda01dc3910e1600ea1cfcae50b46343a1cbc5f30bd50b762cd8da082eb0e2c16e404f809e05d21c8c3911a861c2c5e843918e121c1c5dc438f871e32443d18ca4871f1e943d38da4871b082c668437986f22f1c3838bf8870716dc7db437d8c3242421bcc70b0e1235a2152c36105490dbe1fc83d6857f0fac96642bb85760afc3b34195832a343a1b5c33d08ee52021b2c00d096d0a969a482a48163547c1a780b086bb0e743b5434f81ae0b9c1ea43278dce3202148c5bb242d0a2e83982c70a1e1db212bcd89287500161458005052106f6193836480f301e412b81bc840b463410242a385b20a8c16a43478bf619a2192c5c129aa171a0fbc77927420b5a08fc11f064a07da1a2c66d0cce04143b0834189ba1452199cd3b1a0a13d4697432f803635f2195cae515ae13d456f407180e2471a192c48701b90c8e2a587cf0d210c6ea1b9416860b180425f4071860a01c218cca811a71008e01191c286271c24044403b9de62f6a01cc03b00720002076c2d701da1062185c71d021d0bf6a2f8d0e853b1ecc2d9816f05390be61c5834326490bc6959921b05f10bb6338872329fa155c35241e98a5607a421685ee85a71e5c3cc8cda85731e642cc91c284133e8c15c4133927e3f546a78133027e0e2a041c4f50e0e020c32789850ea6366c18982091fe50b2665e938d197d0b0638a8e9084fb30642ca8c16848b1c145bf41658e1a1b9c062827d0866093c272839d09220914313816482170db408542b98bfe093409e85b909f107a62958bc103d10ade00482950e2a097a15ac7010e3a0584a0a82330dba1d32159c7050e022e8a155c703198d053e0a783a7164d0a8e19182b8852f1b9c172426d84160b8c9ac425f86060c247868d9884bb009c14140958dce0252064c6730191033619180cc833316e40cc42558e260ad211bc62b0631031633a80c482370e8408d42318f660e5a117cb4b071903a60748e84844b1b7c08e42238dbe1dc210fc7130d19080644c83fe812f1c5c04b8f7883bf006c0f041d98e3a23a448d8d5b0e9d074622b953716f5003e007860503a1003e125800e83a3092c5e2832b014905d617e925c815302a42cf85a5157504d62cc8b5e82472ca41f383df167504460df8111037903e672b81d914f23aa2011c797004502a655f85a318fd01be1af82d905ae1cdc197841880370db400d40238f321e6c646401b803601bc01180a881871c5402e83090132320204ac71101f101be00987b500421b3c0bb80948047006c1dd801318d21b44636401b8012030c03780130f6a008c00d40c3824601be00d806f02ea04d400d80130796030a0bac027026b006c037878d026a03440c389091e2a074400d817500260eec0618c21184630ac0b641d18d9e006c09a811d0f1a061c06888ef0fd2242478a81750f361e343dd83bb184230746118c150e3a48e41f581d082eb1b3c00d8013026a0474068878d18d62e146368b3118be0fa415b890b12362084446806f02ea319c119860702da030a0bac09107d213d48e8931908e611e421f8c6506b614ac2fa85ef024a07040f24137826e2e9c3818bb2826f1c143858d00823b19cc00b406f804201bc7d58fc7088e0dbc09b40e78c063e8c09e824b03fe039c0fc40678f2a1f6200dc00906da006c009806680370db409187bb003503460688d370e0a2ed2068c70114fd006e009801b030e009c2ff915903be1f4200dc0d1026a19cc0098347003605d46108c230e0a1e543c688cf12360474061417580260eec6358c6d0e0a0eec3ca8c6b0f1a233c1e3891b1572047632592388037004c144834700421b3c08e843f00ae05d46108c230e0a1e547378293003653e448d80c5183648e41f5838c82eb0eec0ba8c6b0e02080208ec3470f1a3f5c07188cf123608046108b27182a308c3ca8d5b023908063c687cd10aa0eec598812d29ca06720bac17507761dec6538b91166a1c140ce40d180261b3c903871301a2061c01381df868e0f9412980c323ce066c19583eb0b664c5c60c81c1039e174460d4187874a2c6c1f28b2681a304d43678771240e1bfc389801b0f9e10fca7c80d1030e306a068c6cf0ee210fc90386ff29f204d4389801b002648841dd80c3024a3194125832b25664d5200dc43f00261e34a7c890f1cb60d1c19a889b0a3e35d460c8c1b182a0344611801b09ea11cc8be8c1c83b74e3462141879cb614740e78d9c82eb0eec1908b34826b1df414b81232a221c343678a7b06be1cc490e81350fa105561f38236826b12bc30491d48247004c085c7b50129031e02281fe818b11147eb40bb84da308205bc67326c210ac55e4063818a372c3818d62808f) (q (ReplayFast.packedGroup 6 0xca078c0f1024605fa097c12f02ce43640f581b880b305a4162809900b1032e0ed83c5197102161268fa3184e04f40cb85b9063a113c065808505e20e34154826c809b19dc33a81bb009a04bc01a41cb827210e2026c71501320134183830907a60e6a0ddc1f903fe072c04c838a831f32e41e2818e832323e478a88fb11ae0fdc5ea81d083131c243838b9680670db400580332769048e3da849902021c1c56a40338066002c021836d02460624031836d0036016c01d819500c10626005812306da010c019803d003606240a2806300761e34477890911963c540c883c51842308c1d38407247106466578cb705da32d20c4c00b0246010c1b68063006600f40b6c03b00360182091c36d001600cc021805b0322065401d801b06e61ef40b6818911f623e459582f50245065678483c50741064653e8032831300ec8e1816d812a0a32082cbdf247903966a5835b0456171202dc5af00b500f62fd92b103f900ce1b6800b0066018c01e803b0086006c13e80608177504c61040618f7a23ec47c88d71e2a01848e14033812a00ca01ec36d0086002c0198095003600f405d80330016010c1b68105276902ee1b680e280c702ec1e28063055633d2031c7070e02331201ec37302da07843c680bb00c60f1499388fb11f23c5401e91ef07d6039467a8fcf198d00f605d803d15a905b6595812302da0a84930941482ff1e3446788fb17321ef2082c715041200543468267020905b659f8b2c80c31f2c5958131024500ce019800b06da4ed201dc7990f2e114c169403380160db4141801b0076038c19a803b00661c3400e83270dce0a5c02582d5053e0182071c7b515590186005836d04ce1c3419386e7009608cc0bf81b4807700cc1f5800b06da0a0c00d803b01c6078418d87b901c61e34966403b80160db4021803b04fa0a5c1b6826700661c3400e83eb00360c9c373804b05aa0a7c0dd81b50cc63c9438c8fca8077082466b403380160db4021801b0f6a00ec08b8033155a01820b5c28303c1045e13e80618f2a038c14191c280671ecc0b785b300f22bfc0198c95055a162c137862900c100ee14b800b06da0a0c021801b087e099c4fd8f7b022e038c01d816f006608a42c881e0822f045c1b682670016010c3da870d064e1b9c66b8233009631cc1b0832d02d6098208bcf7b13f60db4133843f0016010c00d8117007605bc2d98033045104de0b785b30375045e005836d0086006c66b82090f2a0a0c09b827d2385041662085b3058a3b8a01dc27d0f2a1ef447d8899050600ec8e1403d81760f1c01e40e5a81a018a01ec7010e0e2bca005c20506a205b42c8820500162fd40138191020a0622005c20506a208140b6859100860db40ca803d030e04dc08b8943161a0bfc11180e500160fac18d81de81cb14a422380e5026b113c22382f8822f05b401e836d030e065410285910086006c1af822300b604d2005c11705862ccc0058322826b0d7c19b925b05b604dc3c687cd108a0dbc6818bb505e6024409a8b4680b714a477b820d02de2f340648447064500f60ca8205066e05b42c8804306da006c2fd805b030e0d7c11180e3007a0e441b7c31b00bd0656102833702da0db400d8137030e065454f83a706be0e7a0cac36d02da061c09b8205066e006c0ca8cc1074e0d7c17e419582da04dc102859100860db400d825906de2a041af882d03290e9e38e805e86df096410481e51b2e099c166868e83cf0e1c0f34247848e0fea1a5c3f3237d05b6102835102d9088e3d886df0562088c1a580b682db05b460480428683094c76a4105820a0d021a5c7b10dbe0ac45eb834b26c2119c39d416d840a0d440b6425f86e60fcc92d93a106dd05b61b6801b05fe097a02dc16d00b6041426e835f0a290e6e34886930586002a19ac0e303c10cb60df893703690bfe1af820484bf038c1d342438dbe3a32120c5290b5e1ecc0b7807c807b14a48fa8431007907f697081fd0a5216ac01ec03d01ca052211ec0b9059d08ce16c8c8100961a4a114c16f03763bfc0258b14841305bc2d980c8840b527402141e584b216cc0b781b883bf1e3412140b98172105a0e7c24107f5010e08581cf0e2a010c00483510752097a0e7c1cf004e010a0e7c01b06da010c0ef810b23da073c0cd859104a6042c0718229040a08240f2422997fe2e44104c3e503c1073e1e083bb039e082455241cf87761e6c085819b0b22094c2ff80e3039e1ef447d8899115a07940c74205905a2e3a0f4c74109462f8c69541e5905a30820c7cc43185a30cc0c78c2083bf2fd402141cf804e094c2ff81cf1e36013417f902c83b7076c619418f97b2063c96d410182022dfc3858c2c83b32fc460e41018e0e1c245ba40e18cce105c114863a8087042c021871528ea058c00483510409010e0858a5f01c20db43da81df07b60db408081df01c603841b6801b03b2061c2c8878d0776233c3e68c6b1662317c6308b851236208c38e896504664b44116804283b3038c085836d003630843ca81870f1a233c0ec41df81c60db40c381de81c3042c52f836d01c2040618b8c2281c30db41e4836d066a164400d810b01c604040c3878d01c24b542fa852b2422352c2188125088e07a40e081d3065a07941dd8f0718d6233c477839b1236236c5ea83d483cb1e3461083a1119e1f34477839b11d2) (ReplayFast.packedGroup 6 0x2ce498d8611160623ec28d88c10e561cb408c80aa806f0234090803700d20f140f9813b01aa109c60f870901b50236090803700d2004c0f9813b01aa109c65a87090119048601b806900261e3409d819501aa109c98d870920b102363c6808c806f00dc0f980691aae04846118b730e1204e42d2868504822a9209cc01303c2009c0c34121806e07cc03483c702422b945da824107ca0bf40b841218f2a004c09080bd027105c600980d103c104e654b8ad907ca0c4a090c01304822a5c57083e50e1205fa01bc03700d103be3de89010fd20daa01bc09f0f2a004c09c80ef030e0f94a5583f304e6308c60c8c1f038200dc60d40ef8f1a03bc68d8d170e1202360f088cf011903be2cc861105720d5c78b851b11821c24385831f024203bc2658a2f1466425a09ccbb5175639c45d840cb95b62b941b38ae08157048437040699aae34bc03480cb02ce355c5db8c25027234d469c83e50f2219fc3ce87050e46036484880ab0c16349a034cd57184a032c6ab8bb7017219fc65d86e707ca34743c88bf5169e01a40b481710e162264682817528363442034c59100d20fd2065cd57184a032c0e981f39aae027c118867e83a7355c69d8bb707ca1c2406587910f6634d438f879d06e6504433f82bf23dd032e6ab81d3160e2edc68e8d3b184a1c24308879f0f2207cc69a80cb17ad07ce5db870915a634720e9cd57184a355c3c88bb71a3a34ec04f870907ca2b4c69a40e5835202e605b80b881b3039406c41cd843a01941e282448353297c3738139027f0a6409f417582e6171401540b98dce0d7c53d821509be1cfc9a48bd3055a3e0c05c896682e7090c33b801682cf544436d877d00ae04fe15881f30686326c0d441398dce1c341af8a5f14f6085426f8139018a071209cc2990f6606a41a1817317a60ec205bc7b12a221b6c05b40e58bea0732055cbf529ba1c3437395130f660dcc6208073041a47bc15686750156547c0e98175035201dc49d823304ce0d84130832c81574cbc0558bd306b902de15880b6802314ac389802b08921714536835b0022039409f813881b303643be805a80d31c34373951318ee320c01a820b0456059c0348276848703141158328839b0734958417f8f1a1d040f0817f0b2200ac1954241a562016c2fa80d884631b7c01982b1053208c2114c6df0ce603146424139890a04e2032c0650439027e36f86731ab100ae015827b013e3cc2110c6110441088e3c78791182d08863239249288508761598ba10e1233d2106c68b0d1a015c16f42078a2e4b32102c445089a0d0a0fecb6d025a363a0fdcd8b025a2da20fcd247081249320f2c59303c907a60ed8385237107960b48405249506361ef818c83b718443cf949320b640da0e6c529039a00920e5ceb9032639d20e3d4110f66097a0e2c35f17de47f20dec71d1a7102863ce80a083771e7c1be41ad95422e041e18ba480ab0db42d9819b00a9066668e841d1a71065e2ee82208323081c1094171917e246c0b8418f8a3e53d41cc418d8f3a1c7c477818d259905fe38f92d082e31844225905282d31e7c30882fb2925011e0d680470cd904e63008365060904be2c885fd02e102be1ba80ae824750c461040c78bf6093409e80c70331047e29a826a80fb1ecc018807d0a6600d2016c02d06c5036677b820d09ce16bc12093bf043a2bfc15e8d9681af035c06c873e80b3232448d805881b71c7c06d40fd9ae2360c30890531c9a192206dcfbf080e077a04dc1390135020e48188c312021fa447d8889237a020a065c719212102be15486a080db0ab4036408d923623a406d8b1e810b024423c8e4880c70d4416c82d10832463418083f31e190166a21855726dd015612c85b303ca365c018807702a1011e07f8514805b00b408f40318062011a008cfa3002100ae296802a80a30f9c13f404d8e0220b201fc597007d004619d8010802b005400480438086002c00a80338efa1b7c12182b117ae0b5407e81bc802b002c1b693b500660054021808503890056005836d276a048c00a80510066002c021836d04fa0154071401580160db49da80510066010c3da806317ea013428887150e6a0b0424780150cea19dc3bf87870f0a1c543498df300e601642df8631015e13b40fd8309013204bc1c540599be60164350404da57e09342ff804d0029018e005836d00360a34031825d03c1018e09180510066010c02a836d001600ec02183730036002c3de836d051a06448e14055849a05bc10485b300f202cc348851505010146005836d276a0144019800b00860db413e805501c50146005836d276a002c0b4803300a22fd41b680630e2a10fc00d82c103c24c6c47d817f1112226446b8337081a032c1848303059232d404682db003207a20bfc8fb120222643f480cb06361d3a0b4c9fb1ef600cc21f800b00860db400d85ff17ea093402a81cb08a20d64217803b0f7a24043f488fb115a226403189f5031e470c0b482570e9e103465641699de615149c68385186d01461b6800b051a10fc01980430036048c028825d01c6470c3cb817f01e3515c6184055849a27ec2d9816f1b2e06e40258ce1005a071a028c37300aa09f43d9909d22d233840289193049a4ed202ac373051a10fc0b4805500a2464c126931b032203c20b4c3730f1a45a43c987bd11f60644467412397ea)))) (q (q (ReplayFast.packedGroup 6 0x18201ec13b00264c6c47c8f1511f6226400a878d007a03c47798c0f0a3e10fc348866f11e20e040918c0d1842019c2038160807b004c98d89010fd223ec44c8c291de610fc1b580d2805f00dc00287731a7600dc0028773007a0094920871500120a5402489171a3a2f7401786930d9e32ec0218d34809300dc0028773007a0094920871500120a5468e89e117ba00bc3488edf0cde1b3c0248319197634d43808043831a3092017c73502b227845ee843f131200bc18c8d350e0219c4688851f184a05040cc8f230aae0dfc765403d804a0a5438a8005006e16e40828025089e111c03b834305c60a1a002cd57004a002414a8037007a0fd400280551b5635c46d18c3f002600542109327036223ec5af88991aea10fc021405580aa004c0028d57007a0fd401282e92636240447c87e91e2a284450a8c191a320f1415a4055800a355c68e40059aae00f401280050b7e0a5400a833307ea144400481590e6a3bf2024cbdd184a34440a08d390e02063a017cd111a72147c38081411cb500166ab803d07ea00dc0128009000a34ec00989e10f7a240c46188f91e2a23ec44c802f087e04ec021c715052a1a4433a877f14da26ac0d883f3013a08bc211402f9de622c41a880fc800b355c012800913c200f42df83f5052a00dc00280130f7a23ec47c8903103a3c54461804307d600bc22e800906a206c420b822d26ae0704a0f8d7f188e085c5a3402f80261ef447c8f1500861cd438f836728863c04303802f1f9201843808d2a805f3b3c1f5818105d2100c1a8823d1dce0b1418880e9005d001601280090e6a355c01e829502b200141fa85bf1d9e34446128cbb1a5e0e1c0fc40059aae00f41fa85bf004a0a54767803703020ba41c9840306a226ac0d883cd1dce027442c885710ba20bc40287f3000a2c3c1c38e031d16068c7b3815127de3a94101810902b900f66ab8037004a0a5409980151a76355c01e80250012278401b8295026600541998511122e1cd40ac8dd50386354c46792cd197623a42038750807b00dc0128d57052a04cc01e8015009234ea01ec35100120a5401e8062809300244f08351052a04cc00a83330d9e245c0ac943d021d010e3cf9053281a48e46df403d87e6247a01bc0251aae0d2c33f4025807a00dc04f804302de16cc0128015009202bc10480b4808700dc0328055013e0094373870d016e2fd4a89816500860a6403b828d04fa05b2032c055004a019403a8101078a06240454075804a015401b809f00ea0f2c009827d263623ec3c680d5119d019602a802500ca01540128037013e01d41e5827d0452004c98d88f91e2a23ec46b803b238607441b98bd507ed01d602a809f004a004c01b8075002a0a64149811700ef17ec2dc807f0416111c2a5407580aa027c0128013006e01b403a8065839a1c04032407584fa05aa036c5b90055017e3c688cf12361c7ca068a7700bd00f60c5803680670ddc08f402580aa01d401286df027e00ca012c0250dce1c34a898075006e355c02a8bf5007a116405c85b3008f08240188076804b00dc6ab805500ea2c1c04f80af0b6605bc104802500622f7406283791976233c4358bb700da01dc2ff824d1b2e06e4059804680db0a746ab85b302de01e43e78159018e07b427782370cca19b4314822d01ba01b420940c79b9e36f46b4845b1ba101de012816f0b660a9c09b8077006a0bdc215869105961a2a062c0af004a16cc38980c51dc6365c12682a6818b1c4c03b8035018a1114165869080eb031c05b80c700ea00dc6ab805517ea19fc0b28c2517ea2c1c5ee8d11176e033469a8cbb1a72102495740cd97ba32ec5db8d05169e34e44b288210a4d031e01b8055018e1ec415886df17ae00cc339936105320a4c27481ef006a0314215868b0f9e0ac46588ea30e76461c1d680cd0a2a05e44ad81ab034e19b2063c0c700ea01546ab8d3b1aae34d46ab8d1d1aae2f74583879f01b21c2406d80df0e3e06ec96683f11a4d037e3848cbb1a222d3c68287cd0e3e4b34411840912c9036e06c87091aae1e7c5ee8b070e26036c65d871f0376349c06f86cf2a2603d206fc3f1032d036e3848cbb1a222d3c1f08909123623540988d3881b3355c5db40c79aae309205cc499035a09440a6812b0171027e02a808d9aae19fa03ac0370bf6472401b8383184a02343d882b10dbe19cc03a94971579023602a803707062c1c04685b90056031c65d8d350f220de44848f150f9a208c5a78bb71a76341419c940d0122103c20481e6811b00dc1c180550cfd00962fd802480ab00dc0468341013e0d7c0b386e70e1a297c1238215007a015415290730a0e043204fc341013e00f402a81c68173024400080ab906203dca6082d8811b00dc12f82591da901a612c88ef21224b343f4860707d619a40a984ef257501660ac87351d1500de02c803700d230741e280e51965016601b80691a5a2ebc60e83e50e120f141e38cb315be027c694879700b21c7c3c6813903be42442c880de80b3027c6948d2d175e0f9468a8baf0e12004c3c681e1119e01643388d2a806f01a401b808d02ce06a40098d5717ea19fc213845d01b21e5c07180610e0a034a046c03700d202e4046801317ea065460c8c03164e1e54308823e811b01a41e2803701721e543a080130f1a2fd40ca80b7084e32bc4f689e9196a) (q (ReplayFast.packedGroup 6 0x1dfc3d5805b0026019401f891b124222644618067077201cc07592d918c101ce00283b904f2319c3088985002e317a033c7910f821eac02d87930efe1f1c2c88f9715722b841b4806701d62b7c3088985002e2b5a033cad90a3e23c43388ae2807f019400980350f821eac02d87c70b223e5c031803f15c2032ca068adf07d6479c07591bf15222b6454b851f0e12067201fc7c10f56016c7cb836d000a0ee4634940d06ce0fac63391bf23ce03ac5c28b31030e3184384803e80cb004c01a87c10f56016c3bf87830f021f1c7cb836d000a018c5fd8c1f154a1c7c0ad8f3d16e61c24032806700e63c5446a8bd5184101ce149829906da1f043bf8f3d16e61c247cb8c1f0e3e2a943d5805b11ce01cc59381a122b241cc05280ed066e1d440ec825301d617fc6224073917a225c16e9301183a03ac60b4067800a1a3c34687350e263a5c07d8219039501961b6800517f62a9479e8b7300b6056c0318c1f0e3e1644144868f0d1a0eac61087350f9e1c4c7868c1501f6173c60d8d9d24ce39546b98193261607ac74a40138f821eac02d877f0f8e16447cb836d00c617549298013183e305c60e871f044206442a1802480271f043bf8f3d006a0db42ea822324a61f043d5805b0f263e5c03180131a1634245d4871f0c221c241f290908027494c3e087ab00b61dfc3e385911f2e019437f87090d162ec45d7843f002501963e385910f821eac02d851f24a60db42ea8223033a07a40138b46806b018c1b6803500ce01d4374800518aa0ee4562925319661e841b487911f66016c3088065196a1c7c1b3891b00f201cc79e80d5212101ce337877f11e21f1428f807280f31c0465b406580ce4f7403a403580ce01d43748791000a0ed41ef83b724a6319c7d9805b006a31a403280090e122e1201ac71f006a1c1c569403593a2317c01a817318c101d60028075078a3eba03ac00518aa0eec65d40738b7632b2033cc03000a2fec1df8c25076a1ba403392531839019e601800517f60efc61283b51f66016c37480670f921f2c0a281e5036e305a033c3ed1f66016c829892310da184437487a100ce2dcc0048f3d1842307c3bf87010ede1f142dd822280cf1c242099037046a088c0db8b2680cb3d44187859102d2016a031c06700c634ec002831680c70014636806319720db461187910dd21f043bf8f3d176a0f940328ae51f66016c3e380d10b2216f40ed8d2c80cb0194033c36d1845019600283b918d9018e1b683b71845016e02d836d183100de1a88295006d016e0318caf0f22016c68b800518c61e941dd83b91a3a2b6c37487c10f8e17543c0877f0b7a341c79e8bab07ca019468d871f0e12242c84882071042181c0e483eb236a509420d8b45038208b40af4065800a318c1dd8d1d00c632bc1dc8adb0dd2175468387c70b221f043bf836914be2cf46fa8289168a10fc1904063800a0edc6314061a42e1bac8ea81b300dd0176375807080b70db460c800518c60eec9ee8d1c80b319cc36f821f002901563818c10808f2a3454a840f154d010e59b8b9329da31ea019c0330152321c2d08ca080830db433f403d800a042a01dc351056d00d628f879d0c22164c10981911086246c48e89211132228c461924f0ace1924020818308aa0baa019c0a9158500c61a781d52a3d00be1a8829500b900166f9836d000900b61578396804b2fc461140138e3e0642002c02f004a004c0188005005a1c542d9816f049a032401d8f3c80630014009802500121c5401685b3015e011a016c02d000a004c978867e805b0d2c0124013804a00b414a80151f920094002802d052a005404b800900261ecc01893b500b6038c019823902264c9c48088f911963c541b98c4100e647bc14d82ad04ca0fac13a8143265e36e2019c02d004a001414a80150062002400993b500b6038c3da803319d60dcc8f794331f9900ce0168025000a0a5400a80310012004c9da805b01c60dcc7a491ef0bee0faca0a945d06ae182c6d94031935602743d9807b07160dcc4558422805b00940028295001200b401e8fb300b600c4019833317ba1c547488cbb0282056448b88cf018e23a448d8751080e1f72019c009052a3ecc19985111aa6245c02d8bdd02de1c5439a815919762d3c76680330d221a4c33a82690d9e164496886611b9100ce1338e87070e3092018cfc91f6634bc7d98009052a016c0168d53012e2f740b7871500621a4433a826918e616441f583fd02b24cbc02a804902b2233c4c040319f6600b46a980af00120a5402d8bdd040a111422691ef006a2c4433780310b2210fc38a81590fa217dc25a830705b60f4c01981250086012402acdbd1b9e08ec05040498e0234e2021d221259e363a01ec025000a0234016c0bd007a0d4414a816314ba26ac38a80090a220ccc1a982a9055a010c0e78093013200b40e185c7006201f41c583a305bd010e14a835102c6297402189870256171c0a68e82808726ac1a887b300f60fcc09a8423082e028c1ad403d817a26ac04e829506a201740b18a5d001200f44c3812b0296171c02c403d9356027414a835100ba1ecc769807b029100ee6cb82cd05960b1418186a1079e2bfa01bc05d00290016002802f804a2fd404a4005804a0a540048037000a49040178015026617f413e803b002a004c38a803d017610843808161075e) (ReplayFast.packedGroup 6 0x3dac083400d801a005400080070e1a29ec1af876d16fa127c26f80c10205003600a9159000e1c4c0078001000a0074038802f14f60d7c647876d0a1a00347ff896700de1afc34a811d2a2205340198035064a129473d8ddf1cf23a0401c81d6802b003c0028015078600da00ac00518a9003e0028ab8800300140158ab90056008c548802b0002003c58c80eb0f821ea40c58af115d62ba43c7851f002a2a641f48af3255e0e541a440158032003e01580150002062c57a40018002003c020801b800a00ea007c019000300ac54b8001002a00ac57340018046124c055836d012203ac0a6800f000100561b680150f6a009200ac18b005624cc0118a8d0f6a01043c68015154e0a2414a829305320ecc54a80910e16006c023890b066e208420f8419045a0fac0f190350382181c0168aaa803700ac0118005002a2a3455387b5052a0ecc54a870b00862aa4048828915461e6c498892d0082100c3c680471cde242c19b891b1042107c20c822d07d6078c0ef8fbb0e32083c53d8315003630841858ab2808717ec13186890fa100fe0128c24806f0db45fd402b800a00dc1b6802b078e2fea015c02b000a31bc01bc02b07820ee4018c36d184900be01783b907820db4597402f800a2cdc1e3836d164500ae0118005005e2cc401780eb00563e5c01840358252049c5fe403180460db40a68005000e003c0388b8506be01bc12790f3061a317a017c02301d600ac1b6814d1f2e00141dc8007001e2c9c1af807100de093c5b990f3061a3052015c36d000a00a41da8c5480530ee41de8c02804717fc8e48006803b1b943e087c70efe1eac00b85c080331f043bf82488027086c79c40118e6e0cc415d400f829e2b645a18127182d002e00282a280130db43328009000a02b40854009a42e309419f8bdd0cca17cc2ff94b70cd6003c21f95111a4e002409581fb04b2354c005812d169d002e6a2845b03f90026a5b86650be6003c693843f2a2200242ff866b169e34d41f3800b11ba52dc6828d3908f20152007c6650be617fc008800f1a4d00461f38b4e801f0cfc00486650bfe52dc3358011025609644ba800f025a0edc0028b36802317fc005889f18b2003e00280ad18ad002e144822d104621541c4800506d20a5402140098cca17cc2ff87cf067e52dc37382e50d1a007404a8f7b0f0e00c2003c063000a00d4009800f0f22009400380090776002c62f8289052a1c1c5c283e500220cdc027840f1662039c6309225121e1fa4429889b0032319c62d819b024a515200cc707003609c2008c00b052a2e1462f8293053200441d48b308023107c38383e50f22242c410809113a208b412c805112ca319c0928c6109ea0fbc10593052631002600380350026003c0128005002200645db800902c626ac1a882951e1a105c167824b2319006600880350832003c1f2879100c6001c0098d050e0e006447787e906660cdc3a88013037a018a00cc011002600d40079303004900460098007006a003c012800500222edc004816313560d4414a8f0d059e490c8c64011800e004c682806307d61c1c007800518de1e441f288cf12361e8491c8d38800f00443ca8007000a003c00883bb18c2006459883e7006a004c0128023000a003c00883bb00c61c0463540238776001400d89d10112470c0978c66803300140078011077600d4009802500c6092c00c804d18d5006600d8011806a004c00780250f2200140318c6f002218140178bb70e120f943d08019005e009a00cc1bd00d10046009800f00c62d3c1f38011176e01240318013001e00d40b182db001234d43c888ef11b6006469c4011800e004c6888b4f001e04b41f3800518de0da4389879100c606144298389051229a469a8d3906d20f9c0968791030a214c1c4870911de236c1a48019261e147429082ef08e6349c1708ebe800f00d41b68013001e00943c8800500c624fc09982550052016c0038225005601b414a80110b2203440c3802318de0e3c5db8d391a4e2d3c69a8369030a19c41bd4023800a008a003c133127e1124300824b013604f41498006804b0014390800518de0ee4573400f802600d41b68c25004a2c9c01b8027006a0db40128063000a004c6128bfb0782003c60f818b06da309459380370da22a945fd879b134e100c60a800b01ce305c01f8c1d0d0a020ca30403f84964bb42ff819b009e07fc2c885b3024a1fac02d4025802600d41b68c2500c6003c60f86d1000a2fec1e08aa50f1a009460a80150e0e0a2414a8b73074a103c467833711d24bb40ec833d18410096009836d184a018c0078c1f0da200145fd879b135a1c4c0128601089200ac610859101dd009601a836d00c6004c612800517f60f04552800f183e00943c6868528c223ec47e88d7030a2dcc0b182db00323082012c6d106da49045b983a50e12017a007c005002600d41b68c2517f60f04552878d00b200241448b73004a30740078b2703160db460a840f066e4bb2007c36d00b20a644d6829300ee305c004902d03360b1c2d9805b001e0494197402586da004c612800500c6009400d863d06da00245b9870917f61e6c3c687bd11f63ef40138b26804b18f41b68013184a00145fd800916e61b7c33983c1154a1e344d685910d0a0e8401585291f423dfc60a8025034a2c9a009c6e9000a018c3e387c10b22))) (q (ReplayFast.packedGroup 5 0x2fea011c1810dd20032010d2cd119e35da00fc36d00062a9200ec741000d000e00e8005000e274400f807514f61b9c006835f033e137c001401f800e1b9c0068001000a319c38691c5242e0a447d9877f0b22318402d86e304020a1200ec369076e001c38680010dce007429d801f238a485c13c877f0f561644371868d00b610fc1448ef302aa225c44c8f1500420a146594021800229ec59e871904262d1a00fc0070776007a00ec0070776007400fca39002e01d200ec0070dce0ee41db870d0002471490b93dd0efe1b8c00e8325158a11240e2401d800e4f74002829100c232b2008c095052a06bc372809506aa030a005c005051d000638691e90dce0002004d365002100060008005003e16cc2dc80810e1a00243bf868d0d164bbc08585bd052a2bb41b68b070a1610fc2c8801c8013007c2d980810e1a16e48fb800b004200243458f7b06da1a345fa8eb3036a516414a89fb03ee1e2c08d83d880174bbc00586770cea00f400f85bd00ea007c2de8a3906e23092005c93b0ce6015c33b80210015007e0128023003e002433385fb0042020401682e519c206fa016c0250012008402981be80572fac34640258046002433385ff010217ec3868c81004204440df836d1d650086011808100121c3401286e700421a3417287870efe012c8b485fb0b72199a010c70d0dce0b1c3b6850f052a0204022802524a60db43b38bbd057a00245fa92ed005600b40dc9459000a042c01090f1005e096c5a0402f800a03e471681dd18b900b638686e706da008c004802b0cce17ec5fa82952a263acc08a80b080571c3437382c70cba1db2012c6e700460204004870d05161a3417286750096435c1a3845080472fd438680250dce008c015802d005d008e01180cf0c7500be373870d0102002406b8767028e0d12016c0250eee020404a80a70e1a1b9c016802b06da07c400495110f7e02dc08580210046089c91f826703720002016c02500561b9c004819f06be141c32980e0804b1c3401282150ca61f42012c6e7010205ec5fa80950c5218ac0f8835f073a03dc012402b8ca24722011c777214e0842004c6e70012197c8e440098e1a002432d86550eda02fc3b2400980460022012c03d004300844ce897f150e29340428a7080471c3479f401d9cb6344200cc2e70ef24fca00bc6e702ed00561b68181007d003e0068001001e00541dc83c106da313200ac0051616023c1b68aae801f0034000800f07722b7a007c0010f821f1c3d585c106da00040068aaf077a302c00387c10f561dfc3e38017001e067a006c36d0019003e00080050a22127c3868df502fa45cc07d90d703ea) (q (ReplayFast.packedGroup 3 0xb1c00a81b5001e3c9c9f781f707b9005691d92670e1a1b943e087832a26004400c83dc80170db4005401380120d7c1b0870d069a0044000801313ca01aa009c0110e1a1b94a8980190f821e0c04383dc801f004463e826680131b94000870d0eda002407f8b7d0f821dfc0ab86e280131c3437293dd05ae002416c400d8b5a09e2005c01f00160f0400a80071f321bac002800f00de003431e818100ba009c8ea80131cb1003e014800a801b0604007800b07821ba400a400b8046002c01283c70302003436f8d348017008c0028025078e060400686e719521e74020801b00161c241f287910d9e1c7c0104025800a) (ReplayFast.packedGroup 2 0x6007400080628007002400380050006042c1b689ad002d0026001803080031b9400087c7001216d400640098dca1f043c1800906be48ec00588b30e1a00443729513069d002e38686e52a2600241b680110026002c14887c10f061dfc01580f30dc6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41569 : (runProg 6 (evenMask 217) (s41569,get4 s41569 0) p41569).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h36 h46 h63 h64 h84 h93 h94 h100 h114 h117 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u29 := (R u93 Z1447 93)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s41569 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3388,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z705,(R Z4456 u117 117),Z705,Z705⟩,⟨(R Z1604 u127 127),Z5325,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 Z2391 126),Z6878,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3661,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u65 Z853 65),(R Z4711 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1897,Z5468,Z1897,Z1897⟩,⟨(R u114 Z2596 114),Z7159,(R u114 Z2596 114),(R u114 Z2596 114)⟩⟩,⟨⟨(R u71 Z368 71),Z3862,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1123 u94 94),Z4878,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2055 u36 36),(R (R (R Z5659 u36 36) u100 100) u117 117),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u62 Z2774 62),Z7851,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z546,Z4192,Z546,Z546⟩,⟨(R u28 Z1291 28),Z5206,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2234,(R Z5770 u117 117),Z2234,Z2234⟩,(R u121 Z2956 121)⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3456,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u71 Z745 71),(R (R Z4487 u36 36) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1659,(R (R (R Z5359 u36 36) u100 100) u117 117),Z1659,Z1659⟩,⟨Z2423,Z6898,Z2423,Z2423⟩⟩,⟨⟨Z294,Z3716,Z294,Z294⟩,⟨(R Z940 u20 20),Z4782,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1949 u46 46),Z5492,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2625,Z7284,Z2625,Z2625⟩⟩,⟨⟨(R u65 Z431 65),Z3885,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1158 71),Z4934,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2089 57),(R (R Z5682 u36 36) u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u63 Z2834 63)⟩,⟨⟨Z573,Z4256,Z573,Z573⟩,⟨Z1379,(R Z5243 u117 117),Z1379,Z1379⟩,⟨Z2255,(R Z5807 u117 117),Z2255,Z2255⟩,(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3524,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z787,Z4528,Z787,Z787⟩,⟨(R (R Z1735 u36 36) u50 50),Z5390,(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,⟨Z2461,Z6978,Z2461,Z2461⟩⟩,⟨⟨(R u71 Z318 71),Z3760,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1002 84),(R Z4809 u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1976,Z5601,Z1976,Z1976⟩,⟨Z2659,Z7464,Z2659,Z2659⟩⟩,⟨⟨Z482,(R (R Z4002 u36 36) u100 100),Z482,Z482⟩,⟨(R Z1205 u20 20),Z4989,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2159 u46 46),(R Z5713 u117 117),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z2878⟩,⟨⟨Z599,(R Z4300 u117 117),Z599,Z599⟩,⟨(R u28 Z1404 28),Z5263,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R Z2290 u100 100),Z5844,(R Z2290 u100 100),(R Z2290 u100 100)⟩,(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3606,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z808,Z4594,Z808,Z808⟩,⟨Z1791,(R (R Z5444 u36 36) u100 100),Z1791,Z1791⟩,⟨Z2495,Z7067,Z2495,Z2495⟩⟩,⟨⟨(R u7 Z335 7),Z3823,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1049 u29 29),(R (R Z4844 u36 36) u100 100),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u71 Z2016 71),Z5625,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2697,Z7701,Z2697,Z2697⟩⟩,⟨⟨Z517,Z4060,Z517,Z517⟩,⟨(R u84 Z1227 84),Z5031,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2206,(R Z5743 u117 117),Z2206,Z2206⟩,Z2920⟩,⟨⟨(R Z675 u46 46),Z4361,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u62 Z1515 62),Z5287,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2332,Z6749,Z2332,Z2332⟩,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3425,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z714 7),(R (R Z4469 u36 36) u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u28 Z1612 28),Z5344,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2402,Z6885,Z2402,Z2402⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3672,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z864,Z4724,Z864,Z864⟩,⟨Z1919,Z5473,Z1919,Z1919⟩,⟨(R u114 Z2605 114),Z7167,(R u114 Z2605 114),(R u114 Z2605 114)⟩⟩,⟨⟨Z387,Z3873,Z387,Z387⟩,⟨(R Z1128 u94 94),Z4886,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2070,(R (R Z5665 u36 36) u100 100),Z2070,Z2070⟩,(R u62 Z2787 62)⟩,⟨⟨(R u28 Z552 28),Z4211,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1313,Z5212,Z1313,Z1313⟩,⟨Z2238,Z5780,Z2238,Z2238⟩,(R u121 Z2963 121)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3472,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z751 71),(R (R Z4496 u36 36) u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1674 1),Z5366,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2432,Z6919,Z2432,Z2432⟩⟩,⟨⟨Z298,Z3732,Z298,Z298⟩,⟨(R u84 Z945 84),Z4789,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1955,Z5506,Z1955,Z1955⟩,⟨Z2642,Z7294,Z2642,Z2642⟩⟩,⟨⟨Z453,Z3976,Z453,Z453⟩,⟨(R u71 Z1167 71),Z4947,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2112 121),(R (R Z5688 u36 36) u100 100),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u63 Z2840 63)⟩,⟨⟨Z579,(R (R Z4266 u36 36) u100 100),Z579,Z579⟩,⟨Z1386,(R (R Z5248 u36 36) u100 100),Z1386,Z1386⟩,⟨(R Z2267 u36 36),(R Z5812 u117 117),(R Z2267 u36 36),(R Z2267 u36 36)⟩,(R u121 Z3046 121)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3546,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z795,Z4543,Z795,Z795⟩,⟨(R u114 Z1755 114),(R Z5399 u117 117),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7025,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),Z3786,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1009 84),Z4828,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u7 Z1986 7),Z5606,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2663,Z7518,Z2663,Z2663⟩⟩,⟨⟨Z487,Z4018,Z487,Z487⟩,⟨Z1212,(R (R Z4997 u36 36) u100 100),Z1212,Z1212⟩,⟨Z2177,Z5718,Z2177,Z2177⟩,Z2890⟩,⟨⟨Z629,Z4308,Z629,Z629⟩,⟨(R u28 Z1413 28),Z5269,(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨Z2295,Z5850,Z2295,Z2295⟩,(R u62 Z3190 62)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3613,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u1 Z814 1),Z4614,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1813 u100 100),(R (R Z5449 u36 36) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2504 u128 128),Z7073,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u7 Z340 7),Z3827,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1076,Z4849,Z1076,Z1076⟩,⟨(R u71 Z2022 71),Z5630,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u114 (R u84 Z2707 84) 114),Z7791,(R u114 (R u84 Z2707 84) 114),(R u114 (R u84 Z2707 84) 114)⟩⟩,⟨⟨Z523,(R (R Z4076 u36 36) u100 100),Z523,Z523⟩,⟨(R u57 Z1239 57),Z5049,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2212,Z5750,Z2212,Z2212⟩,(R Z2928 u128 128)⟩,⟨⟨Z679,(R (R Z4421 u36 36) u100 100),Z679,Z679⟩,⟨(R u62 Z1520 62),Z5293,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2342 u125 125),Z6761,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3441,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z722 7),(R (R Z4477 u36 36) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u28 Z1623 28),Z5349,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R u63 Z2407 63),Z6889,(R u63 Z2407 63),(R u63 Z2407 63)⟩⟩,⟨⟨Z267,Z3690,Z267,Z267⟩,⟨(R (R Z890 u20 20) u50 50),(R (R Z4739 u36 36) u100 100),(R (R Z890 u20 20) u50 50),(R (R Z890 u20 20) u50 50)⟩,⟨(R Z1923 u117 117),Z5479,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R u114 Z2611 114) u122 122),Z7197,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩⟩,⟨⟨(R u65 Z415 65),Z3877,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1137 7),(R Z4898 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2077 u100 100),(R (R Z5670 u36 36) u100 100),(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R u126 Z2813 126)⟩,⟨⟨(R u28 Z556 28),Z4224,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5219,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2242,Z5786,Z2242,Z2242⟩,(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3498,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z769,(R (R Z4502 u36 36) u100 100),Z769,Z769⟩,⟨(R u65 Z1695 65),Z5377,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2448 u127 127),Z6928,(R Z2448 u127 127),(R Z2448 u127 127)⟩⟩,⟨⟨(R u7 Z306 7),Z3738,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z952 84),Z4794,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1962,(R (R Z5590 u36 36) u100 100),Z1962,Z1962⟩,⟨Z2647,Z7301,Z2647,Z2647⟩⟩,⟨⟨Z469,Z3987,Z469,Z469⟩,⟨(R u71 Z1174 71),(R (R Z4954 u36 36) u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2121 121),(R (R (R Z5698 u36 36) u100 100) u117 117),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z2857⟩,⟨⟨Z587,Z4276,Z587,Z587⟩,⟨(R Z1390 u92 92),(R (R Z5253 u36 36) u100 100),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2274,Z5820,Z2274,Z2274⟩,(R u121 Z3059 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3551,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z799,Z4556,Z799,Z799⟩,⟨(R Z1760 u100 100),(R Z5413 u117 117),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2481,Z7049,Z2481,Z2481⟩⟩,⟨⟨(R u71 Z327 71),Z3799,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R u84 Z1018 84) u92 92),Z4833,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R u7 Z1993 7),(R Z5613 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2671,Z7602,Z2671,Z2671⟩⟩,⟨⟨Z491,Z4030,Z491,Z491⟩,⟨(R u84 Z1219 84),(R Z5008 u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2187 u122 122),Z5727,(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R Z2902 u64 64)⟩,⟨⟨(R u93 Z641 93),(R (R Z4324 u36 36) u100 100),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u93 Z1485 93),Z5274,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5869 u117 117),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3633,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u1 Z825 1),Z4644,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1817,Z5454,Z1817,Z1817⟩,⟨(R u57 Z2518 57),Z7079,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z344 7),Z3835,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1088,Z4854,Z1088,Z1088⟩,⟨Z2032,(R Z5643 u117 117),Z2032,Z2032⟩,⟨Z2731,Z7827,Z2731,Z2731⟩⟩,⟨⟨Z531,Z4088,Z531,Z531⟩,⟨(R u121 Z1271 121),Z5195,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2222,Z5758,Z2222,Z2222⟩,(R u57 Z2936 57)⟩,⟨⟨Z685,Z4432,Z685,Z685⟩,⟨(R Z1574 u29 29),(R Z5303 u117 117),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R Z2347 u125 125),Z6811,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3447,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z736 71),(R (R Z4482 u36 36) u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R Z5354 u36 36) u100 100),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u63 Z2413 63),Z6894,(R u63 Z2413 63),(R u63 Z2413 63)⟩⟩,⟨⟨Z290,Z3708,Z290,Z290⟩,⟨(R u114 (R u84 Z906 84) 114),Z4773,(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,⟨Z1931,Z5485,Z1931,Z1931⟩,⟨Z2619,Z7224,Z2619,Z2619⟩⟩,⟨⟨(R u65 Z424 65),Z3881,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1145 7),Z4924,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2081 u100 100),(R (R (R Z5676 u36 36) u100 100) u117 117),(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z2825⟩,⟨⟨(R u28 Z563 28),Z4243,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u28 Z1347 28),Z5237,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2248,Z5794,Z2248,Z2248⟩,(R u57 Z3021 57)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3505,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z779,(R (R Z4508 u36 36) u100 100),Z779,Z779⟩,⟨(R u65 Z1703 65),Z5383,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2452 u127 127),Z6937,(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨(R u7 Z314 7),Z3754,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z969,(R (R Z4801 u36 36) u100 100),Z969,Z969⟩,⟨Z1972,(R (R Z5595 u36 36) u100 100),Z1972,Z1972⟩,⟨Z2655,Z7410,Z2655,Z2655⟩⟩,⟨⟨Z477,Z3997,Z477,Z477⟩,⟨Z1197,(R (R Z4979 u36 36) u100 100),Z1197,Z1197⟩,⟨(R u121 Z2128 121),(R (R (R Z5703 u36 36) u100 100) u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z2874 u117 117)⟩,⟨⟨(R Z595 u92 92),Z4284,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u28 Z1397 28),Z5258,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2281,(R Z5832 u117 117),Z2281,Z2281⟩,(R u28 Z3081 28)⟩⟩,⟨⟨⟨Z87,Z3582,Z87,Z87⟩,⟨Z803,Z4578,Z803,Z803⟩,⟨(R Z1787 u36 36),(R Z5439 u117 117),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2487,Z7056,Z2487,Z2487⟩⟩,⟨⟨(R u71 Z331 71),Z3805,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R u84 Z1022 84) u92 92),(R (R Z4839 u36 36) u100 100),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R u71 Z2007 71),Z5618,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z2692 u20 20) u36 36) u50 50),Z7630,(R (R (R Z2692 u20 20) u36 36) u50 50),(R (R (R Z2692 u20 20) u36 36) u50 50)⟩⟩,⟨⟨Z500,Z4042,Z500,Z500⟩,⟨Z1223,Z5021,Z1223,Z1223⟩,⟨Z2196,Z5733,Z2196,Z2196⟩,Z2910⟩,⟨⟨Z653,Z4340,Z653,Z653⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5281 u117 117),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2323,Z6731,Z2323,Z2323⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3645,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u65 Z845 65),(R Z4696 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1879,Z5461,Z1879,Z1879⟩,⟨(R u121 Z2547 121),Z7124,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z364 71),Z3858,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1103,Z4865,Z1103,Z1103⟩,⟨Z2046,(R (R Z5654 u36 36) u100 100),Z2046,Z2046⟩,⟨(R Z2743 u61 61),Z7837,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨Z541,Z4104,Z541,Z541⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5200,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2228,(R Z5764 u117 117),Z2228,Z2228⟩,(R u57 Z2946 57)⟩,⟨⟨(R Z701 u94 94),Z4441,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1584,Z5310,Z1584,Z1584⟩,⟨(R u126 Z2384 126),Z6852,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3390,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z707 7),Z4457,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1606,(R (R Z5340 u36 36) u100 100),Z1606,Z1606⟩,⟨(R u126 Z2393 126),Z6880,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3663,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u65 Z854 65),(R Z4712 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1899,(R Z5469 u117 117),Z1899,Z1899⟩,⟨(R u114 Z2598 114),Z7163,(R u114 Z2598 114),(R u114 Z2598 114)⟩⟩,⟨⟨(R u71 Z369 71),Z3863,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1124 u94 94),(R Z4879 u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2058,(R (R Z5660 u36 36) u100 100),Z2058,Z2058⟩,⟨(R u62 Z2780 62),Z7852,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z547,Z4201,Z547,Z547⟩,⟨(R u28 Z1299 28),Z5209,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2235,Z5771,Z2235,Z2235⟩,(R u121 Z2957 121)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3458,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z746 71),(R (R Z4488 u36 36) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1663 1),(R (R Z5360 u36 36) u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2428,Z6899,Z2428,Z2428⟩⟩,⟨⟨Z295,Z3719,Z295,Z295⟩,⟨(R Z941 u20 20),Z4784,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1950 u46 46),(R Z5499 u117 117),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2632,Z7287,Z2632,Z2632⟩⟩,⟨⟨Z436,Z3886,Z436,Z436⟩,⟨(R u71 Z1161 71),Z4937,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2095 57),(R (R (R Z5683 u36 36) u100 100) u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u63 Z2836 63)⟩,⟨⟨Z574,Z4262,Z574,Z574⟩,⟨Z1381,Z5244,Z1381,Z1381⟩,⟨Z2258,Z5808,Z2258,Z2258⟩,(R u57 Z3032 57)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3531,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z790,(R Z4539 u117 117),Z790,Z790⟩,⟨Z1743,Z5394,Z1743,Z1743⟩,⟨Z2463,Z6987,Z2463,Z2463⟩⟩,⟨⟨(R u71 Z319 71),Z3762,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1003 84),Z4811,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1977,Z5603,Z1977,Z1977⟩,⟨Z2660,Z7465,Z2660,Z2660⟩⟩,⟨⟨Z484,(R (R Z4004 u36 36) u100 100),Z484,Z484⟩,⟨(R Z1207 u20 20),(R (R Z4992 u36 36) u100 100),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2161 u46 46),Z5714,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z2884⟩,⟨⟨(R Z620 u29 29),Z4302,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u28 Z1406 28),(R Z5264 u117 117),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R Z2292 u100 100),Z5845,(R Z2292 u100 100),(R Z2292 u100 100)⟩,(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3609,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z809,Z4596,Z809,Z809⟩,⟨Z1803,(R (R Z5445 u36 36) u100 100),Z1803,Z1803⟩,⟨Z2498,Z7069,Z2498,Z2498⟩⟩,⟨⟨(R u7 Z336 7),Z3824,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u93 Z1054 93),(R (R (R Z4845 u36 36) u100 100) u117 117),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u71 Z2018 71),Z5627,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u84 Z2701 84),Z7726,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z518,Z4062,Z518,Z518⟩,⟨Z1228,(R Z5032 u117 117),Z1228,Z1228⟩,⟨Z2207,Z5744,Z2207,Z2207⟩,Z2923⟩,⟨⟨(R Z676 u46 46),Z4362,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u62 Z1516 62),(R Z5288 u117 117),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2334,Z6757,Z2334,Z2334⟩,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3427,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z716 7),(R (R Z4472 u36 36) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1614,Z5345,Z1614,Z1614⟩,⟨(R u63 Z2404 63),Z6886,(R u63 Z2404 63),(R u63 Z2404 63)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3675,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z886 u20 20) u50 50),Z4734,(R (R Z886 u20 20) u50 50),(R (R Z886 u20 20) u50 50)⟩,⟨(R Z1920 u117 117),Z5474,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R u114 Z2607 114) u122 122),Z7169,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩⟩,⟨⟨(R u1 Z389 1),Z3874,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1129,Z4887,Z1129,Z1129⟩,⟨Z2071,(R (R Z5667 u36 36) u100 100),Z2071,Z2071⟩,(R u62 Z2792 62)⟩,⟨⟨Z553,Z4214,Z553,Z553⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z5214,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2239,Z5781,Z2239,Z2239⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3473,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z754,(R (R (R Z4499 u36 36) u100 100) u117 117),Z754,Z754⟩,⟨(R u65 Z1689 65),(R Z5369 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2434,Z6920,Z2434,Z2434⟩⟩,⟨⟨(R u7 Z302 7),Z3733,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z947 84),Z4790,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1956,(R (R Z5587 u36 36) u100 100),Z1956,Z1956⟩,⟨Z2643,Z7295,Z2643,Z2643⟩⟩,⟨⟨Z456,Z3982,Z456,Z456⟩,⟨(R u71 Z1169 71),(R Z4948 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2115 121),(R (R (R Z5689 u36 36) u100 100) u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u63 Z2842 63)⟩,⟨⟨Z581,(R (R Z4267 u36 36) u100 100),Z581,Z581⟩,⟨Z1387,(R (R Z5249 u36 36) u100 100),Z1387,Z1387⟩,⟨Z2269,Z5814,Z2269,Z2269⟩,(R u121 Z3047 121)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3547,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z796,Z4544,Z796,Z796⟩,⟨Z1756,Z5400,Z1756,Z1756⟩,⟨(R (R Z2478 u46 46) u64 64),Z7031,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),Z3789,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1012 84),Z4829,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u7 Z1987 7),Z5609,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2664,Z7551,Z2664,Z2664⟩⟩,⟨⟨Z488,Z4021,Z488,Z488⟩,⟨(R u84 Z1213 84),(R (R (R Z4998 u36 36) u100 100) u117 117),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2183 u122 122),(R Z5721 u117 117),(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z2897⟩,⟨⟨(R u93 Z631 93),Z4318,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u28 (R Z1415 u20 20) 28),Z5270,(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,⟨Z2310,(R Z5863 u117 117),Z2310,Z2310⟩,(R u62 Z3192 62)⟩⟩,⟨⟨⟨Z141,Z3615,Z141,Z141⟩,⟨(R u1 Z817 1),Z4637,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1814 u100 100),(R (R (R Z5450 u36 36) u100 100) u117 117),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2505 u128 128),Z7076,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u7 Z341 7),Z3829,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1077,Z4850,Z1077,Z1077⟩,⟨(R u71 Z2023 71),(R Z5634 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u84 Z2710 84),Z7809,(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨Z525,Z4082,Z525,Z525⟩,⟨(R u121 Z1265 121),(R Z5051 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2217,Z5753,Z2217,Z2217⟩,(R Z2929 u128 128)⟩,⟨⟨Z680,(R (R Z4422 u36 36) u100 100),Z680,Z680⟩,⟨Z1553,(R Z5294 u117 117),Z1553,Z1553⟩,⟨(R Z2344 u125 125),Z6788,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3443,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z723 7),(R (R Z4478 u36 36) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1630 u64 64),Z5350,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2408,Z6890,Z2408,Z2408⟩⟩,⟨⟨Z287,Z3691,Z287,Z287⟩,⟨(R u114 (R u84 Z894 84) 114),Z4749,(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,⟨Z1924,Z5481,Z1924,Z1924⟩,⟨(R (R u114 Z2612 114) u122 122),Z7198,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩⟩,⟨⟨(R u65 Z418 65),Z3878,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1139 7),(R Z4899 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2078 u100 100),(R (R Z5672 u36 36) u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R u126 (R u114 Z2815 114) 126)⟩,⟨⟨(R u28 Z558 28),Z4228,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1341,Z5220,Z1341,Z1341⟩,⟨Z2243,Z5791,Z2243,Z2243⟩,Z3018⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3500,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z771,(R (R Z4503 u36 36) u100 100),Z771,Z771⟩,⟨(R u65 Z1698 65),Z5379,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2449,Z6933,Z2449,Z2449⟩⟩,⟨⟨(R u7 Z309 7),Z3739,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z954,Z4796,Z954,Z954⟩,⟨Z1963,(R (R Z5591 u36 36) u100 100),Z1963,Z1963⟩,⟨Z2649,Z7303,Z2649,Z2649⟩⟩,⟨⟨Z470,Z3988,Z470,Z470⟩,⟨(R u71 Z1175 71),(R Z4962 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2123 121),(R (R Z5699 u36 36) u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z2858⟩,⟨⟨Z590,Z4278,Z590,Z590⟩,⟨(R Z1391 u92 92),(R (R (R Z5254 u36 36) u100 100) u117 117),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2275,(R Z5828 u117 117),Z2275,Z2275⟩,(R u121 Z3060 121)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3566,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z800,Z4562,Z800,Z800⟩,⟨Z1765,Z5415,Z1765,Z1765⟩,⟨Z2482,Z7050,Z2482,Z2482⟩⟩,⟨⟨(R u71 Z328 71),Z3800,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1019 84),(R Z4834 u117 117),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u7 Z1995 7),Z5614,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z2689 u20 20) u36 36) u50 50),Z7615,(R (R (R Z2689 u20 20) u36 36) u50 50),(R (R (R Z2689 u20 20) u36 36) u50 50)⟩⟩,⟨⟨Z492,Z4032,Z492,Z492⟩,⟨(R u84 Z1220 84),(R Z5017 u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2188 u122 122),(R Z5728 u117 117),(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R Z2904 u64 64)⟩,⟨⟨(R u93 Z644 93),Z4330,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u93 Z1487 93),Z5275,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6029,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,(R u63 Z3228 63)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3635,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u1 Z827 1),Z4656,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1871,Z5457,Z1871,Z1871⟩,⟨(R u121 (R u114 Z2535 114) 121),Z7081,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩⟩,⟨⟨(R u71 Z361 71),Z3837,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1100,(R Z4855 u117 117),Z1100,Z1100⟩,⟨Z2038,Z5644,Z2038,Z2038⟩,⟨Z2735,Z7830,Z2735,Z2735⟩⟩,⟨⟨Z535,Z4092,Z535,Z535⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z5196 u36 36) u100 100),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2223,Z5759,Z2223,Z2223⟩,(R u57 Z2939 57)⟩,⟨⟨Z689,Z4434,Z689,Z689⟩,⟨(R u93 Z1580 93),Z5304,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u126 Z2377 126),Z6812,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3355⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3451,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z739 71),(R (R Z4484 u36 36) u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R Z5355 u36 36) u100 100),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R u63 Z2417 63),Z6895,(R u63 Z2417 63),(R u63 Z2417 63)⟩⟩,⟨⟨Z291,Z3710,Z291,Z291⟩,⟨Z917,Z4776,Z917,Z917⟩,⟨Z1937,Z5486,Z1937,Z1937⟩,⟨Z2620,Z7237,Z2620,Z2620⟩⟩,⟨⟨(R u65 Z427 65),Z3882,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1146 7),(R (R Z4925 u36 36) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2082 u100 100),(R (R Z5677 u36 36) u100 100),(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z2826⟩,⟨⟨Z564,Z4244,Z564,Z564⟩,⟨(R u28 Z1349 28),Z5239,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2249,Z5797,Z2249,Z2249⟩,(R u57 Z3022 57)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3506,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z780,Z4520,Z780,Z780⟩,⟨(R u65 Z1704 65),Z5385,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2453 u127 127),Z6940,(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨(R u7 Z315 7),Z3756,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z997 84),Z4803,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1973,(R (R Z5596 u36 36) u100 100),Z1973,Z1973⟩,⟨Z2656,Z7440,Z2656,Z2656⟩⟩,⟨⟨Z478,Z3998,Z478,Z478⟩,⟨Z1198,Z4986,Z1198,Z1198⟩,⟨Z2136,(R (R Z5705 u36 36) u100 100),Z2136,Z2136⟩,(R (R Z2875 u117 117) u127 127)⟩,⟨⟨(R Z596 u92 92),Z4288,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u28 Z1398 28),Z5259,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2284,(R Z5833 u117 117),Z2284,Z2284⟩,(R u28 Z3091 28)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3583,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z805,Z4580,Z805,Z805⟩,⟨(R Z1788 u36 36),Z5440,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2489,Z7059,Z2489,Z2489⟩⟩,⟨⟨(R u71 Z332 71),Z3806,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1023,(R (R Z4840 u36 36) u100 100),Z1023,Z1023⟩,⟨(R u71 Z2010 71),Z5620,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u114 Z2693 114),Z7631,(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨Z503,Z4044,Z503,Z503⟩,⟨Z1224,Z5022,Z1224,Z1224⟩,⟨Z2198,(R Z5734 u117 117),Z2198,Z2198⟩,Z2911⟩,⟨⟨Z654,Z4342,Z654,Z654⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5282,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2325,Z6733,Z2325,Z2325⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3647,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u65 Z847 65),Z4702,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1885,Z5462,Z1885,Z1885⟩,⟨(R u121 Z2548 121),Z7154,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z365 71),Z3859,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1105,Z4866,Z1105,Z1105⟩,⟨(R Z2052 u36 36),(R (R Z5655 u36 36) u100 100),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R Z2744 u61 61),Z7843,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z543,(R Z4106 u117 117),Z543,Z543⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5203,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2230,Z5765,Z2230,Z2230⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z702 u94 94),Z4442,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1585,(R (R Z5315 u36 36) u100 100),Z1585,Z1585⟩,⟨(R u126 Z2386 126),Z6866,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3422,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z710 7),Z4460,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u28 Z1607 28),Z5341,(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨(R u126 Z2394 126),Z6881,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3665,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u65 Z856 65),(R Z4713 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1902,Z5470,Z1902,Z1902⟩,⟨(R u114 Z2599 114),Z7164,(R u114 Z2599 114),(R u114 Z2599 114)⟩⟩,⟨⟨(R u71 Z370 71),Z3866,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1126 u94 94),Z4880,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2059,(R (R Z5661 u36 36) u100 100),Z2059,Z2059⟩,(R u62 Z2781 62)⟩,⟨⟨(R u28 Z549 28),(R (R Z4207 u36 36) u100 100),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u28 Z1300 28),(R (R Z5210 u36 36) u100 100),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2236,Z5772,Z2236,Z2236⟩,(R u121 Z2961 121)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3469,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z748 71),(R (R Z4494 u36 36) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1666 1),(R (R Z5361 u36 36) u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2429,Z6900,Z2429,Z2429⟩⟩,⟨⟨Z296,Z3722,Z296,Z296⟩,⟨(R Z942 u20 20),(R (R Z4787 u36 36) u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1951,Z5501,Z1951,Z1951⟩,⟨Z2634,Z7289,Z2634,Z2634⟩⟩,⟨⟨Z440,(R (R Z3927 u36 36) u100 100),Z440,Z440⟩,⟨(R u71 Z1163 71),Z4939,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2099 57),(R (R Z5684 u36 36) u100 100),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z2837⟩,⟨⟨Z576,Z4264,Z576,Z576⟩,⟨Z1384,Z5245,Z1384,Z1384⟩,⟨Z2261,Z5809,Z2261,Z2261⟩,(R u57 Z3033 57)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3534,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z791,(R Z4540 u117 117),Z791,Z791⟩,⟨(R u114 Z1744 114),Z5395,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2472,Z6988,Z2472,Z2472⟩⟩,⟨⟨(R u71 Z320 71),Z3763,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1006 84),(R (R Z4826 u36 36) u100 100),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u7 Z1981 7),(R Z5604 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2661,Z7483,Z2661,Z2661⟩⟩,⟨⟨Z485,Z4010,Z485,Z485⟩,⟨(R Z1208 u20 20),(R (R Z4993 u36 36) u100 100),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R Z2162 u46 46),Z5715,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z2885⟩,⟨⟨(R Z625 u29 29),Z4304,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u28 Z1407 28),Z5265,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R Z2293 u100 100),(R Z5847 u117 117),(R Z2293 u100 100),(R Z2293 u100 100)⟩,(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3610,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z810,Z4602,Z810,Z810⟩,⟨Z1805,(R (R Z5446 u36 36) u100 100),Z1805,Z1805⟩,⟨(R Z2501 u128 128),Z7070,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R u7 Z337 7),Z3825,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u93 Z1060 93),(R (R Z4846 u36 36) u100 100),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u71 Z2019 71),(R Z5628 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u114 Z2703 114),Z7727,(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨Z519,Z4072,Z519,Z519⟩,⟨Z1232,(R Z5038 u117 117),Z1232,Z1232⟩,⟨Z2209,(R Z5747 u117 117),Z2209,Z2209⟩,(R Z2925 u128 128)⟩,⟨⟨(R Z677 u46 46),Z4363,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u62 Z1518 62),Z5289,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2336,Z6759,Z2336,Z2336⟩,Z3326⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3428,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z719 7),(R (R Z4474 u36 36) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u28 Z1617 28),Z5347,(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨Z2405,Z6887,Z2405,Z2405⟩⟩,⟨⟨Z247,Z3677,Z247,Z247⟩,⟨(R (R Z887 u20 20) u50 50),Z4735,(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨(R Z1921 u117 117),Z5476,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R u114 Z2608 114) u122 122),Z7172,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩⟩,⟨⟨(R u1 Z398 1),Z3875,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1132 7),(R Z4894 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2072,(R (R (R Z5668 u36 36) u100 100) u117 117),Z2072,Z2072⟩,(R u126 (R u114 Z2809 114) 126)⟩,⟨⟨(R u28 Z554 28),Z4216,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5215,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2240,(R Z5783 u117 117),Z2240,Z2240⟩,(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3475,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z758,(R (R (R Z4500 u36 36) u100 100) u117 117),Z758,Z758⟩,⟨(R u65 Z1692 65),Z5370,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2438,Z6923,Z2438,Z2438⟩⟩,⟨⟨(R u7 Z304 7),Z3735,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z948 84),Z4791,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1957,(R (R Z5588 u36 36) u100 100),Z1957,Z1957⟩,⟨Z2645,Z7296,Z2645,Z2645⟩⟩,⟨⟨Z459,Z3985,Z459,Z459⟩,⟨(R u71 Z1171 71),Z4949,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2117 121),(R (R Z5690 u36 36) u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u63 Z2843 63)⟩,⟨⟨Z583,(R (R Z4268 u36 36) u100 100),Z583,Z583⟩,⟨(R Z1388 u92 92),(R (R Z5250 u36 36) u100 100),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2271,Z5818,Z2271,Z2271⟩,(R u121 Z3048 121)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3548,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z797,Z4548,Z797,Z797⟩,⟨(R u114 Z1757 114),Z5401,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R Z2479 u64 64),Z7038,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u71 Z325 71),Z3793,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1015 84),Z4830,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u7 Z1990 7),Z5610,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2665,Z7560,Z2665,Z2665⟩⟩,⟨⟨Z489,Z4022,Z489,Z489⟩,⟨(R u84 Z1215 84),(R (R Z4999 u36 36) u100 100),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2185 u122 122),Z5722,(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R Z2899 u64 64)⟩,⟨⟨Z632,(R (R Z4322 u36 36) u100 100),Z632,Z632⟩,⟨(R u28 (R Z1419 u20 20) 28),Z5272,(R u28 (R Z1419 u20 20) 28),(R u28 (R Z1419 u20 20) 28)⟩,⟨Z2313,(R Z5864 u117 117),Z2313,Z2313⟩,(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3619,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u1 Z819 1),Z4639,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1815 u100 100),(R (R Z5451 u36 36) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2506 u128 128),Z7077,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u7 Z342 7),Z3830,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1079,Z4851,Z1079,Z1079⟩,⟨Z2024,Z5635,Z2024,Z2024⟩,⟨Z2720,Z7812,Z2720,Z2720⟩⟩,⟨⟨Z526,Z4084,Z526,Z526⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z5052 u117 117),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2220,Z5754,Z2220,Z2220⟩,(R Z2930 u128 128)⟩,⟨⟨Z682,(R (R Z4423 u36 36) u100 100),Z682,Z682⟩,⟨(R u63 Z1560 63),Z5295,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2345 u125 125),Z6789,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3445,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z725 7),(R (R Z4479 u36 36) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1640,(R (R Z5352 u36 36) u100 100),Z1640,Z1640⟩,⟨(R u63 Z2409 63),Z6892,(R u63 Z2409 63),(R u63 Z2409 63)⟩⟩,⟨⟨Z288,Z3696,Z288,Z288⟩,⟨(R u114 (R u84 Z903 84) 114),Z4768,(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,⟨Z1925,Z5483,Z1925,Z1925⟩,⟨Z2613,Z7201,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z421 65),Z3879,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1141 7),Z4901,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2079 u100 100),(R (R Z5673 u36 36) u100 100),(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R u126 (R u114 Z2816 114) 126)⟩,⟨⟨(R u28 Z560 28),(R Z4240 u117 117),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u28 Z1342 28),(R (R Z5235 u36 36) u100 100),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2245,(R Z5792 u117 117),Z2245,Z2245⟩,(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3501,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z774,(R (R Z4504 u36 36) u100 100),Z774,Z774⟩,⟨(R u65 Z1700 65),Z5380,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2450 u127 127),Z6934,(R Z2450 u127 127),(R Z2450 u127 127)⟩⟩,⟨⟨(R u7 Z310 7),Z3750,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z958,Z4797,Z958,Z958⟩,⟨Z1968,(R (R Z5593 u36 36) u100 100),Z1968,Z1968⟩,⟨Z2651,Z7306,Z2651,Z2651⟩⟩,⟨⟨Z473,Z3990,Z473,Z473⟩,⟨Z1177,Z4963,Z1177,Z1177⟩,⟨(R u121 Z2125 121),(R (R Z5700 u36 36) u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R Z2872 u117 117) u127 127)⟩,⟨⟨(R Z593 u92 92),Z4280,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R Z1392 u92 92),(R (R Z5255 u36 36) u100 100),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2278,Z5829,Z2278,Z2278⟩,Z3071⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3570,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z801,Z4564,Z801,Z801⟩,⟨Z1779,(R (R Z5431 u36 36) u100 100),Z1779,Z1779⟩,⟨Z2484,Z7052,Z2484,Z2484⟩⟩,⟨⟨(R u71 Z329 71),Z3801,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R u84 Z1020 84) u92 92),Z4835,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u7 Z1996 7),Z5615,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z2690 u20 20) u36 36) u50 50),Z7624,(R (R (R Z2690 u20 20) u36 36) u50 50),(R (R (R Z2690 u20 20) u36 36) u50 50)⟩⟩,⟨⟨Z493,(R Z4033 u117 117),Z493,Z493⟩,⟨(R u84 Z1221 84),Z5018,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2189,Z5729,Z2189,Z2189⟩,Z2905⟩,⟨⟨Z647,Z4334,Z647,Z647⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5277,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6685,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,(R u63 Z3231 63)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3642,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u65 Z840 65),Z4664,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1873,Z5459,Z1873,Z1873⟩,⟨(R u121 (R u114 Z2541 114) 121),Z7094,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩⟩,⟨⟨(R u71 Z362 71),Z3840,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1101,Z4857,Z1101,Z1101⟩,⟨Z2044,(R Z5647 u117 117),Z2044,Z2044⟩,⟨(R Z2740 u61 61),Z7831,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨Z538,Z4096,Z538,Z538⟩,⟨(R u121 Z1276 121),Z5197,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2224,Z5761,Z2224,Z2224⟩,(R u57 Z2940 57)⟩,⟨⟨Z691,Z4438,Z691,Z691⟩,⟨(R u93 Z1581 93),(R Z5307 u117 117),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u126 Z2380 126),Z6815,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3452,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z740 71),(R (R Z4485 u36 36) u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5356 u36 36) u100 100),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u63 Z2418 63),Z6896,(R u63 Z2418 63),(R u63 Z2418 63)⟩⟩,⟨⟨Z292,Z3713,Z292,Z292⟩,⟨Z935,Z4777,Z935,Z935⟩,⟨(R Z1945 u46 46),(R Z5490 u117 117),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2621,Z7262,Z2621,Z2621⟩⟩,⟨⟨(R u65 Z428 65),Z3883,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1148 7),Z4928,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,(R (R Z5678 u36 36) u100 100),Z2083,Z2083⟩,(R u63 Z2827 63)⟩,⟨⟨(R u28 Z565 28),Z4248,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1358,Z5240,Z1358,Z1358⟩,⟨Z2252,(R Z5798 u117 117),Z2252,Z2252⟩,(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3517,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z782,Z4524,Z782,Z782⟩,⟨Z1706,(R Z5386 u117 117),Z1706,Z1706⟩,⟨Z2454,Z6942,Z2454,Z2454⟩⟩,⟨⟨(R u7 Z316 7),Z3758,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z999 84),Z4805,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1974,Z5598,Z1974,Z1974⟩,⟨Z2657,Z7457,Z2657,Z2657⟩⟩,⟨⟨Z479,Z3999,Z479,Z479⟩,⟨(R Z1203 u20 20),(R Z4987 u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2151,Z5710,Z2151,Z2151⟩,(R Z2876 u127 127)⟩,⟨⟨(R Z597 u92 92),Z4294,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u28 Z1400 28),Z5260,(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨Z2287,Z5835,Z2287,Z2287⟩,(R Z3092 u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3585,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z806,Z4582,Z806,Z806⟩,⟨(R Z1789 u36 36),Z5441,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2491,Z7062,Z2491,Z2491⟩⟩,⟨⟨(R u71 Z333 71),Z3809,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1044 u29 29),(R (R Z4841 u36 36) u100 100),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u71 Z2012 71),(R Z5621 u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u114 Z2694 114),Z7639,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨Z514,Z4056,Z514,Z514⟩,⟨(R u84 Z1225 84),(R Z5025 u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2200,Z5735,Z2200,Z2200⟩,Z2914⟩,⟨⟨Z657,Z4350,Z657,Z657⟩,⟨(R (R u93 Z1499 93) u125 125),Z5283,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2326,Z6736,Z2326,Z2326⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3649,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z849 65),Z4704,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1893,Z5465,Z1893,Z1893⟩,⟨(R u114 Z2589 114),Z7155,(R u114 Z2589 114),(R u114 Z2589 114)⟩⟩,⟨⟨(R u71 Z366 71),Z3860,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1114,Z4873,Z1114,Z1114⟩,⟨(R Z2053 u36 36),(R (R Z5656 u36 36) u100 100),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R Z2745 u61 61),Z7845,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z544,Z4112,Z544,Z544⟩,⟨Z1288,(R Z5204 u117 117),Z1288,Z1288⟩,⟨Z2232,Z5766,Z2232,Z2232⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R Z703 u94 94),Z4443,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u93 Z1590 93),Z5317,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u126 Z2388 126),Z6868,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3424,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z713 7),Z4464,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u28 Z1611 28),Z5342,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2401,Z6884,Z2401,Z2401⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3670,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z859,(R Z4716 u117 117),Z859,Z859⟩,⟨Z1908,Z5471,Z1908,Z1908⟩,⟨(R u114 Z2602 114),Z7166,(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨Z386,Z3868,Z386,Z386⟩,⟨(R Z1127 u94 94),(R Z4885 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2064,(R (R Z5663 u36 36) u100 100),Z2064,Z2064⟩,(R u62 Z2786 62)⟩,⟨⟨Z551,(R (R Z4208 u36 36) u100 100),Z551,Z551⟩,⟨(R u28 Z1302 28),Z5211,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2237,(R Z5779 u117 117),Z2237,Z2237⟩,(R u121 Z2962 121)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3471,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z749 71),(R (R Z4495 u36 36) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1672 1),Z5364,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2431,Z6916,Z2431,Z2431⟩⟩,⟨⟨Z297,Z3729,Z297,Z297⟩,⟨Z943,Z4788,Z943,Z943⟩,⟨Z1953,(R Z5503 u117 117),Z1953,Z1953⟩,⟨Z2635,Z7290,Z2635,Z2635⟩⟩,⟨⟨Z452,Z3974,Z452,Z452⟩,⟨(R u71 Z1165 71),(R (R Z4940 u36 36) u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2102 57),(R (R Z5685 u36 36) u100 100),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u63 Z2839 63)⟩,⟨⟨Z577,(R (R Z4265 u36 36) u100 100),Z577,Z577⟩,⟨Z1385,(R (R Z5247 u36 36) u100 100),Z1385,Z1385⟩,⟨(R Z2264 u36 36),(R Z5811 u117 117),(R Z2264 u36 36),(R Z2264 u36 36)⟩,(R u57 Z3034 57)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3545,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z794,Z4541,Z794,Z794⟩,⟨(R u114 Z1746 114),Z5398,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7023,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),Z3764,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1008 84),Z4827,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1984 7),Z5605,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2662,Z7508,Z2662,Z2662⟩⟩,⟨⟨Z486,Z4014,Z486,Z486⟩,⟨(R u84 Z1209 84),(R (R Z4995 u36 36) u100 100),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2164,Z5717,Z2164,Z2164⟩,Z2888⟩,⟨⟨(R u93 Z628 93),Z4306,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u28 Z1410 28),Z5266,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R Z2294 u100 100),(R Z5848 u117 117),(R Z2294 u100 100),(R Z2294 u100 100)⟩,(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3611,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z811,Z4612,Z811,Z811⟩,⟨Z1808,(R (R Z5447 u36 36) u100 100),Z1808,Z1808⟩,⟨(R Z2503 u128 128),Z7071,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u7 Z339 7),Z3826,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1072 u117 117),(R (R Z4847 u36 36) u100 100),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2021 71),Z5629,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u114 (R u84 Z2705 84) 114),Z7729,(R u114 (R u84 Z2705 84) 114),(R u114 (R u84 Z2705 84) 114)⟩⟩,⟨⟨Z522,(R (R Z4074 u36 36) u100 100),Z522,Z522⟩,⟨Z1235,(R Z5047 u117 117),Z1235,Z1235⟩,⟨Z2210,(R Z5748 u117 117),Z2210,Z2210⟩,(R Z2926 u128 128)⟩,⟨⟨(R Z678 u46 46),Z4364,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u62 Z1519 62),Z5290,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2339,Z6760,Z2339,Z2339⟩,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3430,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z720 7),(R (R Z4476 u36 36) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u28 Z1618 28),(R Z5348 u117 117),(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨Z2406,Z6888,Z2406,Z2406⟩⟩,⟨⟨Z263,Z3689,Z263,Z263⟩,⟨(R (R Z888 u20 20) u50 50),Z4738,(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨(R Z1922 u117 117),(R Z5477 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R u114 Z2610 114) u122 122),Z7187,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩⟩,⟨⟨(R u1 Z401 1),Z3876,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u7 Z1135 7),Z4896,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2076,(R (R Z5669 u36 36) u100 100),Z2076,Z2076⟩,(R u126 Z2812 126)⟩,⟨⟨Z555,Z4220,Z555,Z555⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5218 u117 117),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2241,(R Z5784 u117 117),Z2241,Z2241⟩,(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3489,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z762,(R (R Z4501 u36 36) u100 100),Z762,Z762⟩,⟨(R u65 Z1694 65),Z5371,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2440,Z6926,Z2440,Z2440⟩⟩,⟨⟨(R u7 Z305 7),Z3737,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z950 84),Z4792,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1961,(R (R Z5589 u36 36) u100 100),Z1961,Z1961⟩,⟨Z2646,Z7298,Z2646,Z2646⟩⟩,⟨⟨Z467,Z3986,Z467,Z467⟩,⟨(R u71 Z1172 71),Z4950,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2119 121),(R (R Z5691 u36 36) u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z2848⟩,⟨⟨Z585,Z4274,Z585,Z585⟩,⟨(R Z1389 u92 92),(R (R Z5251 u36 36) u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2272,(R Z5819 u117 117),Z2272,Z2272⟩,(R u121 Z3058 121)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3550,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z798,Z4554,Z798,Z798⟩,⟨(R u114 Z1758 114),Z5409,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7041,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),Z3795,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R u84 Z1017 84) u92 92),Z4831,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u7 Z1992 7),Z5612,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2666,Z7563,Z2666,Z2666⟩⟩,⟨⟨Z490,Z4023,Z490,Z490⟩,⟨Z1217,(R (R Z5000 u36 36) u100 100),Z1217,Z1217⟩,⟨(R Z2186 u122 122),Z5725,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R Z2900 u64 64)⟩,⟨⟨(R u93 Z635 93),(R (R Z4323 u36 36) u100 100),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u93 Z1484 93),(R Z5273 u117 117),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5866,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,(R u126 Z3207 126)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3620,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u1 Z823 1),Z4642,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1816 u100 100),(R (R Z5452 u36 36) u100 100),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2507,Z7078,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z343 7),Z3833,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1082,Z4852,Z1082,Z1082⟩,⟨Z2030,Z5636,Z2030,Z2030⟩,⟨Z2729,Z7824,Z2729,Z2729⟩⟩,⟨⟨Z529,Z4086,Z529,Z529⟩,⟨(R u121 Z1270 121),Z5054,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2221,(R Z5757 u117 117),Z2221,Z2221⟩,(R u57 Z2935 57)⟩,⟨⟨Z683,(R (R Z4424 u36 36) u100 100),Z683,Z683⟩,⟨(R u63 Z1563 63),Z5296,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R Z2346 u125 125),Z6806,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3446,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z733 71),(R (R Z4481 u36 36) u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1653 u92 92) u94 94),(R (R Z5353 u36 36) u100 100),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R u63 Z2411 63),Z6893,(R u63 Z2411 63),(R u63 Z2411 63)⟩⟩,⟨⟨Z289,Z3707,Z289,Z289⟩,⟨(R u114 (R u84 Z905 84) 114),(R (R Z4772 u36 36) u100 100),(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,⟨Z1928,(R Z5484 u117 117),Z1928,Z1928⟩,⟨Z2616,Z7214,Z2616,Z2616⟩⟩,⟨⟨(R u65 Z422 65),Z3880,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1143 7),Z4921,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2080,(R (R Z5675 u36 36) u100 100),Z2080,Z2080⟩,(R u126 Z2818 126)⟩,⟨⟨(R u28 Z562 28),Z4242,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u28 Z1346 28),Z5236,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2246,Z5793,Z2246,Z2246⟩,(R u57 Z3020 57)⟩⟩,⟨⟨⟨Z35,Z3503,Z35,Z35⟩,⟨Z777,(R (R Z4506 u36 36) u100 100),Z777,Z777⟩,⟨(R u65 Z1701 65),Z5382,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2451 u127 127),Z6935,(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨(R u7 Z312 7),Z3753,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z961,Z4800,Z961,Z961⟩,⟨Z1971,(R (R (R Z5594 u36 36) u100 100) u117 117),Z1971,Z1971⟩,⟨Z2652,Z7392,Z2652,Z2652⟩⟩,⟨⟨Z476,Z3992,Z476,Z476⟩,⟨Z1182,Z4964,Z1182,Z1182⟩,⟨(R u121 Z2126 121),(R (R (R Z5702 u36 36) u100 100) u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R Z2873 u117 117) u127 127)⟩,⟨⟨Z594,Z4282,Z594,Z594⟩,⟨(R u28 Z1395 28),(R (R Z5256 u36 36) u100 100),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2280,Z5830,Z2280,Z2280⟩,(R u28 Z3080 28)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3581,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z802,Z4572,Z802,Z802⟩,⟨Z1782,Z5433,Z1782,Z1782⟩,⟨Z2485,Z7055,Z2485,Z2485⟩⟩,⟨⟨(R u71 Z330 71),Z3803,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R u84 Z1021 84) u92 92),(R (R Z4838 u36 36) u100 100),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R u7 Z1997 7),Z5617,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2691 u20 20) u36 36),Z7627,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨Z499,Z4038,Z499,Z499⟩,⟨Z1222,Z5019,Z1222,Z1222⟩,⟨Z2194,Z5730,Z2194,Z2194⟩,Z2908⟩,⟨⟨Z652,Z4338,Z652,Z652⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5278,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R Z2321 u61 61),Z6713,(R Z2321 u61 61),(R Z2321 u61 61)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3644,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u65 Z843 65),Z4666,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1874,(R Z5460 u117 117),Z1874,Z1874⟩,⟨(R u121 (R u114 Z2542 114) 121),Z7106,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩⟩,⟨⟨(R u71 Z363 71),Z3854,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1102,(R Z4864 u117 117),Z1102,Z1102⟩,⟨Z2045,Z5650,Z2045,Z2045⟩,⟨(R Z2741 u61 61),Z7834,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨Z540,Z4102,Z540,Z540⟩,⟨(R u121 Z1277 121),Z5199,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2226,Z5763,Z2226,Z2226⟩,(R u57 Z2945 57)⟩,⟨⟨(R Z699 u94 94),Z4440,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u93 Z1582 93),(R Z5308 u117 117),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u126 Z2382 126),Z6817,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3454,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z742 71),(R (R Z4486 u36 36) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R Z5358 u36 36) u100 100),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u63 Z2420 63),Z6897,(R u63 Z2420 63),(R u63 Z2420 63)⟩⟩,⟨⟨Z293,Z3715,Z293,Z293⟩,⟨(R Z938 u20 20),(R Z4780 u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1948 u46 46),Z5491,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2623,Z7275,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z430 65),Z3884,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1149 7),(R Z4933 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2086 57),(R (R Z5680 u36 36) u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u63 Z2830 63)⟩,⟨⟨(R u28 Z566 28),Z4254,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1378,Z5242,Z1378,Z1378⟩,⟨Z2254,Z5799,Z2254,Z2254⟩,(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3519,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z783,Z4526,Z783,Z783⟩,⟨Z1712,Z5387,Z1712,Z1712⟩,⟨Z2459,Z6955,Z2459,Z2459⟩⟩,⟨⟨(R u7 Z317 7),Z3759,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1000 84),Z4806,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1975,Z5600,Z1975,Z1975⟩,⟨Z2658,Z7463,Z2658,Z2658⟩⟩,⟨⟨Z481,Z4000,Z481,Z481⟩,⟨(R Z1204 u20 20),Z4988,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R Z2157 u46 46),Z5712,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R (R Z2877 u117 117) u127 127)⟩,⟨⟨(R Z598 u92 92),Z4296,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u28 Z1401 28),Z5261,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R Z2289 u100 100),(R Z5843 u117 117),(R Z2289 u100 100),(R Z2289 u100 100)⟩,(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3586,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z807,Z4590,Z807,Z807⟩,⟨(R Z1790 u36 36),(R (R Z5443 u36 36) u100 100),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2493,Z7064,Z2493,Z2493⟩⟩,⟨⟨Z334,Z3821,Z334,Z334⟩,⟨Z1046,(R (R Z4842 u36 36) u100 100),Z1046,Z1046⟩,⟨(R u71 Z2013 71),Z5622,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u114 (R u84 Z2696 84) 114),Z7679,(R u114 (R u84 Z2696 84) 114),(R u114 (R u84 Z2696 84) 114)⟩⟩,⟨⟨Z515,Z4058,Z515,Z515⟩,⟨(R u84 Z1226 84),Z5026,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2204,Z5736,Z2204,Z2204⟩,Z2916⟩,⟨⟨Z663,Z4358,Z663,Z663⟩,⟨(R u62 Z1513 62),Z5285,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2330,Z6744,Z2330,Z2330⟩,Z3318⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3651,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u65 Z851 65),(R Z4710 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1894,Z5466,Z1894,Z1894⟩,⟨(R u114 Z2592 114),Z7158,(R u114 Z2592 114),(R u114 Z2592 114)⟩⟩,⟨⟨(R u71 Z367 71),Z3861,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1118,Z4876,Z1118,Z1118⟩,⟨Z2054,(R (R Z5658 u36 36) u100 100),Z2054,Z2054⟩,⟨Z2772,Z7847,Z2772,Z2772⟩⟩,⟨⟨Z545,Z4116,Z545,Z545⟩,⟨(R u28 Z1290 28),Z5205,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2233,Z5769,Z2233,Z2233⟩,(R u121 Z2955 121)⟩,⟨⟨(R Z704 u94 94),Z4444,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u93 Z1591 93),Z5324,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u126 Z2390 126),Z6875,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3386⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41569 ok41569)
