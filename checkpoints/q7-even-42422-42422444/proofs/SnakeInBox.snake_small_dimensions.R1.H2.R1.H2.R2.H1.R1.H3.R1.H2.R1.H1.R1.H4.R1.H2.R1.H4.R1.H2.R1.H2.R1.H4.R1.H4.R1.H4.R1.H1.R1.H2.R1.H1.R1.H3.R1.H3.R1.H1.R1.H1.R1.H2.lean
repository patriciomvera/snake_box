import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s27408 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 702645111196188696) (lf 90117) (lf 90117)) (node (lf 15436529832) (lf 94565517000748) (lf 15436529832) (lf 15436529832)) (node (lf 114362968211596) (lf 983140) (lf 114362968211596) (lf 114362968211596)) (node (lf 3227907) (lf 1044957170347261988) (lf 3227907) (lf 3227907))) (node (node (lf 647199) (lf 83570937561112) (lf 647199) (lf 647199)) (node (lf 16040468655) (lf 837769592960401462) (lf 16040468655) (lf 16040468655)) (node (lf 118761551593620) (lf 972881982243979272) (lf 118761551593620) (lf 118761551593620)) (lf 3211577)) (node (node (lf 99516339658901) (lf 918820093944234012) (lf 99516339658901) (lf 99516339658901)) (node (lf 1405189058061467672) (lf 954875276826345544) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 7181475939) (lf 7674755338759085572108) (lf 7181475939) (lf 7181475939)) (lf 3408231)) (node (node (lf 86322065875085) (lf 918826690477129768) (lf 86322065875085) (lf 86322065875085)) (node (lf 117111747289283) (lf 963886876543598676) (lf 117111747289283) (lf 117111747289283)) (node (lf 62129856929895) (lf 909834881834975254) (lf 62129856929895) (lf 62129856929895)) (lf 837768496066019380))) (node (node (node (lf 1409392645) (lf 774702705502683160) (lf 1409392645) (lf 1409392645)) (node (lf 128104984289445) (lf 837768493180338228) (lf 128104984289445) (lf 128104984289445)) (node (lf 13893198023) (lf 127554355683364) (lf 13893198023) (lf 13893198023)) (node (lf 3244301) (lf 7674737344151785357360) (lf 3244301) (lf 3244301))) (node (node (lf 2214731789) (lf 756690505747988508) (lf 2214731789) (lf 2214731789)) (node (lf 11879702701) (lf 954863184077553718) (lf 11879702701) (lf 11879702701)) (node (lf 1108007568553951430) (lf 666609712141336588) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3227975)) (node (node (lf 84023517546408279781031942) (lf 119857237147676) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4094124077) (lf 14362001480) (lf 4094124077) (lf 4094124077)) (node (lf 13208400242012121219142) (lf 7674566191972782178324) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3359091)) (node (node (lf 6375596055) (lf 7527082324569524437036) (lf 6375596055) (lf 6375596055)) (node (lf 117661570228418) (lf 1035944470044786772) (lf 117661570228418) (lf 117661570228418)) (node (lf 1657386792527724592) (lf 972870988335497242) (lf 1657386792527724592) (lf 1657386792527724592)) (lf 981886982677020730))) (node (node (node (lf 92369178460297) (lf 837753100285984792) (lf 92369178460297) (lf 92369178460297)) (node (lf 1053944578930204810) (lf 8486421107193269551156) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 114912791199888) (lf 972858892499451912) (lf 114912791199888) (lf 114912791199888)) (node (lf 3293463) (lf 8781541996272953114686) (lf 3293463) (lf 3293463))) (node (node (lf 11879587985) (lf 7896017197248293535772) (lf 11879587985) (lf 11879587985)) (node (lf 12550856883) (lf 12214796342) (lf 12550856883) (lf 12550856883)) (node (lf 122060489244826) (lf 765688905285681164) (lf 122060489244826) (lf 122060489244826)) (lf 3457357)) (node (node (lf 118757524668552) (lf 10469900316) (lf 118757524668552) (lf 118757524668552)) (node (lf 105015911309471) (lf 8043735291414593568844) (lf 105015911309471) (lf 105015911309471)) (node (lf 16577781959) (lf 7674755343157132083220) (lf 16577781959) (lf 16577781959)) (lf 3441021)) (node (node (lf 10625756950164750401552) (lf 7822257251347178405932) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 99740291233317385788735498) (lf 126458199326806) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1859763) (lf 7674701306558673305632) (lf 1859763) (lf 1859763)) (lf 14228217940))) (node (node (node (lf 81000833945388945089052676) (lf 112160387203096) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390243469) (lf 98964100350004) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569923) (lf 1044919785072312328) (lf 14698569923) (lf 14698569923)) (node (lf 3162411) (lf 1044949476047454278) (lf 3162411) (lf 3162411))) (node (node (lf 29138736029715) (lf 837755299040804892) (lf 29138736029715) (lf 29138736029715)) (node (lf 1499191) (lf 981886979791339578) (lf 1499191) (lf 1499191)) (node (lf 122610245099727) (lf 972867688861040652) (lf 122610245099727) (lf 122610245099727)) (lf 3440987)) (node (node (lf 120409073901723) (lf 7527109343968265453608) (lf 120409073901723) (lf 120409073901723)) (node (lf 13624729795) (lf 13690994764) (lf 13624729795) (lf 13624729795)) (node (lf 130857656139978) (lf 1071944679626637334) (lf 130857656139978) (lf 130857656139978)) (lf 10201686040)) (node (node (lf 55528894341157) (lf 8043735273822407524396) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388921925) (lf 14630715482) (lf 44535388921925) (lf 44535388921925)) (node (lf 206716307161204) (lf 1071984265401319456) (lf 206716307161204) (lf 206716307161204)) (lf 819211)))) (node (node (node (node (lf 155659) (lf 85772107743256) (lf 155659) (lf 155659)) (node (lf 3288670245) (lf 126455380754476) (lf 3288670245) (lf 3288670245)) (node (lf 6376005711) (lf 128650914431082) (lf 6376005711) (lf 6376005711)) (node (lf 3318163) (lf 7305793452179133595690) (lf 3318163) (lf 3318163))) (node (node (lf 1302673) (lf 10201366552) (lf 1302673) (lf 1302673)) (node (lf 1564847) (lf 963870381587365942) (lf 1564847) (lf 1564847)) (node (lf 122610110882003) (lf 1044942874816839688) (lf 122610110882003) (lf 122610110882003)) (lf 3359035)) (node (node (lf 810733705035423890) (lf 954848889621086236) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 94905178124558541550665770) (lf 1053954470104891464) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15772475619) (lf 8781587004781436207116) (lf 15772475619) (lf 15772475619)) (lf 3441003)) (node (node (lf 87971467575436) (lf 954855486690852904) (lf 87971467575436) (lf 87971467575436)) (node (lf 14228750533) (lf 8634058127770183745620) (lf 14228750533) (lf 14228750533)) (node (lf 13503521126143398363182) (lf 118760543928342) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 98965375615028))) (node (node (node (lf 4630683653) (lf 94568200896536) (lf 4630683653) (lf 4630683653)) (node (lf 1400875) (lf 837768494790950964) (lf 1400875) (lf 1400875)) (node (lf 16040714439) (lf 127556637384774) (lf 16040714439) (lf 16040714439)) (node (lf 3211535) (lf 972891880533131312) (lf 3211535) (lf 3211535))) (node (node (lf 3288473609) (lf 6862963500321660567580) (lf 3288473609) (lf 3288473609)) (node (lf 11879686289) (lf 963870382527004726) (lf 11879686289) (lf 11879686289)) (node (lf 119311374647448) (lf 6272559594774731063308) (lf 119311374647448) (lf 119311374647448)) (lf 3408201)) (node (node (lf 18143619768329) (lf 85769423945756) (lf 18143619768329) (lf 18143619768329)) (node (lf 4094009373) (lf 7517012040) (lf 4094009373) (lf 4094009373)) (node (lf 128108608643271) (lf 8781388850795878055956) (lf 128108608643271) (lf 128108608643271)) (lf 3252619)) (node (node (lf 12819112095) (lf 6863008545114027376684) (lf 12819112095) (lf 12819112095)) (node (lf 1035945575865442498) (lf 128657088397396) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 974931) (lf 8781587012478017601562) (lf 974931) (lf 974931)) (lf 112159514787912))) (node (node (node (lf 1138699) (lf 954846689523990552) (lf 1138699) (lf 1138699)) (node (lf 33538393350187) (lf 954862083492184116) (lf 33538393350187) (lf 33538393350187)) (node (lf 5839167571) (lf 855758700152012808) (lf 5839167571) (lf 5839167571)) (node (lf 3244315) (lf 127557845893182) (lf 3244315) (lf 3244315))) (node (node (lf 1204243) (lf 8486313007608072929308) (lf 1204243) (lf 1204243)) (node (lf 3557187621) (lf 102262635036730) (lf 3557187621) (lf 3557187621)) (node (lf 6241869909) (lf 909804095509020684) (lf 6241869909) (lf 6241869909)) (lf 3244369)) (node (node (lf 32437673631771) (lf 7895981175048344272936) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564833) (lf 954875279242330188) (lf 1564833) (lf 1564833)) (node (lf 15638249640) (lf 999917874464931860) (lf 15638249640) (lf 15638249640)) (lf 3383707)) (node (node (lf 88521223381137) (lf 102266124582956) (lf 88521223381137) (lf 88521223381137)) (node (lf 120410282221763) (lf 14362214486) (lf 120410282221763) (lf 120410282221763)) (node (lf 958565) (lf 7674737335355692335136) (lf 958565) (lf 958565)) (lf 14362435670))) (node (node (node (lf 112710479126669) (lf 954846691403137048) (lf 112710479126669) (lf 112710479126669)) (node (lf 95119165653132) (lf 12080414772) (lf 95119165653132) (lf 95119165653132)) (node (lf 46734814781461) (lf 1044923083607244808) (lf 46734814781461) (lf 46734814781461)) (node (lf 3522861) (lf 1071984267951456326) (lf 3522861) (lf 3522861))) (node (node (lf 29139004497941) (lf 837755300651417628) (lf 29139004497941) (lf 29139004497941)) (node (lf 16577454263) (lf 102261293056058) (lf 16577454263) (lf 16577454263)) (node (lf 122610177982622) (lf 8781415867995595816972) (lf 122610177982622) (lf 122610177982622)) (lf 3375457)) (node (node (lf 8043618172539944263818) (lf 8633913988392851816488) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 15235375299) (lf 112158239916108) (lf 15235375299) (lf 15235375299)) (node (lf 1071985919098699946) (lf 792726996127137814) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 10469212171)) (node (node (lf 99517413531813) (lf 954857687056285740) (lf 99517413531813) (lf 99517413531813)) (node (lf 100344827939109294114947140) (lf 128650914381920) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1007725) (lf 972874287541518372) (lf 1007725) (lf 1007725)) (lf 128652189565034)))) (node (node (node (node (lf 1204363) (lf 7822176175558769311768) (lf 1204363) (lf 1204363)) (node (lf 1333091880732491784) (lf 11543642156) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 7449731147) (lf 666609718516678668) (lf 7449731147) (lf 7449731147)) (node (lf 3514795) (lf 127557845729322) (lf 3514795) (lf 3514795))) (node (node (lf 1433739) (lf 1053925883742339096) (lf 1433739) (lf 1433739)) (node (lf 62125695688749) (lf 918834385984782390) (lf 62125695688749) (lf 62125695688749)) (node (lf 135804250415303) (lf 1044946173351772168) (lf 135804250415303) (lf 135804250415303)) (lf 3162431)) (node (node (lf 954862087519273109) (lf 954848890963263516) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 105015911276715) (lf 981901273039798344) (lf 105015911276715) (lf 105015911276715)) (node (lf 55531981545509) (lf 1044957168736649228) (lf 55531981545509) (lf 55531981545509)) (lf 3285391)) (node (node (lf 2214846491) (lf 92366493712424) (lf 2214846491) (lf 2214846491)) (node (lf 98530627489893313900199942) (lf 1035944469373648980) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407344877774) (lf 118761215098902) (lf 131407344877774) (lf 131407344877774)) (lf 100064886849590))) (node (node (node (lf 1122313) (lf 98966247473176) (lf 1122313) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 1035926877187407924) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62127843418185) (lf 5460866824533992112136) (lf 62127843418185) (lf 62127843418185)) (node (lf 3326223) (lf 1071975470382039088) (lf 3326223) (lf 3326223))) (node (node (lf 5436219409) (lf 774704904525938716) (lf 5436219409) (lf 5436219409)) (node (lf 3691421747) (lf 119858981978166) (lf 3691421747) (lf 3691421747)) (node (lf 1794139) (lf 7305577262904345001996) (lf 1794139) (lf 1794139)) (lf 3195211)) (node (node (lf 1677893641) (lf 85769423978524) (lf 1677893641) (lf 1677893641)) (node (lf 1432179320012849182) (lf 126451354222664) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 16040927463) (lf 972874286467776532) (lf 16040927463) (lf 16040927463)) (lf 3449251)) (node (node (lf 14966841503) (lf 819749696624312364) (lf 14966841503) (lf 14966841503)) (node (lf 44535120437257) (lf 981902374564741206) (lf 44535120437257) (lf 44535120437257)) (node (lf 811091) (lf 8191093047033168429088) (lf 811091) (lf 811091)) (lf 9329115208))) (node (node (node (lf 614411) (lf 1035911484024619032) (lf 614411) (lf 614411)) (node (lf 33538393350181) (lf 116560312827956) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107586579) (lf 936823494652641288) (lf 6107586579) (lf 6107586579)) (node (lf 3522845) (lf 1044943978355015748) (lf 3522845) (lf 3522845))) (node (node (lf 3422740499) (lf 6863008536317934354460) (lf 3422740499) (lf 3422740499)) (node (lf 3557072917) (lf 8486421110491804434490) (lf 3557072917) (lf 3557072917)) (node (lf 6510321741) (lf 7674539165976971395084) (lf 6510321741) (lf 6510321741)) (lf 3473749)) (node (node (lf 85232590831888008332066826) (lf 94569274638376) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4765294659) (lf 117661435084876) (lf 4765294659) (lf 4765294659)) (node (lf 61030076604459) (lf 1071984264596013076) (lf 61030076604459) (lf 61030076604459)) (lf 819738704393715736)) (node (node (lf 725166411895472272) (lf 94565516771372) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 129206509461699) (lf 119854821277786) (lf 129206509461699) (lf 129206509461699)) (node (lf 8121147479) (lf 8781541979780278698016) (lf 8121147479) (lf 8121147479)) (lf 9329115232))) (node (node (node (lf 918820095555379338) (lf 8634040080386325397528) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 4228259887) (lf 98964100481076) (lf 4228259887) (lf 4228259887)) (node (lf 12544308438262509764628) (lf 6494019600652427411464) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 3260721) (lf 999917878491463760) (lf 3260721) (lf 3260721))) (node (node (lf 83417800140907063963435012) (lf 85768350007324) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8120623157) (lf 102262635266106) (lf 8120623157) (lf 8120623157)) (node (lf 53332689952801) (lf 972874285930905612) (lf 53332689952801) (lf 53332689952801)) (lf 3514795)) (node (node (lf 18143888236557) (lf 954855485617012776) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042021443) (lf 1035940072535146572) (lf 55531042021443) (lf 55531042021443)) (node (lf 7315742765) (lf 891809487940616214) (lf 7315742765) (lf 7315742765)) (lf 92367030124555)) (node (node (lf 12081004709) (lf 117659287601196) (lf 12081004709) (lf 12081004709)) (node (lf 114912724082885) (lf 983136) (lf 114912724082885) (lf 114912724082885)) (node (lf 893021) (lf 8191237164420267802660) (lf 893021) (lf 893021)) (lf 1138808)))) (node (node (node (node (lf 872488965) (lf 92369177608216) (lf 872488965) (lf 872488965)) (node (lf 11879653513) (lf 8043600170231632674868) (lf 11879653513) (lf 11879653513)) (node (lf 14027448523) (lf 118756651999244) (lf 14027448523) (lf 14027448523)) (node (lf 3293449) (lf 7305793455477668479024) (lf 3293449) (lf 3293449))) (node (node (lf 1695919) (lf 10201530392) (lf 1695919) (lf 1695919)) (node (lf 11216124826914795126824) (lf 8043735279319965663286) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 999917878962176198) (lf 999917873659625480) (lf 999917878962176198) (lf 999917878962176198)) (lf 3547567)) (node (node (lf 84022336846697872777953286) (lf 963856090218020892) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 104466155454618) (lf 116556286296136) (lf 104466155454618) (lf 104466155454618)) (node (lf 13134604253569890156580) (lf 118757188091924) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3408241)) (node (node (lf 2080595991) (lf 11275108392) (lf 2080595991) (lf 2080595991)) (node (lf 118211393151171) (lf 14227865684) (lf 118211393151171) (lf 118211393151171)) (node (lf 131407076245678) (lf 130856380121110) (lf 131407076245678) (lf 131407076245678)) (lf 981884783653765174))) (node (node (node (lf 79791760605864921497911300) (lf 819738701776470040) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 129205167055019) (lf 7822338320538517733428) (lf 129205167055019) (lf 129205167055019)) (node (lf 101553901350691461298454544) (lf 7674476113383164837896) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3162391) (lf 7674728344649111994430) (lf 3162391) (lf 3162391))) (node (node (lf 14026940557) (lf 6715425576528734748700) (lf 14026940557) (lf 14026940557)) (node (lf 3691405331) (lf 12214632502) (lf 3691405331) (lf 3691405331)) (node (lf 104576584816600607743361050) (lf 8191020978444014092300) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3342667)) (node (node (lf 119307280490633) (lf 126454307012636) (lf 119307280490633) (lf 119307280490633)) (node (lf 12819325103) (lf 15704342600) (lf 12819325103) (lf 12819325103)) (node (lf 16040911075) (lf 1044942875622146068) (lf 16040911075) (lf 16040911075)) (lf 3219847)) (node (node (lf 53328528777241) (lf 819749698234925100) (lf 53328528777241) (lf 53328528777241)) (node (lf 58829979623499) (lf 14362083414) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023651) (lf 972874287273082912) (lf 2023651) (lf 2023651)) (lf 981901276328181844))) (node (node (node (lf 1663115) (lf 10201137176) (lf 1663115) (lf 1663115)) (node (lf 90673421238059478307602444) (lf 981883681256456244) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14295916691) (lf 1071931485487022088) (lf 14295916691) (lf 14295916691)) (node (lf 3244321) (lf 127557845942340) (lf 3244321) (lf 3244321))) (node (node (lf 12013756563) (lf 819740900531290140) (lf 12013756563) (lf 12013756563)) (node (lf 12148162724) (lf 954865382027067450) (lf 12148162724) (lf 12148162724)) (node (lf 6241755165) (lf 7674566187574735667212) (lf 6241755165) (lf 6241755165)) (lf 3408215)) (node (node (lf 120407194837147) (lf 8633895973994342301736) (lf 120407194837147) (lf 120407194837147)) (node (lf 13356277955) (lf 119860458373196) (lf 13356277955) (lf 13356277955)) (node (lf 131407411962059) (lf 891800691847462934) (lf 131407411962059) (lf 131407411962059)) (lf 83572212662296)) (node (node (lf 55528894275619) (lf 8633995055385167888428) (lf 55528894275619) (lf 55528894275619)) (node (lf 8634004080183119200394) (lf 126458467762266) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7986667575) (lf 8781587015776552484896) (lf 7986667575) (lf 7986667575)) (lf 8053882887))) (node (node (node (lf 253969) (lf 981868289704280088) (lf 253969) (lf 253969)) (node (lf 7449600047) (lf 7527109351664846848054) (lf 7449600047) (lf 7449600047)) (node (lf 118761551708356) (lf 1044931879700398088) (lf 118761551708356) (lf 118761551708356)) (node (lf 3473717) (lf 1071984268622544976) (lf 3473717) (lf 3473717))) (node (node (lf 117108257235091) (lf 7822338307344378200092) (lf 117108257235091) (lf 117108257235091)) (node (lf 8120606761) (lf 128655343566906) (lf 8120606761) (lf 8120606761)) (node (lf 1585320401457250336) (lf 8781532961585907662860) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3457381)) (node (node (lf 85837127663781805736280084) (lf 11274879016) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 55530236715013) (lf 112158240014412) (lf 55530236715013) (lf 55530236715013)) (node (lf 7315693645) (lf 936853181466918934) (lf 7315693645) (lf 7315693645)) (lf 94567329038380)) (node (node (lf 15503646889) (lf 94564711661612) (lf 15503646889) (lf 15503646889)) (node (lf 114362968260804) (lf 128650914381924) (lf 114362968260804) (lf 114362968260804)) (node (lf 3162371) (lf 972891879727824932) (lf 3162371) (lf 3162371)) (lf 702645109585575960))))) (node (node (node (node (node (lf 155653) (lf 702645111464624152) (lf 155653) (lf 155653)) (node (lf 126456052433064) (lf 94566053871660) (lf 126456052433064) (lf 126456052433064)) (node (lf 1695823) (lf 126451891175526) (lf 1695823) (lf 1695823)) (node (lf 3252619) (lf 1071984265669754916) (lf 3252619) (lf 3252619))) (node (node (lf 647215) (lf 10201333784) (lf 647215) (lf 647215)) (node (lf 1433771) (lf 8633913996089433210934) (lf 1433771) (lf 1433771)) (node (lf 1761367) (lf 1044939576281907208) (lf 1761367) (lf 1761367)) (lf 3227961)) (node (node (lf 117108525703317) (lf 112160655638556) (lf 117108525703317) (lf 117108525703317)) (node (lf 1405189057927249944) (lf 981896874993221704) (lf 1405189057927249944) (lf 1405189057927249944)) (node (lf 6778806339) (lf 972891878117212172) (lf 6778806339) (lf 6778806339)) (lf 3457383)) (node (node (lf 88521223348365) (lf 918826691014000680) (lf 88521223348365) (lf 88521223348365)) (node (lf 116561924366530) (lf 117661971955796) (lf 116561924366530) (lf 116561924366530)) (node (lf 62129856929871) (lf 936856480001851414) (lf 62129856929871) (lf 62129856929871)) (lf 98965375451188))) (node (node (node (lf 2483134469) (lf 8633850929201975492632) (lf 2483134469) (lf 2483134469)) (node (lf 128104447385737) (lf 837768493448773684) (lf 128104447385737) (lf 128104447385737)) (node (lf 14966972619) (lf 936853184352747582) (lf 14966972619) (lf 14966972619)) (node (lf 3260685) (lf 972886382974910512) (lf 3260685) (lf 3260685))) (node (node (lf 3288473613) (lf 756690507358601244) (lf 3288473613) (lf 3288473613)) (node (lf 11879702697) (lf 116560447045686) (lf 11879702697) (lf 11879702697)) (node (lf 119311441764505) (lf 5682263784414951669772) (lf 119311441764505) (lf 119311441764505)) (lf 3260743)) (node (node (lf 1253401) (lf 85768618639388) (lf 1253401) (lf 1253401)) (node (lf 4094124061) (lf 14630469704) (lf 4094124061) (lf 4094124061)) (node (lf 1612353545167495266) (lf 972865490374623252) (lf 1612353545167495266) (lf 1612353545167495266)) (lf 3391859)) (node (node (lf 6375858207) (lf 810742498443296812) (lf 6375858207) (lf 6375858207)) (node (lf 126457663250626) (lf 1035944470581657684) (lf 126457663250626) (lf 126457663250626)) (node (lf 974965) (lf 972874286870429722) (lf 974965) (lf 974965)) (lf 102262634921995))) (node (node (node (lf 10201727113) (lf 8633913979596758794264) (lf 10201727113) (lf 10201727113)) (node (lf 1053944579064422538) (lf 918833287546896436) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 14027440272) (lf 1044916486537379848) (lf 14027440272) (lf 14027440272)) (node (lf 3326231) (lf 972891881472655422) (lf 3326231) (lf 3326231))) (node (node (lf 14027071633) (lf 8043591149838238384156) (lf 14027071633) (lf 14027071633)) (node (lf 12282388627) (lf 918836583665827898) (lf 12282388627) (lf 12282388627)) (node (lf 122060489179290) (lf 792710503452557324) (lf 122060489179290) (lf 122060489179290)) (lf 3490125)) (node (node (lf 118757994471560) (lf 10469965852) (lf 118757994471560) (lf 118757994471560)) (node (lf 860289795624386718) (lf 954875277631717452) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 9076870068535266394310) (lf 972891878654083092) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3473789)) (node (node (lf 88521357631641) (lf 837764095402262572) (lf 88521357631641) (lf 88521357631641)) (node (lf 113813212455107) (lf 1053959968602800214) (lf 113813212455107) (lf 113813212455107)) (node (lf 1728691) (lf 7674728328156437577760) (lf 1728691) (lf 1728691)) (lf 117657073287254))) (node (node (node (lf 81000834017446539126980612) (lf 954846690329395224) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 792728653582860428) (lf 12080382004) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698569875) (lf 8781343808202534502408) (lf 14698569875) (lf 14698569875)) (node (lf 3244331) (lf 127557845958726) (lf 3244331) (lf 3244331))) (node (node (lf 29139004465171) (lf 837755299309240348) (lf 29139004465171) (lf 29139004465171)) (node (lf 3691405335) (lf 981886980059775034) (lf 3691405335) (lf 3691405335)) (node (lf 122610245099679) (lf 8191093036038052151308) (lf 122610245099679) (lf 122610245099679)) (lf 3473755)) (node (node (lf 120409073868947) (lf 7822257249148155150376) (lf 120409073868947) (lf 120409073868947)) (node (lf 14161600707) (lf 1035940071327170636) (lf 14161600707) (lf 14161600707)) (node (lf 130857656139946) (lf 765702099425329174) (lf 130857656139946) (lf 130857656139946)) (lf 819740903416971292)) (node (node (lf 55528357404677) (lf 954857685445673004) (lf 55528357404677) (lf 55528357404677)) (node (lf 44535388921869) (lf 8053882976) (lf 44535388921869) (lf 44535388921869)) (node (lf 1007723) (lf 7674611236765148987428) (lf 1007723) (lf 1007723)) (lf 1138788)))) (node (node (node (node (lf 548875) (lf 6346436649659320827928) (lf 548875) (lf 548875)) (node (lf 26940786647049) (lf 1053936878858616876) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449747535) (lf 15704391786) (lf 7449747535) (lf 7449747535)) (node (lf 3326211) (lf 7674728333653995716650) (lf 3326211) (lf 3326211))) (node (node (lf 1433745) (lf 1035911485232824344) (lf 1433745) (lf 1433745)) (node (lf 1958063) (lf 12214403126) (lf 1958063) (lf 1958063)) (node (lf 119311441748167) (lf 972886380290555912) (lf 119311441748167) (lf 119311441748167)) (lf 3391803)) (node (node (lf 954848893111279762) (lf 8486457122796149047324) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 94905178124558541550665754) (lf 112157702848584) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15504007363) (lf 999917873928060940) (lf 15504007363) (lf 15504007363)) (lf 3457387)) (node (node (lf 86321998758028) (lf 954855488033030184) (lf 86321998758028) (lf 86321998758028)) (node (lf 1630279) (lf 981901275053113428) (lf 1630279) (lf 1630279)) (node (lf 13503516619794991923246) (lf 127556636950550) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 12080021511))) (node (node (node (lf 73735) (lf 8043591147639215128600) (lf 73735) (lf 73735)) (node (lf 32438613270563) (lf 102266661453876) (lf 32438613270563) (lf 32438613270563)) (node (lf 16040845519) (lf 999913474740699216) (lf 16040845519) (lf 16040845519)) (node (lf 3244303) (lf 1044949474571059248) (lf 3244303) (lf 3244303))) (node (node (lf 5435957257) (lf 774704902646890524) (lf 5435957257) (lf 5435957257)) (node (lf 11879653521) (lf 117659958689846) (lf 11879653521) (lf 11879653521)) (node (lf 119311374647448) (lf 6493920523659648335884) (lf 119311374647448) (lf 119311374647448)) (lf 3424585)) (node (node (lf 2214797335) (lf 85769960816668) (lf 2214797335) (lf 2214797335)) (node (lf 1564735) (lf 8053882952) (lf 1564735) (lf 1564735)) (node (lf 15638257891) (lf 6494019607249497178132) (lf 15638257891) (lf 15638257891)) (lf 3375481)) (node (node (lf 14966595743) (lf 7527091331768779194412) (lf 14966595743) (lf 14966595743)) (node (lf 44535120453701) (lf 116556286525524) (lf 44535120453701) (lf 44535120453701)) (node (lf 1007715) (lf 999917874867585050) (lf 1007715) (lf 1007715)) (lf 116557561364552))) (node (node (node (lf 106507) (lf 963853888912949272) (lf 106507) (lf 106507)) (node (lf 26941055131661) (lf 8486457135990288580660) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107603027) (lf 882780298318888968) (lf 6107603027) (lf 6107603027)) (node (lf 3277083) (lf 1071975471321563198) (lf 3277083) (lf 3277083))) (node (node (lf 1543675923) (lf 810733702350274588) (lf 1543675923) (lf 1543675923)) (node (lf 3557187605) (lf 12482838586) (lf 3557187605) (lf 3557187605)) (node (lf 6241869901) (lf 936825693675896844) (lf 6241869901) (lf 6241869901)) (lf 3342673)) (node (node (lf 32437539397651) (lf 8633850937998068514856) (lf 32437539397651) (lf 32437539397651)) (node (lf 1450145) (lf 116561923440716) (lf 1450145) (lf 1450145)) (node (lf 15638249640) (lf 127557845549076) (lf 15638249640) (lf 15638249640)) (lf 9329115143)) (node (node (lf 10805813401) (lf 981879282807144492) (lf 10805813401) (lf 10805813401)) (node (lf 129206375243971) (lf 14362280022) (lf 129206375243971) (lf 129206375243971)) (node (lf 958549) (lf 972886381901168672) (lf 958549) (lf 958549)) (lf 119856096378970))) (node (node (node (lf 112711552868493) (lf 954846691940007960) (lf 112711552868493) (lf 112711552868493)) (node (lf 96768634421388) (lf 1035926878395613236) (lf 96768634421388) (lf 96768634421388)) (node (lf 12544308438262509879364) (lf 6272631650169745866760) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 3178801) (lf 1044949476315889738) (lf 3178801) (lf 3178801))) (node (node (lf 46731190542357) (lf 102265050841116) (lf 46731190542357) (lf 46731190542357)) (node (lf 135252682399922) (lf 102262635233338) (lf 135252682399922) (lf 135252682399922)) (node (lf 122610177917086) (lf 7010555458514021908492) (lf 122610177917086) (lf 122610177917086)) (lf 3408225)) (node (node (lf 8043618171440365453450) (lf 837761897184313384) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8338874188302428700867) (lf 13691027532) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7584194667) (lf 936842186350477334) (lf 7584194667) (lf 7584194667)) (lf 10470121500)) (node (node (lf 98967590600869) (lf 116559775957036) (lf 98967590600869) (lf 98967590600869)) (node (lf 100344827939109294114947084) (lf 15704342624) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1007709) (lf 1044931881579446308) (lf 1007709) (lf 1007709)) (lf 15704612970)))) (node (node (node (node (lf 1597579) (lf 756688306993168408) (lf 1597579) (lf 1597579)) (node (lf 11879653541) (lf 11543707692) (lf 11879653541) (lf 11879653541)) (node (lf 6375989319) (lf 666609718919331852) (lf 6375989319) (lf 6375989319)) (node (lf 3178761) (lf 1071975469979385898) (lf 3178761) (lf 3178761))) (node (node (lf 1695883) (lf 128653061865496) (lf 1695883) (lf 1695883)) (node (lf 62125695672361) (lf 8486421108292781178934) (lf 62125695672361) (lf 62125695672361)) (node (lf 122609976631495) (lf 972891877848776712) (lf 122609976631495) (lf 122609976631495)) (lf 3277119)) (node (node (lf 47830836387863) (lf 116558702215196) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015911211163) (lf 116554675683400) (lf 105015911211163) (lf 105015911211163)) (node (lf 59930162274341) (lf 1071984264059142156) (lf 59930162274341) (lf 59930162274341)) (lf 3309935)) (node (node (lf 2214846487) (lf 92367030583336) (lf 2214846487) (lf 2214846487)) (node (lf 98531217785703672605851654) (lf 1053958868151566420) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407344877742) (lf 1071971067906097174) (lf 131407344877742) (lf 131407344877742)) (lf 954863182198259719))) (node (node (node (lf 40134926016521) (lf 819738699897421848) (lf 40134926016521) (lf 40134926016521)) (node (lf 102816082665643) (lf 98963563282484) (lf 102816082665643) (lf 102816082665643)) (node (lf 62128917192781) (lf 6051162634893771505672) (lf 62128917192781) (lf 62128917192781)) (node (lf 3195157) (lf 1044957171152568368) (lf 3195157) (lf 3195157))) (node (node (lf 9731940489) (lf 8633850931400998748188) (lf 9731940489) (lf 9731940489)) (node (lf 3959857203) (lf 12214599734) (lf 3959857203) (lf 3959857203)) (node (lf 52232909840411) (lf 7453151215494289850380) (lf 52232909840411) (lf 52232909840411)) (lf 3244363)) (node (node (lf 2214797321) (lf 85769960849436) (lf 2214797321) (lf 2214797321)) (node (lf 1432179319744348190) (lf 126451891093576) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 135805324288199) (lf 8781442893991406600212) (lf 135805324288199) (lf 135805324288199)) (lf 3473785)) (node (node (lf 999903581619609754) (lf 819749696892747820) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1477224663142154308) (lf 119861129461846) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 811059) (lf 6494019613846566944800) (lf 811059) (lf 811059)) (lf 589831))) (node (node (node (lf 1155211) (lf 1053925882802536472) (lf 1155211) (lf 1155211)) (node (lf 26941055082509) (lf 963869283820683316) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430150867) (lf 118756382785544) (lf 14430150867) (lf 14430150867)) (node (lf 3522847) (lf 8781541999571487998020) (lf 3522847) (lf 3522847))) (node (node (lf 10403094675) (lf 7527091322972686172188) (lf 10403094675) (lf 10403094675)) (node (lf 33538661720085) (lf 918836586618650682) (lf 33538661720085) (lf 33538661720085)) (node (lf 6510321693) (lf 972862191302819852) (lf 6510321693) (lf 6510321693)) (lf 3490133)) (node (node (lf 85232590957989897410068490) (lf 7527082322370501181480) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5033730115) (lf 981896875395989580) (lf 5033730115) (lf 5033730115)) (node (lf 109412288176133265261609034) (lf 720660604922314774) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 83572212432920)) (node (node (lf 2885984291) (lf 94566053642284) (lf 2885984291) (lf 2885984291)) (node (lf 129207314800843) (lf 14630518874) (lf 129207314800843) (lf 129207314800843)) (node (lf 8121147447) (lf 972891879459389472) (lf 8121147447) (lf 8121147447)) (lf 1138784))) (node (node (node (lf 918828891648401546) (lf 963853891194765336) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7449485359) (lf 12080513076) (lf 7449485359) (lf 7449485359)) (node (lf 119311307530389) (lf 7674611221371986198536) (lf 119311307530389) (lf 119311307530389)) (node (lf 3309873) (lf 127557846040656) (lf 3309873) (lf 3309873))) (node (node (lf 83418980840616371656237060) (lf 1035913683047874588) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 8120623145) (lf 12483067962) (lf 8120623145) (lf 8120623145)) (node (lf 53332555735073) (lf 8781442889593360089100) (lf 53332555735073) (lf 53332555735073)) (lf 3375461)) (node (node (lf 33537319477275) (lf 92365688209448) (lf 33537319477275) (lf 33537319477275)) (node (lf 46734412161093) (lf 126457528238156) (lf 46734412161093) (lf 46734412161093)) (node (lf 7584194661) (lf 118759067353110) (lf 7584194661) (lf 7584194661)) (lf 92368305848360)) (node (node (lf 98967590600869) (lf 981879283209945132) (lf 98967590600869) (lf 98967590600869)) (node (lf 114912724082829) (lf 126451354222692) (lf 114912724082829) (lf 114912724082829)) (node (lf 892989) (lf 7674737337554715590692) (lf 892989) (lf 892989)) (lf 6198808653873847435288)))) (node (node (node (node (lf 1409359877) (lf 6715389545532692463640) (lf 1409359877) (lf 1409359877)) (node (lf 15637815465) (lf 819754096281436212) (lf 15637815465) (lf 15637815465)) (node (lf 14027448519) (lf 118756652048396) (lf 14027448519) (lf 14027448519)) (node (lf 3326217) (lf 7674728336952530599984) (lf 3326217) (lf 3326217))) (node (node (lf 927837191354318986) (lf 7527028272577902870556) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 91882494582086001678942224) (lf 954863183003811894) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1108007568621101266) (lf 127557845450760) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3178821)) (node (node (lf 84023517438318590189256710) (lf 117658213859356) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 104466155389082) (lf 14227767368) (lf 104466155389082) (lf 104466155389082)) (node (lf 107598678076771388835266596) (lf 1071938082556788756) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3441009)) (node (node (lf 4228112411) (lf 92367030714408) (lf 4228112411) (lf 4228112411)) (node (lf 127007486173379) (lf 116555749556308) (lf 127007486173379) (lf 127007486173379)) (node (lf 62129856716849) (lf 127558247759894) (lf 62129856716849) (lf 62129856716849)) (lf 100064887078966))) (node (node (node (lf 79791760605869319544422404) (lf 819738702581776408) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 837765199746654346) (lf 7896125296833490157620) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14027440332) (lf 1044912088490803208) (lf 14027440332) (lf 14027440332)) (node (lf 3211543) (lf 7674737351848366751806) (lf 3211543) (lf 3211543))) (node (node (lf 10805715081) (lf 6862999529118679597084) (lf 10805715081) (lf 10805715081)) (node (lf 12282405043) (lf 126456051843126) (lf 12282405043) (lf 12282405043)) (node (lf 122610245066907) (lf 1044916486805815308) (lf 122610245066907) (lf 122610245066907)) (lf 3375437)) (node (node (lf 119307817394313) (lf 1053928082765594652) (lf 119307817394313) (lf 119307817394313)) (node (lf 12819325087) (lf 8053981256) (lf 12819325087) (lf 12819325087)) (node (lf 15504007367) (lf 8781532965983954173972) (lf 15504007367) (lf 15504007367)) (lf 3375485)) (node (node (lf 10625473221738958618640) (lf 100067101294636) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 99739700883462732043010058) (lf 117655798054998) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023635) (lf 8781442900588476366880) (lf 2023635) (lf 2023635)) (lf 116557561495636))) (node (node (node (lf 1155085) (lf 918817893310365720) (lf 1155085) (lf 1155085)) (node (lf 97318390292645) (lf 981883682867068980) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698602707) (lf 7010456377123196321800) (lf 14698602707) (lf 14698602707)) (node (lf 3277089) (lf 1071975471724216388) (lf 3277089) (lf 3277089))) (node (node (lf 14161240211) (lf 100066027552796) (lf 14161240211) (lf 14161240211)) (node (lf 12148162708) (lf 8486457139288823463994) (lf 12148162708) (lf 12148162708)) (node (lf 1826911) (lf 972865489837752332) (lf 1826911) (lf 1826911)) (lf 3424599)) (node (node (lf 102814874558611) (lf 819747498674798632) (lf 102814874558611) (lf 102814874558611)) (node (lf 13624713411) (lf 112156897706060) (lf 13624713411) (lf 13624713411)) (node (lf 131407411962027) (lf 118757993480214) (lf 131407411962027) (lf 131407411962027)) (lf 83572212826136)) (node (node (lf 29140078370853) (lf 918828889500385324) (lf 29140078370853) (lf 29140078370853)) (node (lf 8634058124478226456714) (lf 1053962167626055770) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16577781975) (lf 999917875270238240) (lf 16577781975) (lf 16577781975)) (lf 8053882891))) (node (node (node (lf 385041) (lf 119856968712216) (lf 385041) (lf 385041)) (node (lf 11879702699) (lf 7822257256844736544822) (lf 11879702699) (lf 11879702699)) (node (lf 118761551708308) (lf 7231979435594699227144) (lf 118761551708308) (lf 118761551708308)) (node (lf 3506485) (lf 127558248759390) (lf 3506485) (lf 3506485))) (node (node (lf 99516339626131) (lf 918820092333621276) (lf 99516339626131) (lf 99516339626131)) (node (lf 8120606745) (lf 102262635364410) (lf 8120606745) (lf 8120606745)) (node (lf 1585320401323032608) (lf 7674737324360576057356) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3506533)) (node (node (lf 85837127663780156267462668) (lf 7822338313941447966760) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 55531042086981) (lf 13691125836) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315693613) (lf 118760006991894) (lf 7315693613) (lf 7315693613)) (lf 94567329103916)) (node (node (lf 15503646895) (lf 94566053838892) (lf 15503646895) (lf 15503646895)) (node (lf 936861435992506508) (lf 15704342628) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3187075) (lf 1044949473765752868) (lf 3187075) (lf 3187075)) (lf 7526974227183351070744))))) (node (node (node (node (node (lf 548869) (lf 702645112269930520) (lf 548869) (lf 548869)) (node (lf 15436529838) (lf 11543543852) (lf 15436529838) (lf 15436529838)) (node (lf 5436465227) (lf 15435956326) (lf 5436465227) (lf 5436465227)) (node (lf 3260675) (lf 7674638261661448142890) (lf 3260675) (lf 3260675))) (node (node (lf 81605370723245044590002182) (lf 1053925882802765848) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226795) (lf 837769594302578742) (lf 12819226795) (lf 12819226795)) (node (lf 52232641372183) (lf 8781505937789120135176) (lf 52232641372183) (lf 52232641372183)) (lf 3277113)) (node (node (lf 117110136316053) (lf 8043735265026314502172) (lf 117110136316053) (lf 117110136316053)) (node (lf 1531963) (lf 112156629106760) (lf 1531963) (lf 1531963)) (node (lf 6778806307) (lf 8191291194421656813580) (lf 6778806307) (lf 6778806307)) (lf 3359083)) (node (node (lf 720662262378037388) (lf 112161460944936) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13691822274) (lf 981901273442500692) (lf 13691822274) (lf 13691822274)) (node (lf 62129856897071) (lf 118760409694230) (lf 62129856897071) (lf 62129856897071)) (lf 98963563118603))) (node (node (node (lf 4630618117) (lf 774702706307989528) (lf 4630618117) (lf 4630618117)) (node (lf 128104984289417) (lf 8486340042399976734772) (lf 128104984289417) (lf 128104984289417)) (node (lf 16040714443) (lf 936856482887630916) (lf 16040714443) (lf 16040714443)) (node (lf 3293453) (lf 972888581998198832) (lf 3293453) (lf 3293453))) (node (node (lf 5435957261) (lf 92369446043676) (lf 5435957261) (lf 5435957261)) (node (lf 11879686313) (lf 8043744286519220420662) (lf 11879686313) (lf 11879686313)) (node (lf 14564376788) (lf 5903624713299868942348) (lf 14564376788) (lf 14564376788)) (lf 3293511)) (node (node (lf 18143619768341) (lf 1035913683048071196) (lf 18143619768341) (lf 18143619768341)) (node (lf 4094074925) (lf 8053850184) (lf 4094074925) (lf 4094074925)) (node (lf 1612353544697692230) (lf 6272631656766815633428) (lf 1612353544697692230) (lf 1612353544697692230)) (lf 3424627)) (node (node (lf 86441664369572614550798358) (lf 810742498980167724) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 126458200121538) (lf 126458065109076) (lf 126458200121538) (lf 126458200121538)) (node (lf 1007735) (lf 8191210137324945391642) (lf 1007735) (lf 1007735)) (lf 102263910498362))) (node (node (node (lf 11275468937) (lf 102264782405656) (lf 11275468937) (lf 11275468937)) (node (lf 1417261) (lf 918833288083767348) (lf 1417261) (lf 1417261)) (node (lf 14027423888) (lf 8781316786604770230280) (lf 14027423888) (lf 14027423888)) (node (lf 3162395) (lf 1044949475510583358) (lf 3162395) (lf 3162395))) (node (node (lf 14027202705) (lf 810733701276532764) (lf 14027202705) (lf 14027202705)) (node (lf 12550824083) (lf 102261292859450) (lf 12550824083) (lf 12550824083)) (node (lf 120410617757850) (lf 882782497342144524) (lf 120410617757850) (lf 120410617757850)) (lf 3539277)) (node (node (lf 972865490711117960) (lf 6715389554328785485864) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12819243169) (lf 8486457149184428113996) (lf 12819243169) (lf 12819243169)) (node (lf 1908966) (lf 1044949472692011028) (lf 1908966) (lf 1908966)) (lf 3506557)) (node (node (lf 10805829789) (lf 8633913990591875072044) (lf 10805829789) (lf 10805829789)) (node (lf 120410416455883) (lf 128657222615126) (lf 120410416455883) (lf 120410416455883)) (node (lf 135255098540210) (lf 972885282389524512) (lf 135255098540210) (lf 135255098540210)) (lf 14362001415))) (node (node (node (lf 81000834017453136398098442) (lf 954846690597830680) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 96768634470564) (lf 98963563511860) (lf 96768634470564) (lf 96768634470564)) (node (lf 8043744303020015894674) (lf 972865489569316872) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3391789) (lf 1071975471858434118) (lf 3391789) (lf 3391789))) (node (node (lf 46731190509587) (lf 8633913981795782049820) (lf 46731190509587) (lf 46731190509587)) (node (lf 4228309015) (lf 981886981401952314) (lf 4228309015) (lf 4228309015)) (node (lf 122610177982670) (lf 6494019602851450667020) (lf 122610177982670) (lf 122610177982670)) (lf 3490139)) (node (node (lf 6862900449933387776138) (lf 837761896110571560) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 15235342531) (lf 1053954470105088076) (lf 15235342531) (lf 15235342531)) (node (lf 130857655943338) (lf 792723697592205334) (lf 130857655943338) (lf 130857655943338)) (lf 85771236081692)) (node (node (lf 55528894275589) (lf 954857685714108460) (lf 55528894275589) (lf 55528894275589)) (node (lf 42336231399437) (lf 819296) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007707) (lf 972870989006585892) (lf 1007707) (lf 1007707)) (lf 126453166309478)))) (node (node (node (node (lf 548883) (lf 6862945483724127797272) (lf 548883) (lf 548883)) (node (lf 2751766537) (lf 128654404042796) (lf 2751766537) (lf 2751766537)) (node (lf 5302214727) (lf 15704457322) (lf 5302214727) (lf 5302214727)) (node (lf 3350935) (lf 7674737340853250474026) (lf 3350935) (lf 3350935))) (node (node (lf 1695889) (lf 126454038577176) (lf 1695889) (lf 1695889)) (node (lf 16040583343) (lf 7822338321638029361206) (lf 16040583343) (lf 16040583343)) (node (lf 122610110881991) (lf 1044943974328483848) (lf 122610110881991) (lf 122610110881991)) (lf 3440955)) (node (node (lf 954862087250813074) (lf 8634031075386093895708) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 94905178124558541550600218) (lf 112158239719496) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15772442819) (lf 127557845483532) (lf 15772442819) (lf 15772442819)) (lf 3162479)) (node (node (lf 87971467526284) (lf 116559507521576) (lf 87971467526284) (lf 87971467526284)) (node (lf 47834058006599) (lf 119860995244116) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407411994831) (lf 1071965570347876374) (lf 131407411994831) (lf 131407411994831)) (lf 12080021515))) (node (node (node (lf 188423) (lf 810731503327019032) (lf 188423) (lf 188423)) (node (lf 58827831877675) (lf 918833285130944564) (lf 58827831877675) (lf 58827831877675)) (node (lf 1712209) (lf 127557308473424) (lf 1712209) (lf 1712209)) (node (lf 3260687) (lf 999917876343980080) (lf 3260687) (lf 3260687))) (node (node (lf 3288604689) (lf 7527046286976412385308) (lf 3288604689) (lf 3288604689)) (node (lf 797232803100295312) (lf 981884780768084022) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14564376728) (lf 7010429357724455305228) (lf 14564376728) (lf 14564376728)) (lf 3457353)) (node (node (lf 1677910025) (lf 10469769244) (lf 1677910025) (lf 1677910025)) (node (lf 34638576148511) (lf 819272) (lf 34638576148511) (lf 34638576148511)) (node (lf 135805726957799) (lf 8781415872393642328084) (lf 135805726957799) (lf 135805726957799)) (lf 3408249)) (node (node (lf 12819095707) (lf 7822239236948668891180) (lf 12819095707) (lf 12819095707)) (node (lf 40136939708425) (lf 14227996756) (lf 40136939708425) (lf 40136939708425)) (node (lf 1007699) (lf 127557845598234) (lf 1007699) (lf 1007699)) (lf 9328951368))) (node (node (node (lf 221195) (lf 83569326751768) (lf 221195) (lf 221195)) (node (lf 33538124898341) (lf 954862084565925940) (lf 33538124898341) (lf 33538124898341)) (node (lf 6107619411) (lf 891787497707847688) (lf 6107619411) (lf 6107619411)) (node (lf 3375389) (lf 1044957172092092478) (lf 3375389) (lf 3375389))) (node (node (lf 1812111379) (lf 810733702887145500) (lf 1812111379) (lf 1812111379)) (node (lf 4094074917) (lf 918836585008037946) (lf 4094074917) (lf 4094074917)) (node (lf 6241869853) (lf 118756651221004) (lf 6241869853) (lf 6241869853)) (lf 3391829)) (node (node (lf 50031738724379) (lf 774711502401011752) (lf 50031738724379) (lf 50031738724379)) (node (lf 12752126112) (lf 8043744298613848326220) (lf 12752126112) (lf 12752126112)) (node (lf 1908904) (lf 1071975468502990868) (lf 1908904) (lf 1908904)) (lf 702645114081869848)) (node (node (lf 10805813393) (lf 94564711465004) (lf 10805813393) (lf 10805813393)) (node (lf 129207314784459) (lf 1035947767908532314) (lf 129207314784459) (lf 129207314784459)) (node (lf 958517) (lf 8191246169420499304480) (lf 958517) (lf 958517)) (lf 119856096542810))) (node (node (node (lf 112711552966797) (lf 116558433779736) (lf 112711552966797) (lf 112711552966797)) (node (lf 1433647) (lf 126455917625396) (lf 1433647) (lf 1433647)) (node (lf 12544308438262509879316) (lf 6493992579054663139336) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 3211569) (lf 127557845991498) (lf 3211569) (lf 3211569))) (node (node (lf 46732801155093) (lf 918820090991411228) (lf 46732801155093) (lf 46732801155093)) (node (lf 3691421737) (lf 12483035194) (lf 3691421737) (lf 3691421737)) (node (lf 122609909481630) (lf 7305703363693911605260) (lf 122609909481630) (lf 122609909481630)) (lf 3440993)) (node (node (lf 8043618172539877081226) (lf 837761897721184296) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1613893) (lf 8634112166567665778764) (lf 1613893) (lf 1613893)) (node (lf 7315742821) (lf 1071950177184858134) (lf 7315742821) (lf 7315742821)) (lf 92366493253643)) (node (node (lf 11544101029) (lf 963864884968865836) (lf 11544101029) (lf 11544101029)) (node (lf 100344827939107644646129676) (lf 8053981280) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1007677) (lf 8191210142822503530532) (lf 1007677) (lf 1007677)) (lf 8053981195)))) (node (node (node (node (lf 1597587) (lf 756688307798474776) (lf 1597587) (lf 1597587)) (node (lf 11342749833) (lf 6863008549512073887796) (lf 11342749833) (lf 11342749833)) (node (lf 7449731143) (lf 738667312957390860) (lf 7449731143) (lf 7449731143)) (node (lf 3227913) (lf 1071984266072408106) (lf 3227913) (lf 3227913))) (node (node (lf 1433759) (lf 83570937692184) (lf 1433759) (lf 1433759)) (node (lf 62125695672337) (lf 918834387058524214) (lf 62125695672337) (lf 62125695672337)) (node (lf 135804653068487) (lf 1044949471886704648) (lf 135804653068487) (lf 135804653068487)) (lf 3309887)) (node (node (lf 47832447000599) (lf 963856088875843612) (lf 47832447000599) (lf 47832447000599)) (node (lf 102816351084699) (lf 116554944118856) (lf 102816351084699) (lf 102816351084699)) (node (lf 13134604257418382426180) (lf 720657306387398676) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3342703)) (node (node (lf 4228128799) (lf 11275075624) (lf 4228128799) (lf 4228128799)) (node (lf 98531217821735768226848774) (lf 116555749523540) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1076488969238724782) (lf 122060286967830) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 954863185889493046))) (node (node (node (lf 79790579942186610048679940) (lf 7822239225953552613400) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 129204361732267) (lf 98964100153396) (lf 129204361732267) (lf 129204361732267)) (node (lf 62128917192777) (lf 6272523563778688778248) (lf 62128917192777) (lf 62128917192777)) (node (lf 3227925) (lf 1071984266475061296) (lf 3227925) (lf 3227925))) (node (node (lf 10805715085) (lf 774704905868115996) (lf 10805715085) (lf 10805715085)) (node (lf 3959873587) (lf 1035927976699265078) (lf 3959873587) (lf 3959873587)) (node (lf 104576584825608357357961290) (lf 7674512144379207122956) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3260747)) (node (node (lf 88520954912905) (lf 10469802012) (lf 88520954912905) (lf 88520954912905)) (node (lf 11732412989545260630046) (lf 15435874376) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 16577798375) (lf 8781505944386189901844) (lf 16577798375) (lf 16577798375)) (lf 3506553)) (node (node (lf 1318945) (lf 8633895976193365557292) (lf 1318945) (lf 1318945)) (node (lf 1477224663142137864) (lf 117654455844950) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 679987) (lf 8781415878990712094752) (lf 679987) (lf 679987)) (lf 1138760))) (node (node (node (lf 1269899) (lf 83570400493592) (lf 1269899) (lf 1269899)) (node (lf 90673421238059478307651620) (lf 963869284357554228) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698586323) (lf 999873890375352328) (lf 14698586323) (lf 14698586323)) (node (lf 3178785) (lf 972891881875308612) (lf 3178785) (lf 3178785))) (node (node (lf 12013707411) (lf 7822239228152575868956) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025196665124454420) (lf 112162668904506) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6241820749) (lf 7231844329804901122060) (lf 6241820749) (lf 6241820749)) (lf 3539285)) (node (node (lf 87421711769747) (lf 98967321215016) (lf 87421711769747) (lf 87421711769747)) (node (lf 5033746499) (lf 8486484170782192386124) (lf 5033746499) (lf 5033746499)) (node (lf 109412288176133265261609002) (lf 855768595756695574) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 954846693215076376)) (node (node (lf 1351717) (lf 11543314476) (lf 1351717) (lf 1351717)) (node (lf 129207314768067) (lf 14630551642) (lf 129207314768067) (lf 129207314768067)) (node (lf 7986798679) (lf 8191291205416773091360) (lf 7986798679) (lf 7986798679)) (lf 128652189450340))) (node (node (node (lf 918828892453707914) (lf 117657945423896) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 4228243499) (lf 12080578612) (lf 4228243499) (lf 4228243499)) (node (lf 117112149942421) (lf 7674638242969750470664) (lf 117112149942421) (lf 117112149942421)) (node (lf 3391797) (lf 1071975472529522768) (lf 3391797) (lf 3391797))) (node (node (lf 86321931657363) (lf 85769960620060) (lf 86321931657363) (lf 86321931657363)) (node (lf 8120623129) (lf 126456320278586) (lf 8120623129) (lf 8120623129)) (node (lf 1585320401457348688) (lf 7674728317161321299980) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3391845)) (node (node (lf 15944730714125) (lf 1053934678895558696) (lf 15944730714125) (lf 15944730714125)) (node (lf 55530505183301) (lf 1053954470507790412) (lf 55530505183301) (lf 55530505183301)) (node (lf 7584194637) (lf 1071953475719790614) (lf 7584194637) (lf 7584194637)) (lf 810742500255236140)) (node (node (lf 12282355881) (lf 981879284820557868) (lf 12282355881) (lf 12282355881)) (node (lf 112713566560397) (lf 15435874404) (lf 112713566560397) (lf 112713566560397)) (node (lf 761917) (lf 972886382169604132) (lf 761917) (lf 761917)) (lf 6715317487938654404632)))) (node (node (node (node (lf 2483101701) (lf 774702703623634968) (lf 2483101701) (lf 2483101701)) (node (lf 15637749897) (lf 100067638165556) (lf 15637749897) (lf 15637749897)) (node (lf 14966989007) (lf 118757188919316) (lf 14966989007) (lf 14966989007)) (node (lf 3178765) (lf 972885283463266352) (lf 3178765) (lf 3178765))) (node (node (lf 1187857) (lf 7822176177757792567324) (lf 1187857) (lf 1187857)) (node (lf 11216124826914795126800) (lf 954863183272247350) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1108004270019068102) (lf 1044957168468213768) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3162439)) (node (node (lf 84023517546404981246148614) (lf 981870487116922908) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 102816283967642) (lf 117654455763016) (lf 102816283967642) (lf 102816283967642)) (node (lf 13134604257418382180388) (lf 7231844334202947633172) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3457393)) (node (node (lf 6375596059) (lf 11275272232) (lf 6375596059) (lf 6375596059)) (node (lf 127008023044291) (lf 116556286427220) (lf 127008023044291) (lf 127008023044291)) (node (lf 1657386792662171728) (lf 130857453862934) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 100064887242806))) (node (node (node (lf 79791760605869320014209030) (lf 100065759117336) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1053937981860438154) (lf 918833286473154612) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 114912791199888) (lf 666607513118081032) (lf 114912791199888) (lf 114912791199888)) (node (lf 3227927) (lf 972886383914434622) (lf 3227927) (lf 3227927))) (node (node (lf 11879456905) (lf 7527082315773431414812) (lf 11879456905) (lf 11879456905)) (node (lf 12550840499) (lf 128655075131446) (lf 12550840499) (lf 12550840499)) (node (lf 122610245001371) (lf 8781316788803793485836) (lf 122610245001371) (lf 122610245001371)) (lf 3391821)) (node (node (lf 87971199090824) (lf 128653330300956) (lf 87971199090824) (lf 87971199090824)) (node (lf 12819292335) (lf 917576) (lf 12819292335) (lf 12819292335)) (node (lf 16577847527) (lf 7674737328758622568468) (lf 16577847527) (lf 16577847527)) (lf 3391869)) (node (node (lf 10625756950164884652056) (lf 837764093523214380) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 99740291179273090748661770) (lf 14362116182) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023603) (lf 7231979448788838760480) (lf 2023603) (lf 2023603)) (lf 1053958870366240852))) (node (node (node (lf 42334217805837) (lf 918817893578801176) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390292621) (lf 119858847760436) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430134467) (lf 7305604282303086018568) (lf 14430134467) (lf 14430134467)) (node (lf 3195173) (lf 1071984267817238596) (lf 3195173) (lf 3195173))) (node (node (lf 945853788618653843) (lf 837755297430192156) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 99517749035156) (lf 954865383637680186) (lf 99517749035156) (lf 99517749035156)) (node (lf 53332690034775) (lf 8781370831999322030092) (lf 53332690034775) (lf 53332690034775)) (lf 3359067)) (node (node (lf 120407060603027) (lf 100066832859176) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161584323) (lf 1035940071327137868) (lf 14161584323) (lf 14161584323)) (node (lf 131407411765419) (lf 999887084514967574) (lf 131407411765419) (lf 131407411765419)) (lf 10200743943)) (node (node (lf 55528357437477) (lf 918828890037256236) (lf 55528357437477) (lf 55528357437477)) (node (lf 8634058124478159274122) (lf 128657491050586) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577781943) (lf 127557845647392) (lf 16577781943) (lf 16577781943)) (lf 9329115236))) (node (node (node (lf 647185) (lf 1053925882802733080) (lf 647185) (lf 647185)) (node (lf 1450159) (lf 7896044233139708969014) (lf 1450159) (lf 1450159)) (node (lf 972894631594852500) (lf 7305766411889671651336) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3522869) (lf 130857454731374) (lf 3522869) (lf 3522869))) (node (node (lf 117108525670547) (lf 918820092602056732) (lf 117108525670547) (lf 117108525670547)) (node (lf 8120508441) (lf 12483166266) (lf 8120508441) (lf 8120508441)) (node (lf 1859683) (lf 972886380558991372) (lf 1859683) (lf 1859683)) (lf 3539301)) (node (node (lf 88521223397525) (lf 918826689403387944) (lf 88521223397525) (lf 88521223397525)) (node (lf 55531042021381) (lf 13691191372) (lf 55531042021381) (lf 55531042021381)) (node (lf 7315497005) (lf 999903577189629974) (lf 7315497005) (lf 7315497005)) (lf 11543863340)) (node (node (lf 12215238824) (lf 11543511084) (lf 12215238824) (lf 12215238824)) (node (lf 114362968260748) (lf 8053981284) (lf 114362968260748) (lf 114362968260748)) (node (lf 3195139) (lf 999917875538673700) (lf 3195139) (lf 3195139)) (lf 7822122132363240767512))))) (node (node (node (node (node (lf 548871) (lf 702645112806801432) (lf 548871) (lf 548871)) (node (lf 1384489) (lf 1035922480349102124) (lf 1384489) (lf 1384489)) (node (lf 5436465223) (lf 15436021862) (lf 5436465223) (lf 5436465223)) (node (lf 3285391) (lf 972874287944171562) (lf 3285391) (lf 3285391))) (node (node (lf 1187979) (lf 83570400722968) (lf 1187979) (lf 1187979)) (node (lf 16040452267) (lf 102266795671606) (lf 16040452267) (lf 16040452267)) (node (lf 12618104422856248672278) (lf 972885280778911752) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3309881)) (node (node (lf 117110136348821) (lf 954848889352650780) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638576050203) (lf 1035940071326974024) (lf 34638576050203) (lf 34638576050203)) (node (lf 7181492323) (lf 1044949472155140108) (lf 7181492323) (lf 7181492323)) (lf 3391851)) (node (node (lf 87971467575444) (lf 954855486422417448) (lf 87971467575444) (lf 87971467575444)) (node (lf 14228693186) (lf 981901273710936148) (lf 14228693186) (lf 14228693186)) (node (lf 13503521126143666798638) (lf 936857579513495574) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 98964099989515))) (node (node (node (lf 2483200005) (lf 774702706844860440) (lf 2483200005) (lf 2483200005)) (node (lf 1044931881915941000) (lf 837768494254080052) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 14966972615) (lf 127556503167044) (lf 14966972615) (lf 14966972615)) (node (lf 3162383) (lf 1044946176036126768) (lf 3162383) (lf 3162383))) (node (node (lf 2214731785) (lf 6641602571436743295004) (lf 2214731785) (lf 2214731785)) (node (lf 97318390276241) (lf 963870382258569270) (lf 97318390276241) (lf 97318390276241)) (node (lf 119311374647448) (lf 6051198665889813790732) (lf 119311374647448) (lf 119311374647448)) (lf 3342663)) (node (node (lf 1677910037) (lf 1053928081825988636) (lf 1677910037) (lf 1677910037)) (node (lf 4094074909) (lf 786504) (lf 4094074909) (lf 4094074909)) (node (lf 131407277777123) (lf 1044925283435839508) (lf 131407277777123) (lf 131407277777123)) (lf 3506547)) (node (node (lf 10805829787) (lf 98967589650476) (lf 10805829787) (lf 10805829787)) (node (lf 126458200178887) (lf 1053958869091172436) (lf 126458200178887) (lf 126458200178887)) (node (lf 974947) (lf 972891879056736282) (lf 974947) (lf 974947)) (lf 12483387450))) (node (node (node (lf 11275534473) (lf 918817891968155672) (lf 11275534473) (lf 11275534473)) (node (lf 26941055131685) (lf 112162266251316) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728595) (lf 720650709317632008) (lf 1728595) (lf 1728595)) (node (lf 3195163) (lf 8781587032269226901566) (lf 3195163) (lf 3195163))) (node (node (lf 7674638256168252833928) (lf 810733701544968220) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1482805) (lf 102262098165818) (lf 1482805) (lf 1482805)) (node (lf 6510321755) (lf 891789696731103244) (lf 6510321755) (lf 6510321755)) (lf 3178833)) (node (node (lf 1269787) (lf 774711499716657192) (lf 1269787) (lf 1269787)) (node (lf 1564849) (lf 954875278705459276) (lf 1564849) (lf 1564849)) (node (lf 15638249640) (lf 8781587009179482718228) (lf 15638249640) (lf 15638249640)) (lf 3539325)) (node (node (lf 10805829785) (lf 837764096744439852) (lf 10805829785) (lf 10805829785)) (node (lf 129206509478091) (lf 117655798153302) (lf 129206509478091) (lf 129206509478091)) (node (lf 991349) (lf 8191237162221244547104) (lf 991349) (lf 991349)) (lf 14362001419))) (node (node (node (lf 95118293082253) (lf 8634031073187070640152) (lf 95118293082253) (lf 95118293082253)) (node (lf 96768634470540) (lf 98964100382772) (lf 96768634470540) (lf 96768634470540)) (node (lf 1744981) (lf 8191075019440519381000) (lf 1744981) (lf 1744981)) (node (lf 3457325) (lf 1044957172628963398) (lf 3457325) (lf 3457325))) (node (node (lf 46732801122323) (lf 837755300114546716) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819292339) (lf 119859250413626) (lf 12819292339) (lf 12819292339)) (node (lf 1004422578034032798) (lf 972870987395973132) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3318163)) (node (node (lf 8043492070650799079562) (lf 837761896379007016) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 14161633475) (lf 112157703045196) (lf 14161633475) (lf 14161633475)) (node (lf 129207784521898) (lf 891802890870751254) (lf 129207784521898) (lf 129207784521898)) (lf 10469212167)) (node (node (lf 88253503491431971867082756) (lf 8634031084182186917932) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535388872717) (lf 15435874400) (lf 44535388872717) (lf 44535388872717)) (node (lf 1007675) (lf 7674638258362913259556) (lf 1007675) (lf 1007675)) (lf 128652189499498)))) (node (node (node (node (lf 77978150488493595035746308) (lf 756688305114120216) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288670217) (lf 94566053969964) (lf 3288670217) (lf 3288670217)) (node (lf 6375989323) (lf 983152) (lf 6375989323) (lf 6375989323)) (node (lf 3482023) (lf 972891880130478122) (lf 3482023) (lf 3482023))) (node (node (lf 1302667) (lf 1053925883205468184) (lf 1302667) (lf 1302667)) (node (lf 1450033) (lf 7896125297933001785398) (lf 1450033) (lf 1450033)) (node (lf 135804653084887) (lf 7674755336560062316552) (lf 135804653084887) (lf 135804653084887)) (lf 3522875)) (node (node (lf 954862087519248530) (lf 954848890426392604) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 94905178115550791936065562) (lf 13690830920) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 128658297348290) (lf 1071975467966119948) (lf 128658297348290) (lf 128658297348290)) (lf 3244399)) (node (node (lf 1302559) (lf 981877084186689576) (lf 1302559) (lf 1302559)) (node (lf 56630687899719) (lf 116554944217172) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407411994799) (lf 936859778536783894) (lf 131407411994799) (lf 131407411994799)) (lf 12080734260))) (node (node (node (lf 581639) (lf 810731503863889944) (lf 581639) (lf 581639)) (node (lf 90067113590792198824411146) (lf 98962489540660) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 53331750395977) (lf 15571026043) (lf 53331750395977) (lf 53331750395977)) (node (lf 3293455) (lf 127557845778480) (lf 3293455) (lf 3293455))) (node (node (lf 5436088337) (lf 7822194192156302082076) (lf 5436088337) (lf 5436088337)) (node (lf 1466419) (lf 981884782378696758) (lf 1466419) (lf 1466419)) (node (lf 14564360344) (lf 7231790286609372577804) (lf 14564360344) (lf 14564360344)) (lf 3162443)) (node (node (lf 2214797333) (lf 1053928081826021404) (lf 2214797333) (lf 2214797333)) (node (lf 11732412989545260630046) (lf 1053968763756265544) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 131407277777095) (lf 7010555462912068419604) (lf 131407277777095) (lf 131407277777095)) (lf 3424633)) (node (node (lf 14966579355) (lf 7896026213243641315372) (lf 14966579355) (lf 14966579355)) (node (lf 44535120453641) (lf 14228062292) (lf 44535120453641) (lf 44535120453641)) (node (lf 1007667) (lf 1044957169676173338) (lf 1007667) (lf 1007667)) (lf 9329049672))) (node (node (node (lf 352267) (lf 83569595187224) (lf 352267) (lf 352267)) (node (lf 24741897609229) (lf 954862085102796852) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839151123) (lf 909801896485765128) (lf 5839151123) (lf 5839151123)) (node (lf 3391773) (lf 972886384317087812) (lf 3391773) (lf 3391773))) (node (node (lf 1812127763) (lf 98966515908636) (lf 1812127763) (lf 1812127763)) (node (lf 4094074901) (lf 918836585276473402) (lf 4094074901) (lf 4094074901)) (node (lf 6510321749) (lf 1071933684510277644) (lf 6510321749) (lf 6510321749)) (lf 3424597)) (node (node (lf 85231410240267290920763402) (lf 774711502937882664) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1597507) (lf 963882477154910284) (lf 1597507) (lf 1597507)) (node (lf 1925227) (lf 1044957169273520148) (lf 1925227) (lf 1925227)) (lf 810731505138958360)) (node (node (lf 10805780625) (lf 1053936877918814252) (lf 10805780625) (lf 10805780625)) (node (lf 120410416439491) (lf 1053962166686449754) (lf 120410416439491) (lf 120410416439491)) (node (lf 8121147495) (lf 1044943975939096608) (lf 8121147495) (lf 8121147495)) (lf 14630871130))) (node (node (node (lf 774704907479523466) (lf 963853889852588056) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 3288719403) (lf 128654940913716) (lf 3288719403) (lf 3288719403)) (node (lf 102762974726246480931749908) (lf 972867688592605192) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3244337) (lf 1071984268219891786) (lf 3244337) (lf 3244337))) (node (node (lf 46732801187861) (lf 954848888547246108) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691421721) (lf 102262098395194) (lf 3691421721) (lf 3691421721)) (node (lf 1004422578034032798) (lf 7674638245168773726220) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3490145)) (node (node (lf 1286173) (lf 918826688061177896) (lf 1286173) (lf 1286173)) (node (lf 55530236715075) (lf 1035940071998275660) (lf 55530236715075) (lf 55530236715075)) (node (lf 7315742797) (lf 855780690384781334) (lf 7315742797) (lf 7315742797)) (lf 92367030124551)) (node (node (lf 12080971941) (lf 963864886311043116) (lf 12080971941) (lf 12080971941)) (node (lf 100344827939109294114897932) (lf 917600) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 958525) (lf 7305793448880598712356) (lf 958525) (lf 958525)) (lf 9329115248)))) (node (node (node (node (lf 13020315786) (lf 756688308335345688) (lf 13020315786) (lf 13020315786)) (node (lf 15637749925) (lf 7896026217641687826484) (lf 15637749925) (lf 15637749925)) (node (lf 7449862223) (lf 936825696562053132) (lf 7449862223) (lf 7449862223)) (node (lf 3260681) (lf 972881984928333872) (lf 3260681) (lf 3260681))) (node (node (lf 1695903) (lf 10201464856) (lf 1695903) (lf 1695903)) (node (lf 11215841098488869093392) (lf 112162400469046) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9076798002144061571270) (lf 8781587002582412951560) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3350935)) (node (node (lf 47832447049751) (lf 8634040082585348653084) (lf 47832447049751) (lf 47832447049751)) (node (lf 104466155454634) (lf 116555749425224) (lf 104466155454634) (lf 104466155454634)) (node (lf 13134604257418382426148) (lf 891794094777614356) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3375473)) (node (node (lf 6375612447) (lf 92366493745192) (lf 6375612447) (lf 6375612447)) (node (lf 98531217821735768159698950) (lf 116556286394452) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407344681134) (lf 15571025942) (lf 131407344681134) (lf 131407344681134)) (lf 963870385144250422))) (node (node (node (lf 79791760533807327459983364) (lf 819738701508034584) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 129205167038635) (lf 12080185396) (lf 129205167038635) (lf 129205167038635)) (node (lf 101553901283135817486237712) (lf 6493884492663606050824) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3277077) (lf 7305793463174249873470) (lf 3277077) (lf 3277077))) (node (node (lf 11879456909) (lf 94568469331996) (lf 11879456909) (lf 11879456909)) (node (lf 3691405347) (lf 100063612010550) (lf 3691405347) (lf 3691405347)) (node (lf 104576584825608357357961242) (lf 972858892767887372) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3293515)) (node (node (lf 119307817394325) (lf 1035913683719208988) (lf 119307817394325) (lf 119307817394325)) (node (lf 12819325111) (lf 128650914381896) (lf 12819325111) (lf 12819325111)) (node (lf 15638257863) (lf 7305793440084505690132) (lf 15638257863) (lf 15638257863)) (lf 3187075)) (node (node (lf 53328528793629) (lf 819749697698054188) (lf 53328528793629) (lf 53328528793629)) (node (lf 1663051) (lf 117655798022230) (lf 1663051) (lf 1663051)) (node (lf 111830139851395718072385586) (lf 7010555469509138186272) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 112159515148364))) (node (node (node (lf 1400971) (lf 83570937364504) (lf 1400971) (lf 1400971)) (node (lf 90673421238057828838834188) (lf 117659824472116) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14295916739) (lf 127552475807752) (lf 14295916739) (lf 14295916739)) (node (lf 3211553) (lf 1044949475913236548) (lf 3211553) (lf 3211553))) (node (node (lf 14161191059) (lf 7896026204447548293148) (lf 14161191059) (lf 14161191059)) (node (lf 99517816152213) (lf 8043735281518988918842) (lf 99517816152213) (lf 99517816152213)) (node (lf 6241820701) (lf 7305631306099873546252) (lf 6241820701) (lf 6241820701)) (lf 3359063)) (node (node (lf 102815008792731) (lf 819747495990444072) (lf 102815008792731) (lf 102815008792731)) (node (lf 6644359235) (lf 981896877006602316) (lf 6644359235) (lf 6644359235)) (node (lf 109412288167125515646877738) (lf 999883785980035094) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 981868290979348504)) (node (node (lf 55528357404707) (lf 918828888695078956) (lf 55528357404707) (lf 55528357404707)) (node (lf 8043708269824413548682) (lf 1035947769116541018) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7986798647) (lf 1044949473497317408) (lf 7986798647) (lf 7986798647)) (lf 9329049700))) (node (node (node (lf 139275) (lf 8634058094784834912280) (lf 139275) (lf 139275)) (node (lf 7449468971) (lf 837769591081353270) (lf 7449468971) (lf 7449468971)) (node (lf 119311307415701) (lf 972874285662470152) (lf 119311307415701) (lf 119311307415701)) (node (lf 3424565) (lf 1044957173300052048) (lf 3424565) (lf 3424565))) (node (node (lf 99516071190675) (lf 10469572636) (lf 99516071190675) (lf 99516071190675)) (node (lf 3557105689) (lf 1053944575440011322) (lf 3557105689) (lf 3557105689)) (node (lf 1585320401457348640) (lf 972885281047347212) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3424613)) (node (node (lf 18143888187405) (lf 92367030386728) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042054213) (lf 128656551526476) (lf 55531042054213) (lf 55531042054213)) (node (lf 7584194605) (lf 891817184522125334) (lf 7584194605) (lf 7584194605)) (lf 837764098019508268)) (node (node (lf 15503581353) (lf 119858310889516) (lf 15503581353) (lf 15503581353)) (node (lf 114912724033677) (lf 128650377511012) (lf 114912724033677) (lf 114912724033677)) (node (lf 14020074998952721350716) (lf 1044943976207532068) (lf 14020074998952721350716) (lf 14020074998952721350716)) (lf 6862891440528599253016)))) (node (node (node (node (lf 4630585349) (lf 7822194189957278826520) (lf 4630585349) (lf 4630585349)) (node (lf 97318121808009) (lf 7896044232040197341236) (lf 97318121808009) (lf 97318121808009)) (node (lf 16040730831) (lf 765696606900404250) (lf 16040730831) (lf 16040730831)) (node (lf 3195149) (lf 1044942877501194288) (lf 3195149) (lf 3195149))) (node (node (lf 1140957193) (lf 8043537106642709839900) (lf 1140957193) (lf 1140957193)) (node (lf 11216124826914795094032) (lf 8486457137089800208438) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1108007568621101254) (lf 1071984263790706696) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3211591)) (node (node (lf 84023517546408279848181766) (lf 981870488727535644) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4094124085) (lf 117655797940296) (lf 4094124085) (lf 4094124085)) (node (lf 1892455) (lf 7305631310497920057364) (lf 1892455) (lf 1892455)) (lf 3482023)) (node (node (lf 4228112407) (lf 6862999537914772619308) (lf 4228112407) (lf 4228112407)) (node (lf 127008023109831) (lf 14227898452) (lf 127008023109831) (lf 127008023109831)) (node (lf 1657386792662171696) (lf 972867689800564762) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 12214951990))) (node (node (node (lf 92919001391241) (lf 7822257240352062128152) (lf 92919001391241) (lf 92919001391241)) (node (lf 8633913991695816810634) (lf 918833286741590068) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 114912791199888) (lf 5903624711100845686792) (lf 114912791199888) (lf 114912791199888)) (node (lf 3277079) (lf 1044943977952362558) (lf 3277079) (lf 3277079))) (node (node (lf 14026940553) (lf 7822230220953321111580) (lf 14026940553) (lf 14026940553)) (node (lf 12148170899) (lf 12214730806) (lf 12148170899) (lf 12148170899)) (node (lf 122060489244874) (lf 738667307118805004) (lf 122060489244874) (lf 122060489244874)) (lf 3440973)) (node (node (lf 118757994471572) (lf 85769960947740) (lf 118757994471572) (lf 118757994471572)) (node (lf 12819292319) (lf 983112) (lf 12819292319) (lf 12819292319)) (node (lf 16040911047) (lf 8781541973183208931348) (lf 16040911047) (lf 16040911047)) (lf 3416479)) (node (node (lf 10625756950164884619280) (lf 7527109346167288709164) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 99740291233317385855918090) (lf 1035945569556414550) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1859795) (lf 7305766425083811184672) (lf 1859795) (lf 1859795)) (lf 116557561659476))) (node (node (node (lf 80999653353768227677749252) (lf 918817894384107544) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 95119232770189) (lf 98963563479092) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430134419) (lf 7674539163777948139528) (lf 14430134419) (lf 14430134419)) (node (lf 3408169) (lf 972891882009526342) (lf 3408169) (lf 3408169))) (node (node (lf 1220629) (lf 7822257242551085383708) (lf 1220629) (lf 1220629)) (node (lf 12148048020) (lf 117660227125306) (lf 12148048020) (lf 12148048020)) (node (lf 53332690001951) (lf 7674584201973245181964) (lf 53332690001951) (lf 53332690001951)) (lf 3391835)) (node (node (lf 120409073885339) (lf 837761894499958824) (lf 120409073885339) (lf 120409073885339)) (node (lf 15235326147) (lf 112158239883340) (lf 15235326147) (lf 15235326147)) (node (lf 129207851638955) (lf 127554086502422) (lf 129207851638955) (lf 129207851638955)) (lf 10200743947)) (node (node (lf 55528894308389) (lf 112161729380396) (lf 55528894308389) (lf 55528894308389)) (node (lf 1679437) (lf 14630649946) (lf 1679437) (lf 1679437)) (node (lf 16577650871) (lf 1044957170078826528) (lf 16577650871) (lf 16577650871)) (lf 819207))) (node (node (node (lf 385055) (lf 83570400690200) (lf 385055) (lf 385055)) (node (lf 12819243183) (lf 837769592691966006) (lf 12819243183) (lf 12819243183)) (node (lf 117112082825364) (lf 7674701293364533772296) (lf 117112082825364) (lf 117112082825364)) (node (lf 3178809) (lf 1071984269562069086) (lf 3178809) (lf 3178809))) (node (node (lf 117110136283283) (lf 8486421093999130017820) (lf 117110136283283) (lf 117110136283283)) (node (lf 1405152774043533336) (lf 12483231802) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 6913040483) (lf 8781541968785162420236) (lf 6913040483) (lf 6913040483)) (lf 3359079)) (node (node (lf 88521223397517) (lf 918826689671823400) (lf 88521223397517) (lf 88521223397517)) (node (lf 97926090784102505085681668) (lf 963886875201421396) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1957999) (lf 891820483057057814) (lf 1957999) (lf 1957999)) (lf 819754097556504628)) (node (node (lf 15436464296) (lf 1053936877919043628) (lf 15436464296) (lf 15436464296)) (node (lf 112713499443340) (lf 917604) (lf 112713499443340) (lf 112713499443340)) (node (lf 3219847) (lf 127557845680164) (lf 3219847) (lf 3219847)) (lf 8043483061248158040088))))))
set_option maxRecDepth 524288 in
private def p27408 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a6432846ef8de21bba372c6f10dc91b4e37886d28d871bc4361470b8e3e1c2a381c71f0e051b0638f86c08d5b1c7c35646f98e3e1be2305c7490c151c163a487048dff1d2437f46978d2e1c52365c6970d951b9e37387128d0f1b9c34346858e221a1232dc7110cb517f639c85fc8cbb1ce432e45f78e8e17da39ec7450bed1cee39e85f68e4f1cec2fb47218e8617da329c7410bed16de39385b68c171c842db41a58ca60692007c60b001d1816302800e8c03180400745fd8bfa003a7b0c0a700563d827cec307033609d4197464b819e00b43254f9b816601027aac41b1ea93d762f28f5c8bf3015c2fc469b80ae1a6a7ccc0bf1d493e5e0618eae87af01641eb407580a601d2039c05300e50f6602c83d88487015c121423d80ae08f211fc057047d08ee02b823a8483015c120407180a601c2745c0551d15059e02a816682cb01540b2416b80aa05aa75ec3611d793e5605980429ec33d8401a4f938a1a005a348c6130e6e1a4419946678e3e199a7c8c2711ec702b414b46618cc208c219acf6306693e3e27584ed1f1b116c26246958dce1a5235cc6970d71191630e87370c890496065812502313e2e00a83869f13034c00b4f8788563df27c2c25301463c32316c0bb0085021631680849f0703147c0c41b01353cfe0628b4d883a026a31ec485169918de79f8062844b0894022462b8e2218da313c02b010a00ac313862b0e6e1ca4309863d006a3e0408c44378b3610da7c0c20705c207f27bfc6070c25183601580510c1a3dd27accf59037d3db61aa8f6c8d631ce435843db80b20f6a78fc0851e3e046a350c0850c4e18ac39b87290c261a8401b800507210f7602c83dc9efb09f404d4f7b8b022ce27bcc01900c53dd6202802b06aa3dd27bbc02b1eeb0ebc1c94f719ee202127b9c6c7086d3dc63158615007118c631880849edf00ac094811a9edb15441e04f6b848e0a5a7adc1291eb53da631380849ec73d8c04247238e7e1c8c2db4f678c2a19ba7b2c18f06653cbe01586190c823cba7b1c62d0d271c4434946499e4619222ffc00f010a17fc2fe46a78d2e1a9a79fcf3f010918a631480849ec33d240dd4f5f8c2a18827aec4c7089a137425b422f809e08ba345c73f0d153d6e01580a7032606ec08c8f599e4619627abc0bd00893d5629b83a680df014c05b826100dd3d4e0e581869ea317dc396873f0e79184630886d29db309f40fe46df8e7e1b7a397c7310e5d18be31780848d9b1cfc36646618cc23b6414b4f4f835a0d0a78cc0b51e313d3620f809a9e971cdc3304f498cb2185639486149e8f04a40dd4f45805a021478f81208d131d243444f43812e0d0a30fc7390c3d3a562db85f71d2a1c82788c5b71e221bca7a0c3751d853cfe31387370c393cf6029806e8c1b1a9c042860d0c613cee31580849e7302141c9862b1e6f1ca43504f3586aa12141cb4f33805a006404f8f31825a1ad2301c0cf1e3917ee01680a9041e04b404286270c5617ec30186130c7a3cbe01a800302313c6e78d80849e5b017c14b8f2b8c3e1ce43364f2980b23c9e20c809a9e4b3c7c0424f1d9e3a0212791c7290c793c860568f0c9e3f18f4394862a9e3b18b431f81189e3718bc339c29d0c1318243394f1980a6060c03746398e6e18e2784c02d003a029c09486b5806a021478486128d3b181c32a464b83320462323c7390c8d181e39b869c8bff1ce4314400782a2191c32585ff0c0e18a435a8085000e0eea78bc0ad1e2b06ec0428f090ca905a602a81689e2718e439b86128c671ce43194f118e921c82383c73f0e0d3c3e05781ba9e1b0a5c785c0850cd63c2639b86269e0f022c1a14f05851207f238ec28903fd183e307871c82db01540b64ee3886a3b8a308c6110e693c0e01f81429e03173c2f046758e7e19d277fc1011dfb0aec16d4efb813213b277cc1011def0af416d4ef58206061a75fc4530946040c23d46778bee3afc33b4ef3857a3bc608282da8e4b1c942db46cf8e621b3a36ec7490db93bbe2db86e10e621c9236bc7490dad3bb611e831a9dd71cc433b4ee9802a143a773c5d9022a121a34dc285047517e6141823c86ff0dfc007869b0e6e17e2772c3cd07f13b8e2f084f5088b1cbc39886ec887710ec04684449dc3172c224846a9dbf00541c14edd86320c7402b828504793b6e16b80d5021114a629485c49db31cdc3354ed7811202342754ed58e6e1a42769c08d012e0742768c3a30bb60e82767c0bb026a010a766c6a30c7f1c4431f4ecb874614a429985c49d930af416c4ec78126005a762c5731d87172428e8ec18bee1bdc75fc7310e813af621083a09d7710ac04d4eb98b7216fc24d4eb78356139a75ac01506ba0d7c08782d70b893ace05d813b00853ac609b84ae9d5f1074221421f817a087c0224ead8446011224fc2810b31126624f85bb09313aae20e8443011213aa754c1ab03a13a7602c835b1d393a9e20d84e986b20e8a272c4e9012e1392752c41b08853a8e05f80449d4306ac20e84ea9d3f02fc0214e9d87e210641eb4e9b88360e8274cc4b51d2f17dc36e8e958e921cea749c72d0deb1cfc37a4e918bee199c38f87429d1f170c2dd81ad05d53a362f284cb077212e2745c0db02cd3a2622b8459002d3a1e14182049d0310bc7404e858aea13441f445e18b8e1782741c431086a2d7a740c38f0765) (q (ReplayFast.packedGroup 6 0x134c19085c70bce15ec7fc50bd8e5a178285dc3210b8e179c39a873d2142174c2f050b9870e0ffa85bc6f90cf142d62808516a1671d5417a8794a1630ee425a50af889611b2856c05900aa42aa36ac67d0da942ae22a84c49f4b006401a45278a4e17123dbc7210c1e1672220c7ef0fa2024c043805300aa1edc22090aa983f179c02b8055061e307c7d250ab8866017466850a98e421be428a50a78e161552801d0030aa942162f3832121091f9e85385730ada1f9a853c7d50ad61f5a852c1e904d1428e3438618a14315ec3cd509f88860ff27afc05900aa3e3238ac019006e3d7c38a509d8396062284dc05300aa062284cc61108d9425e02980550315425604980870885401e8038652a12740cc23550918b8e1784396908f8dea1c342d58516a11b0a0c0ff508b9e260462844c27d042607fa4c4c98912f60dd44b8508788a611e424d849d084e13a2842c571045a1c9c3448308a107013c137862ea103085c0ff507f819e3c7a207c051081e1bc283ec1ad0626059283dc1ab013541e621483a6a0ef09ec12d823aa0eb005482f8e89021541ce2b9904a892b117424a83650b8941c622d900aa0df140428d506d87c60f846574fd99fb20e42007c6b9001d41ae06180b5196941a629f820480bf3d7c02f50678dde1cf2832c057050a026a831c0cb019e328a830c0d902d93c7e0168f1e829f06640a786490235417e28585dd0b894176046808b0b2d416e154806b04cd08c613781d3048e08c282cc48d20af109c1d3504188424102792c1931e4a047a82ac3130d35414e19b82c1062d4146036818ca09f10ac24f504d94560c944e4504b89fe145a824c44908d9411e08082daa08b034c0b2504388aa11e2820c361074540fe37b8708a07b01b4135503b83aa0b6281cc3f3087540de390860f0b4140d605c8072a0671b4c39e5031898e13da817c45508f53fc62b68ff0a05b0af418e502b8d9a1bd428a85b108d540a622a847ea04f0af416e502580da057c0c550238d7a1baa810c5df0941407e15d9014a03b114c23e501b8e421c2c2ab501988a611ea80bc3cd098940562ef82eaa02708dc18e5011879a12fa807c6eb09e940362ef84a30935402e0af84c0a0131b84803c6cf08d940160f48fc087d710cc2ba83eaa0071c14393500188aa12fa7ffc10705b93ff6344864c9ff708dc2b14ff99ea217827fbc237062d1b8e36086e29feb0af418b4ff385660c3a7f5c05100963faa7f8c051009e3d3a7f7c10705bd3fb639787089fd710cc1f54f4f8a02155a6d2c28506263d3a6bec05108221bc26abc053016a026a6aacd55033235f26aacd571aaa06846d24d57833e066c0d18d569afb06740cd8d7c99df02ac04f80a919dd33ae1c98f7f007112ee139827919d5124e21381a7092612ec2734fe98356030c5a64fe7805a12143948ecd02413f96010802d01423f8c092861d8c7218727f1c17700bd3f86138832e9fbf14242b04fdd84e20cd27edc01f075a0e4c7eccf7f006d3f5e270845b097d3f5625d8e8a9fa70b9408c4fd181b20af40b24225817a0892031c0a5004a0f9c0314fcf82ca05a406d84be9f9b0d941b185c49f970fe403943839d0a0e0a7e4c41b07453f1e22984789f8b1c4437084b49f8710a41d14fc185760b6233bc67705a93efe00c83b107ce00dc7af80609f7b0c1c0cd814e9f770cec04d46238c46017a13fc27f03623cfa31ac1b10c693ee6085811101aa0b627dbc5990b2e3ed628485669f670d441c84fb1804e0b440784faf9d0a0e1a7d6c42b1f093aee1ac83a08c6b0a3475d462180be03c431a86209f5710742764fa985660c227d3c3e700c13e9634487269f470d6424683a09f430d641c14f9f890a04827b9c6f11ee53e1614685988c57120c27346058c5618127bcc08906853dde2cd829e9edf0d441c94f6d9d82146a330c04f0cc13da605980448c47188c32d81ba9e6b0d641c34f09809e091c7844f33826200d2796cf1300693c260e986609d0b0d7c1ae85c48e9300d4789864a8e8f1cf437784f48e8b028c01182530e7d1d0e361873c8e8304a4325400780a2001a330c26f0cc11cfe0258f2c8e77012c7c24637809618da306c40d0c191ce60c98f088e6f012c799473180a23db2394c40f1e6904960c981248e4b064c7b7471f880e3dda38ac04b1ef100e60158038806b00ac01a403b805600ea01bc02b006d00f6015803c8aaf178c2ab45558bc615522a9c5e30aa512d62f284b48a33172428c451b8b92146a0a7c04d029d018e02580628463013c1184151809a05420a9c04d02a50e4e017839280bf012c02f43bd80a20ef21c8c02f07210e5e0178396872b00bc1ca4121805a048208dc02d02350476016811c823f00b408f4119805a04621ddc05107750efe02883be80c3012c030406580960192389c4331d090b562e682d488e3172c238446f8b9611ba236c5cb08d90f0602883c08613179c18444b98bca12e225bc5e5096d0c3e2f3830e861b179c186430b8bce0c2a235c5cb08d514762e4851c8a2b172428a45178b92145a388c7310e491b6e39886da8d571cc435546f78e621bda386c73f0e751af639f86bc8ccb1cfc332464f8e7e193a300c7290c011a0e39486828c6b1ca431a46f18e6e3da2357c7370e191a6639b86ae834b1a640d2468f8d321a3a33ec6990cf919a634c86688ca3) (ReplayFast.packedGroup 6 0x3bc5d551418b8e172c527513f834e026a470c31f064e2382792c02d1e49289e4658323144d44f681f8516a27715ac5fe513981de24ea89bc5c9203544d6022813ca2670a0c121501b8bc615b4280901a9ffb3ff40bd5131981215cc5fc4a238ba62872463ca230646231a897c5e314dd1e5626c87948e7f028c39f509d815642727bbc0b11eed19b6251866c9fcf06847f3460d815618325fbc56d17ed39462168e509e67006c7994ccba1aa398a0cec19d19951f2e2b687ca9fd706ac276414f819e053a7f1c0211fc53f4e0cf8fd29f7f15d47f540a5814a3efa398c40d0e611ca60178728a1e706bc87950e3835e438a030c02100c141be2b6906ea0d30a2c834512d899e4122092c02d024944ae29590ec9fab06bc7ea4e0d850608ea705ce0d1c160eb46395125a24a01ca1edc3db07b21154894c35b08fd449e1c28478a24b022c11e512388560a1c04d4fa3884e3e8a890c43309e9447e2e685e7063e1c8288ec1e104ad446e0af90fe8d431a84000800b1fb144662b98514a22f0af418c511584263b62889c2471f21444621282870aba1652887c42b036213aa5fbc37b20dd2dd68878b750aea15cc5b24b75a21e2fdc2bc8b74a21f15ac2b7856d16cd443619383291349442e2ea85d1180d4426443885f06f621a2883d1070bbe177482b5107884e17147e6853b074539461d78e509ef73dec59a51059936421e8438e6296db0dec1bb896e965f2db41ba8b2e80bf006402f5103816601c2880c22104b607b287fc455098143f60d79044a1f73a1400b50f986b23a6a87bc83d10620bc444c405f813e017c01a50f58266029c01a50f3884612f427550f18a1a0f2c2b04593803602a401a45918b2202642c950ef846e0992876c21b04fa07fa68cc64902a53106620812d1a3143ae3048296a1d315e428a50e78992112c23550e58ae61672833d06709f5438e25e8166a1c3064c0568f1e8c47028431150df890a046a728ce5107623982030c17701420182322c0290c89437625784ad21b7114c23f50d987563142308c6110bc1435e2e185bd094143561d68e58a10f0ebc739466d8bbe421a32ec65d0cd9334e0af8cd2a1a7132485750d18d463cdc31f8f3b0012046a867c5010ada145a866c5bf0b721272865c4ff0a2943260c98ca0a18f18e408c50c5879a1582861c06d080143061aa83baa0ff066483f50bf83c215ec28e50bb8c26181c1c850b38ae61d527edc3af1939311e1a88fda987b04ac61e4c3f988e049c61f4d15826604c40968d148daf1b5c77350a18f76403a36bc6d70dd1427e10c8040a13b185c35183af0722001401b50858aba157c2a14fe1832a3f827d3c24319a70b0418c4645814a06740ba84b31f4e19146694fb588f2043278acec707453ae629b90809b43163428485429b3f0fd46b5c35b07ad354e0ca8f1499a703340ba8150999712cc0a94cc5816a05fc79e4c1f86d217123f5c0870fd30d6c00b47d7878a3f5a3eac7210e16154a3e9c72d0dea14523e7c4530bbe17123dec5790f791f2e1bb87c18a0214523dec3750a291eee2b984cf0f730ddc815479d8b6211a428d479586521e523cdc07303111e661e683fe8f2f1b0c37d47958afa01743c8c7210d820fba3a1c3c707f90b7615f80ff05b91c4e26887430e251e0e03682668eff016402b8fb48efb02440fe471b8dee1c6a3b2c10103091d8e029805704d106160298055039606123a7c70d0b5a11b20bcc1790f4d110602c805307f905e60bc874f0ec61dac85687cd0ef6014c02a84410eca062c08181070eb60bbc3c44441829a11023b5c093010e0164029909e8ec705e43bd83210fa21d3c15a85e70f7e172c267876b0fde15dc3be87e90fde1f4404980870886015c3b184350f611df602c80570ace13f42848e950bae1f923b5c05900aa111c22584c50f991d8e15a822d210a0b946b5475989fe172474a43e387c6332c1f08cc487c70f8c1f28d828eaf10cc3a34755a0ce13da3a7c79d02f305e43e9474d8aca159c28485988ca31b4c23541798efa014c02a81790ca21d543a6909d02f21daa3a6c74f05ea1d323a7c05300aa062c08382f505e21d3a3aac6510ed61d443ab84cf05ea1d523abc751213642cc0da90bb0da61bbc27b84db00b2014c02a82f50316130c06f846d08961d5a3a8c05300aa4272328c3210b8e179c85087630ca21e54267873d0da61bbc02980550ea206d40c44751899e13dc26d84cf00b2014c02a818b0986037c85787988ca3014c02a81890316072c083875105f61dfa0bcc77d0642171c2f384d30f221d6485087950bee1c9c85686510dba1e640a68f5d0f2e1e0c269816f011e021c02a875103a206e40bc81271aa51e0e029805700aa128c6698da10496093c6d18d9f0696087c0a147598f221f04856879b215a1f3c3be87910f06134c19085c70bce1d642bd87270dba3d743e490ad05ea024c047805900ae13ac3b084a31d72159a3c1c5c709a61d6415a85d30f0642b43f583210af60ad41168c1f0f3705343e747838642179c2bd872700b201543de822d0a02307c305814d088e13143dc4759856a134c17882f50eb20c843dd87d5215a15c411687cb029a307a3acc05900ae1eec3ac87831de217042b347918efa134c85d86d30fae16a42e9846b0f360ddc3c847d78bce134c19085c7217e1f5c2bb8ff8a17f))) (q (q (ReplayFast.packedGroup 6 0x49e61b683fea27b14042cf824904a244f4937527797be3d745e44e979d2e3d7293ac4cf13c149ce2678906a4e3022404b844307ba0fe2937c5010aa93bb60af900b098a3bb491d526d8bc63b043e04b87899e131c5c351538e361682850c4352141429e3dd91528db71c8428090a68baf141c2eb85810a45121e36d8486a4d7108c27350ab82be42aa934c3b907d1499e74283849d2317248d549d99d222762932cfcd0751498e2e49190a1cf0dec8739261a2c6147292fc49b093a109c275525d821a061a92dc28b03f9496604684eca4a7057c9295257812e10f236bc6d709e91c5e38b90d2a4ab11742e25253857a3b72928c6dd096d1c5e06f82da8dff1bfc38b524f89a2133c51c524d8e5a490a925c5e318191d3e26784f50dd61b343a74b8588460f625a9c0df030d18462e886111dc118161b98ee08573178c38642b7885a136c27a40f185ea11b415c82b70c0a03c2331c0ed21a508be0e986010cc608ba5a0cb5316812d0e0c3818b016a01ca5a0cb4309a2131c5a04b439686132c5c252498b52424a923cb0109a22c4a8fec5e323f92a7e2e985cf153d49161498254a487288c2f0495d85e225725e8c4cf09922f42920cbd108962e5a91fc41d07f13bb60478eeca47b0d2418c523b884613b291cc435201d48de7398ddd09e239ea91ad215062d2e2e2638b8a971b133c2638b8ca01f131c807481b85e2206a55dc5d30b9e2aea919c433086a28b2807cf5d09ba403a918c5070b02155250bc5d30ba2285a917c5d31ff1479e23c91e708fd48b62a181f70b2d48ae08382daa4532974913c4dd14ad489675f9188a4470a3c1a6522184f602dc15652178396063490b8072a43f3ab409e521d86320c6c02b9214a437015402b831aa43327d47ae89eea42f02cc09e5215858a005a909c5e50bc62f6a908c3ff0172110a553c5d10ba62a9a907c36b002d1d5e2688756906f0bc441b520da3ea15c42b58a10a4170c94509482985f620a287bc2fb21ed482617d8860a3cb0bec4494603805a180a5d8c8791d7e2ec2811c3e9204613d2604d1e5181145e675f9178a40f0bbc43c487785f621da8dbc103236d481620f8442a4073a2423f4eed812a06c4776520185e22ac28ffc2f1156520de17d8836a3fb17945ee4c09981215dc5054b89899e131c5c44c1580ba30528fdc1e11d851b6e36d86e0a3f3051c5b251f78ba62af24dac2731e191996332872c9047208c17a89b4a3eb28342bd8bfaa3e70c9445951f18b5e0b528e9c32503c2474a8f7c4d3119d47b6022814296af2d5c26584c716bd2d5e5e884d116ad47ae77585b38b660b528f4c3251169479e08184aca3cb15c450951e397c2131c5f851e1816e3cf248fc91f17a21334495491f898e134c48f4a598946125a461c8c3118a133452c48c3898e134c4614b59a3c2131c2688b58a3c32d842658bd2a3bf10bc27a51dd8a2e476e74985e0a3b316d428d51d785821f3a7fcc5c71ff147562e08316a3a7194c28dceeb0dee0b548e3851aa3a30db423f51cf81be05ea8e5c45523953c6678c8400a39b176c2e251cb88f247261ad8384a38f0db406f847e96b7298426988cc92032d6c48084d112552d6e26c84d316bd23f65ad84d109a623f25adcb5b09b2248a8e1d1c316c2471626c892ca3871344269890295332f942688b6a917b22f451e84d9118922f626884d31179278e2e68b9f235627aa4f0ca99098e2a6a483c9e1098e278a482c905098e13344834905970a134c48251c183c226d28dfc377237b19443e051bb86ee1f2c328c6510df546e622584491761247626b891ca36f072c0c651b585e22ae2584c37b06ee2c225e7c4c9099e2f3a8d9c57906f6424a48ec4c9099e24724d8c2f1136146c61bd902aa0df0c940f086530dee41bc1bb8b3ea35f0bc44dd51ab864a46aa8d6c2cb1d292d4e26484d5099e2d4a4a8c2f912a146ae0f09190a35303ac418509f817a427a80dc5e32035466e8cd86faa34f077c4a8501b89aa406a8d2c4cf11b1424e2e59092a34717e4829515ba2b60b528d0c5df0935467e1788aa2a0370dec2b785cb0e7a194c80d86c30dee0fb41278bf6a33b0bc455e4c1f86ce307a748c56d1d212d961608337063127665b2857b0af227625b2c9ff0afa2d92748c5710ade275a47dce9104ad23e647d919d11f21344483519d89a613645a148fb89aa133c26b88faa3371b4c238436986d2143a8ccc227220609aa8cbd03308e14656160905ea327170c18c51918bc614042b6918f9d82145a3eac5e30a0215b43ea518d8832110a8c5c5d31555462641882f51439461e02c8017021244a2222c4450bc13e2602c847908f60d6c7c4515fa2be29ba8c2c25d0699460e2e385c914cd460600a824301320f728bfc1cb20a1403e36f900ea2fb0054086517b85fa20c28bcc87905de2aba8bbc2a504d545d622e8016a2e711c423582d10f393d3e2b68f4ea2e3037c828516f8386026a8b6c5a70bc145ae0ab8188a2d3110c0618188a2cf451c4679165864628aa8b1c6d30df545861438242a2bf0c9c49e515d864e250a8adc5b508d945660618442a2af10d48334939864e24e28aac70722a71c642ce515181de03b4404514f88be17128a6c45f20411ba636e86e89fe70c7c7f9514b855209aa8a4c38f0a41451e18f832711d51c263848556a28b0ddc7705143927e) (ReplayFast.packedGroup 6 0x28ce0f081df129d28661ac83a4942f14042a949a185e226824d8c377146526b68cf8a50906f178c5d445ef86f617ba41ac5812291206e50781e114e11cae928872684a309442d046d9811a13ba2f7c377161913de1bd837716050abe225844d170109362c0913c81e303c427b824d05820af415744f7a34603c412682af01e209348238ab905ea2222157d1b514d1093660080f1855e03c41268bf087b7132455640f1849a03c416091fe855f093407882bd14c50936078824d055e0f6c160919c87b7093460642af849a03c415e8a6e849b03c416082af0b861b642f7824d07b613dc3958ebf10351cae280856d0bc620dc2638a1889ef0f6c12686d901e20b0415e92530b920bc493a91aa87b717bc1ed8ebf0db203c416082bd23110f6e12686d901e20b0415e82af0a02178c2e48a5d143a294422585d30e464932126c5ef0db203c416082af0b86057c83884c509c209341ed80df09ee3afc40d856d03c20c9416a86790df242d227bc2c1057a4892126c0f10bde41c427084e309b63d7c36c824d02be170c26283b70ada178c16082bd058a13dc0e5818701be46bc0af85c3098a0b0415785c903c20c9417882d50cfa17dc26784d124fe2a3227bd25d036a0734395883509ee133c40f48358dd61c1c7a7822906360ce404d472b8ada178c2e483250eaa133c17882fb1069093607882bd134e03c416082bd143a03c415e82c10db217bc38891891ebe0bcc0af81cb030e037c0c485c3098a0edc15e8a5112aa49fc5238073206a4494539901b25160aac219824d04a23812388c4cf14a117be2f780f10b863bb436c82c1057a494c2e48711098e46aa388c72b17b917be07882bd0b863bb44d682c10db214042f182af0b92297450b8a57089a4624388810303961b842f749ad81e21b6416082bd055e14042f18a170b92295c52884490e4642f241bc5c923a51b664d688370db241bc07882c1055e170c50985010ada178c2e481e1064a146c32984c722f126b607882bd14e920de83780f1057a0b1415785c32236057c2628a75076e136c856856d135a005c1e489d3106e27724d6d0ad0a0215b42f185c903c20c9428d865309a2005c1e48b7c906f13441ba842f20451b6683785010bc603c416082af0b86172477689ad137227bc4fa85d909ba113439187110db21b847739219106e209a4d6c5c901e20abc15e82c10bc6140483785c31dda26b42b682c503c20c9428d8653098e2d5c3e68aaf002e0e0423f8103240d26b650d8a550bb2296c26e844d0e461c4436c86e11dce3d744178837828e121e0818f5287b711fc0c583f507b503c60788beb234626b44d88ebf178a03c441b8486936348345e2848701e2468c4d881e1154e4a1a5e2c0f117e12ec62ed8ab18b8a278e2858016935b03c45f589ad090e03c42e489fd250246aa4d6d06f01e2057c5b291ff090d21de0af831890570e0423f4487890e03c453190471106468c17a8ab2890f03c4530922b20dd03c643b848710562ec407889ad1d7e47924d6d20d141a131c2f285c9064a0bc439e86e5178a3d748fc8abc903f207c17a89ac90370bec40d4877890e20ac5d889e310ee468c9294877898e3a42243c9e3090e29ba2f7ceef1eb9121e4158bb113c603c443b81cb0206061c0a38ebf2346489c50b85010ada131c2f28a57089a121c2f78ff890ef468c43b4aa5a2f6255243bc9e323122ec2415c82b01e22a9475f927d176221dc8d1882b24fa48345d88a1993ee2ac42e98bda9057468c4f18aa524fa03c475f882b17620bd450c4bdd8ada2f6a552c9e3176203c4552920d14ba27dc5ee8bb303c217449434bdb83c24a1a5d8c9e320de2ec48d18ebf158222641778a7497632ec48c889e317b62d940a384c70bca17245e58a751d2e284a5edcbb113c63b7453a81471796131c2589191089a2f6a5d8d06f13c640ec93e8a5b1762468c5574bb189060bbc5d8503ba0de2f84552c4551dd9278e91580f092a315b4943472b8ba2174c5524717889a4a12078d06f13c640ec38b927d01e10df64a889a681e3468c94491fd099e171c0b7850124a646ac52e878b0f1a2874921844b0ba61cb439591bd0c161b341b8837d01e14a3651b82f115154a2655e82f114dd494e8d789a6a3eb29cc1788abe92bb25744aa4717a076278c83792530e2d40ee2b691f48e2f468c8238717157a0bd44494717a346411c81d8ec903aa42d437d86d30e2d40ee43d82f51561278e8378ba924fa2e3481d89e314a140ee9448ba923462a8c2e9903b250d49f60af8edca4830bd4436506f98022fc45098baf2482464426785c9249629d48378c0ca4832ebc93e92532482494c5e88be923762c9293ecbaf24a649f2945c37b23362fda93ecc0d17c2112c26791bb167d484e22e905ea32315ec2b68a0aa27b15ec2e4913d0e1a1c9c8c887190e0a167c123926ea27b44f438c86f50e0e42d4126926e97b7484c2e4927d0a02282c5ed8e97864a3a5a93ed27d064a486494589b8a4fb194c39e927d0dca3d74557528ba4fa1b825a9c14716a54a262bd856d13cd4a1e2f08e9321694a162ec811509ba121a8d3c1e1234d4a0e1bd83771615121e24384b68dc71b8c1f4528197a613245cc527f8792485293ec2b10bb21c42777c147030d17be2f785ed14ae28742268f5d0bb20b8c77751a7a34e269a93dc43320cd)) (q (ReplayFast.packedGroup 6 0x31b46198247186d31b6125824f18d94cc61609226a05b016402b85669f1f016402a84c30126023c02c80551f1d31c623b838698d7015c02a902c986b30d4635825318e14cbe8208fc907f94cb60f4901aa657005423092dd898a4b7425f51dba3b61f02994c911099e24aa5e9c4d3099e2422490c92109a62f4a993c1cb02064142992c2c502194c8e11b90ef04d202dc038532183d2099298fc4f1032e06fa146c28d0ac54c760fc8544a6373a4c8395319897a3ada3cbc57907de1e5c28e531782be2d9298ac23720a53c4678885149eff3dfc01d531389fe42a2936c56d24d94c4648880ed119905160e581449117222c0768a6a90eb21d44414f0b81623c2a987c2b3045a0c3a986c2a704d54c2e147870aa6133c1417385c4a60f123475e530581aa005a981c45508f643f626290fd097d09561908254a60340ac85e52ff81760742942d285002d454e2b9820d041e454c28e4de5835e379232ec02b005a00bc62641e7815209bc0e9801d048e082c14b865d03cd4bf6970820b1ecd4bee22992f98bbe1272806c45320194bde8ed87caa163113485852f5846e0c6c18b85c101b2438c2b352f381a6035c26052f180ae0a1c7a652ef88360e9a533c5cb09ae1c320edc1db03ba299a3eec7dd0ef607843c452e1803a4b82976c01d006d314e095813318a54bae0098384a5d3033c08d52e781aa0422972c1ad06263f3a971c4231ad53d260c88f489ecf3d9c14b52e1841600d296fc1e1259527362bb857313994b760d78164987b04bc0da8d1518793c2e1398f0b1eed4b6e6558ca71e1232a296cc01507093d660c98f5902314b5e14181fca5ab10841b083a8a5a7086402252d1882e102c27a503189ba40c2967c4d30ea94b3689e801701ee0b6a8dec2bb23794b2e2b990918b9242442d385a5231d4b260838efca58f170c2de849aa58b0ddc961d1db0a394b067448478a57f071c95ec33f06994a861ea84bea2ab072c1a6506786461c32385c5010df21c2c95085168aa745542a941c382063afc0e146db8b921b6a237c5e703720c8c83342d385a611ba24bcfe90836125a95dc239046603c2793c1a700aa030c79352b9834e059221bc0b1086d3dc60158f70a56f14dc27452b583d63bdc34d4b4d817e06c45a652b380ae0a0c04d4f9f881a0d541c8461d83423e7a030c0610c3a04921f9c0b907e601c2853c4350ae6429a958c4d31dc54abe2848ffa8e2715d438952ad8396050a8c9c15f23254aae04f80190e9144862689120a55305347ae430b85660c7c1854f49814e06ec7a48036a54f0eb472b52a589ae11c294bc72d06da4a5a951c449213342642f052a1923a07541148264a53f3fec11b91d4a53b14fc85a529b9dfa07ba7bbc2731eed49be03683fe942f15b450b491d8ada49ba482c91d120945862ae91608f8315b43e04fe381423f8a7dfc4d11f7d460e2e691829ecb09e47b250b38b9242ca78ec02d1e393f760ca8fdca1a300b4868509d8762007c01b4fd9825242741d7863f0e4a00340018fd8a0ff013483f508f8b92423a94cc2a90542026a76fcedf02154a5e37a851ca52b07a416c50e58afe4392302c4d50c093d360618f4ca52707a4764529184d609a41508242a297019c8a5528f812a025c2cb528b80a601641ff4ccb9996326a944d0411f920fe2943c49d1c42126a942d11b22dd4a06252813ea4ff16ec2de80dca4fb117c06e5275816601ca92ec5c10b720baa92bc1950c45495629e85c4a4a712fc2628fd7035e026a923d247099e1354582445988aa11640b65251831a0624069810ca3570b0c0b64f5f9ebe46ac00b521d802e056c90e524d88ba0daa921c5df24a9360e8858d82a4770aec82f4255845a0952915c38f17952be62f385e315f12b9e2f285e715cd453e2ed914ea44f015402b831ca0e341c45cb84d1169141c626784d516bd37a68388b9909aa2d823f4c0590fd137960d8831899cf133c4c64ce199c2381c678824f1bd13386670824704a6339a670cce10496379274bc15d1d2d09ee13d823a861308b41844c418112495a098cc410262049c62952259516486617a8858a3f706b40b64aa5a3f62a92903c321063e269a8fdc2f905f620627d4c31f1f510a161428242a3f3041c23f91e58b860b6a36cc0890db1474e2bf8562a28317348a051bd8e3a40528d7d23b0989388621383a29c37121483f4c7598ea386c1d68e20a357118c0ae91ab170b2e1426251ab897e13041ec815d1d8d467e04d815989c605642605179802e44f48bc519d8bba446c2e2519186b23c528bdc35922792e365c69280a2f303ec16d4fdb9cce3f6c73b516f8bbe453a8a4c0fb002d44f615f8016a24b27f44fb84dd13e1446e1618016a16b0a2c0ff43079c2239241838dac838713940e184eca0e3133c2688b4a838705640e18186a0df177c22f82c30b8940ee744801701fa11ea81ac18d0316070c0b6502380da0ff280dc10105bd3eee55d85e090eb21ec26e88748d4300bc3504f5382b2131206ac0d501ae1712777c1c922dd1d3e2e5874e9ddb287417989549aff10bc6bf4ee780ce062274bc463098138162ba8ff89b07173c5e04d7f86e63952625c3391f75127e24f8f8506992f7603382a904cd2f6e19291fa978b0ddc59d4b5788961324395423d847a3fd2581cd8318960ebc6bf4aaf8ba62afa556c15f0989) (ReplayFast.packedGroup 6 0x400480771946069c6528129006a184c31c8fd28d2330c40968c31195a09e43488ca5034e06ac6518cb9082e3c4c00e8ca704264c7c0548caa9e2706ac65c841704f2081c016818f012e022435a80ab1e251a466188cad04f2063c0538cbb0436085c6558ca725c20b943485111a67206c465c8417035a328c0269063031e025c04a8c31014e4dac70d911119614dae1398f86a6d30b849b3c09503f94d961038c3107824d8e94d935ca6c31d04651535fa2de0e829aec1b5222a0d3298fc0cf009a063c1728f1c868344541a09076a223013483f86270906007c75d8caea10710a41d44ffd84ee32f41378cab26aa1ce27b2c12d194119361378277195632f4274c0c50873107c7be43e58d2a3d921e0c20d194d0d4e103842d043a086c10b8531186232ac6778ca7003a0d4c65883af080e3acc30986171e96181c31c86990cb60f0421c842b194a32e4099931e878332ac14585950a9e08c46548e8722220b8465983551f3e0f042588ca1090630c409684850c9632e465181af09cd0d4e00e8531085a10a4274864d195e153c1d88eb30c263d2c34c82311952444465983e5080a0d4c1de4f879976086c655464d851610a42ca44f399560cc605e92d282f7420c65a817b040e08247ab8caa82f700bc1ab8ca5032604ac20380af05ca3ff47c386411e461a543438659268e0bfc0df81bb059a13cc0bd804d010a09c413c8cab197a08649aa90b482f705ec32686891fe60cc27c3c357194a064c017811f0232121400490631972021402a81af04e209e46558cbd017a3e1a7fec357194a02bc09581930c7e196c08f811903761214064906302de32e48718cb31e1632ea338c0ad04e20b940ea812b032609141318f91045219bc33586711e461a0c76a865b0c960bfc19781bf03760b347f984d31ff9420e05f832b21054d6e10c834ca1070d5c969834c8d8f0b9465040b18a3e02c465a8283195209f4655828b197a00b413680990116420c9a386e71e6e162c2a88cbb196614dc658839706a21b1c21f40b1850632a4027827d19560a2c65e802d04da02c420583ed8b360fb4318534d997a022c2058417196a3f667578cb89d973b2c65d4f13888632d239cc0bd186200740608ca5018a32d404e808b032604a439c8405080e32cc65881ff040a4b5410382e1090600d478991a88e73027405e8c31018232940948193003a013c046808b1fb232c40ff8205040e0b8401a87390c2609d431c8cad023e0b9c174848324c93f660608ca5017a30c40948193009e00ac0628cb5013a0ebc7ec848525da32e430986150de24d1c13b934d19594d66137824725f94d5e14480d926ae17148b785db04094d5e00a82890a7208147e18fad22994d562988cbaa6a702f404d470f85c21c3c6505351860a4d3e0b781648d2706540278275010a354c349816f1f3a0cbc651830502c94d1e02782751e754d0e8718ca2a19300d400f80171d0a32ba785c02f080a01440578f0b044a32ac97190c90de219543359347268a10d414f829d041209142fc8ca69e1702bc017840500a2089465592e31e16432479d45978856165a785cf371f3e3c2c9a18cb89e174324785534d9f5a32f2785c40506aa3cdc1c9851f1e16329c756cead01164cf2785c02f00a2101414783551e6e0e4c28f81b504123c2c65e8fad06994d2e29b9058a693014465d822519564b8c6098ca5015e101c01781970de24d22971c26d04e64b8c65e5349982632942788197197602bc32a9345268f08740235345824606fa21ccc13195602c4105801d0072186c36586190c12184c30384390a3e4d0465e842b084a32e46598f9f2687121465053419956082c05882730a5a166c846829b1eeb091c6544439880602c47ba8cb3084a32f42cd8249849210e299fc53719754cf610a81fea6773a8c99cc21d19754b8e298821d03fd3dce05d80449d6702ac01c4c13875e304661883579d6632da124c3af082a1c7c7ba8395049232cc26f835719711c3e095864a8d8f0fc4657419b8346066c65c84bd19451aee0d08ca087db1a5c2c44357880e0fb438786af1e6e1b1c1c9843706a20f7c1ab8cae87db09cc2cd84070b110d5e97184bd194606646504249801609cc2cd80b1080e00bc3188f730d961a5c21c858709a20d541a88357001602c4203802f1822304c2b783ed0d761b0438287210aae092478d45f9842a07b2296ccab197609cc0588207075e166c2038217194e007401c86130c321abc304829b048a091c65485f90a9e161a293c52d0a4d019e033818c9e8f040c8224c879e8e321c1d78e549e8f0eac1d68c929acb042c77e4cc3841637fa248c49109161712632cc65025a356a292c4ff0a4932fe0538f46849f32fc1278247198532fe65f824b1ac94cde804886ca66b446c80a4d418a7e41e21f2d3351a820f9465a533587ce0f8465951a98252047a38ac09f0e294546846908904d140268a891a9119d12d622590090969227626784d311394cce2758f8f0135345606c8164987f179c5654c3d9a2a30f461f527b875e0eac644478188a647323bbc107212d1dd63bb878106421dd2852c4d124f531b621984fa8fcf1dfc3f347a18bca179c3d04777863e0c943bb47d58b921f5261bc5bd0b82150a2ffcc6b00a6015c8528178829701741f741498292052c2ff4c3580a6015c1334c33986a)))) (q (q (q (ReplayFast.packedGroup 6 0x372326d33f002a0e8c32682e101320812326c64d084e32e465084030342106c65a80ab019201042108cb300a23c74091808d00863c4a326c01500660e8c8368cb51d9630c432680bf03ee0112765cecb195600541d0845f09060e8c6508ed1091a32e4096817b19420104090853f01b232f4651841720fd3b4600a83a108be3b447c0849a9d9741b465a801100663b2c0628f8308724d32836c015074241b47c08cb8a0db02ac00a83a30742117c2418ca1008203240d084091e8a013465180d902413e062468cb69d9709f4650804101920054008803301364d4c04e80c11862329409481931e3a013465180d901b63b2a2c5c54f0b153cb61a28ca49d9b0044019809d0156026c20f8cb48ab318bc34a8f9c86834ce4618819d835214b2090c53b0a821712020c26d033a32f40209355040901ee019861d024232e424184ec8083067465e935505860b840ce8cbd008232c4766854f010601ec1368015002207fc10381a9195609bc1388ca9195a156c2ae82e90b8a32cc6508e8901b60d54651834118620d5c652870f0c761ac499d8387077a41b465a4341825a1d2400e8ca7210232ea0cececd04da15fc1398cab033a3f7c13ac1a903fd06761398cab04ee32a413c8cad00823b34136819d040a07f410d90851b4a49fa0cececd04ee32a42af8273195609e4656857f008232c4041807f00f609b406482e105860ba42e28ca108c6036c651819d0a3e150c13a8225186109d60968c47023232bc31f8e9d2202185c65a8ca7075e4bb20cec1ff2112081c10c8ca718620074096874880833b340208cb3033a09d465e419d802a41a429f85590586067213ac01104da00cc0208cb30842026c1398cab04ea0aac0fe4275808232cc2108ecd04ee32a42af801505864d7a020cecd00fe01ec13680c9076e4c7c17082c304ea32b40208ca1068232f413b8273195232ac83b8ca71fbe07fc1988207186204b400e8f2d02310d0600a853f2106117c9ab80dc84eb0b0c766801504f209d465e8ca90a7e156c0ced16f21050106182931f05c201fc0648ca1008230c41ab8ca50256046431d8647068210a42138cbd197209dc0ce8ca90626328a1a0c01500220d0465e853f0745193600880bf1f01010698f82c3002a00440198041196a193420d8ca90626037422f83a0808301fc98f8ca105c2032409681190c7e185c77b82e9058600540208cbd0a7e3f0a020cecd04ee09cc6548cab046e437c0f88040a63f0edc766826d040a41a47ef4ecd84da3b3465e827319564c7c0d481fca63f3b3465e8277195244cc13c833719593b3613680c9263e107c214842b084a32d46588cb919664d5410282e126923284242861d1d9a3e7a9a4c3af269230c298fc26d26aa165292ac53924a94a760628442a257102c20a8411196a32c465980591f05444e0cf8615005a02ac9a38ca90c26181c004800d0de209c465583311862444c0d4908ca227147c29f871f19613d960cf802d015604a47b590df0c2618543038639023200240068f65197a4a7465884070e3e4d1c28f908d1951437e055909d195e3a1401b83af196232ec65b912b0a6e12441d24f6b833e00b40558001000a000c00e8119194e190c79190890d4e147c38f8cb10a7e32f47b2c40b04f23cea76ac19f19413ab628f821b211930467568209194d1a4665d8671a69632da1a0c03304da09cc9a98caa815702ac0578076806700cc1a08ca506ae1a421a0c03302563282019c34100663e1a197c0970112110a019c03302f702b4054807798223292019d1130c7200cc33786150ce230c40bd8077196105ee1ab828f21be0d3203bc34102f601dc04a820480670a3c0bd834100663d941978cb10782329c11385371d0e32a41378f6a865f3d9488986390682437c65683c11862444c76a818f194e1b1c19750df831e06b40d88ca120c6437c65c51138c2619c46188f65a6720d02338c3411976086c10b8cab194e02a497040778a7e32f403b8ca082f70d040bd83c1842e32ea0bdc341194e05ec7c341a9843632ea0bdc17b186200741708033031e02a401a86131daa18e40d4832f195906a60d481ad194a4d84650432f815209c497e832f048a091c7b2417b868207e4170818f06ae086410a8ca5194e328403b8cbd07821904325811f1946120c0d69079195a05ec65843c1868201dc65e8cab194e07e417080330d2a18241e08cad0ce23f848898f6599520c1470643c1812e3e121a0c3c106810f9629b81fe868332846188f6507ca0d0465b4f13825a30c21f2cca5035232b40d38ca3012a07f498f82e1197a192c1f2864086830d0498f8cbc868330c409480a7031e3c4c9b493650002000c00e8f1d194e09cc13b936319560d046545365825200cc9b480a7031e4d9401a800921154d967b2802b0066063c05393690e921ad46518279035a32b2020c01d194d00ce10380890066048c02086919eca30c2019c2070112011401943c181120112019c095186232ec0199081078100ce6508cbb0a6232f429b8cb1082a30c49b38033197206c40d59365194900ce6588485197a147c0c782e1023e190c3538691072e00cc005800d1e3a09e419f8caca63f02549aa81fea22304cc6524f13882a105c2088cb119724c1c6594691890a0e5203bc077035232948888129267230c203bd339195a081c6188691009a) (ReplayFast.packedGroup 6 0x44ac7be807b1979054e1478152833b0c147f04153836a0cac1a6411da112329c65d821b211a32a439c8ca082274d6465440db9976107c902808b0a62166206cc41f253902c61f8843c810b09f4650812d010a32c40ff851f00664d5465e912b188e029c796408584fa0f9465d407d86aa104430383930a3e3e7c241802f0d32014403e8ca90e621544258808521da32aa042cf4b006605ec11886f1194e068c8408cb90132139a03ec3550822181c1c9802f00a23ab4655817b1daa1bc203bc07b006601dc1408f3e80f701040098059196632ec2068cb10a5e3c5203bcca5195601dc656807d05c23294618828b0102100c01984ed09d601ec24184b120c6328c8d4863b0c82191c34a860902a63e741828ca9047609141078f9080fb30c4094807d01064d7465d8ca70a624bf47438f7480f7100c8798cb3081a32c429f859880ef3294618840300ee43cc659840d196214fc7c240778066100c2768483051604a403e804120c6328c03b83050e4a0d0c31f82e705d2185c10790c880ef020420184ed221e120c2588d190e4901063268cb100ee328c0208413081a32e48798cb28083089465c8ca1005a0104019807b01320a0c144827d051632a46568cab197a013c0cf817b0c621ae406c862b010a328403d827d195605ec1448cad033e02c2042c225197201ec1418ca9051632f4027804104fa32ac0bd8ca1005a0a24656819f0c621ae406c8099019200cc0428ca50c560cd206cc0771946193465884b1097a1cc4659408580f60a0c654804f008209f4655817b194200b41448cad033e18c435c828b197a02641128cb900ee328c3268cb1010a120c30e8eb7196612c4398408586ae30c403d827d195605ec6508289195a067c1418ca9009e0a2c65e808b044a32e403b8ca30c9a32c402080c91e8a3c7c170812304023aa4296815d1d4232d203dc225197201dc65180db01b2328402080c9006609d403d8085197a495413f842b040a0b847a2819f195a4d5c276408580f610e41128cb904ea19346588ca10192162c61883af010a147c1ca86a30d4e18fc30d811303fa0b84096811c8227193465883af1942081c096803c810b162c618864d196206740ff407b8872089465c8077194619346588ca10082120c2ac811300f632f42c58c310252329430e8cb30c1a0d0428f81fe80f732842ac8113022a089465c82750c9a32c40168041019209fc21580850c7e01ea2acc5591862162e03b8ca301b60054008933903fa07fc8ce852b197515663268cb11942120c21c8225197209d402080c90b1615640c9819f194a18a61a48cac8c4f10ac7f5461d88464c622c5c225197201dc651803300a232cc21184bd09cd15660168f1d0c62189c17086a7000a081428f871e8873089465c827500ee328c3268cb1194200b402080c9002a00440198cb51fd21074652809b032602fc61881290872120c27384b1097a32cc02883550c52189c358801f077632bc1ef83848873089465c8077194619346588ca10082032478f86a100a20eb46598caf097a3a7213ac01100660274055809b083a32d2112c4390512089417081fd04ea05ec7c3427580ee328c21c822505c20a2410280db01b249546d28ca9009e32f428f81fd194206843268cb1090a00b402080c91e3e18c41a086a7196a1ca4659812b1e4e3292112c439051232840d0864d1962121403b8ca301b6036402080c90c3a190c35382251e8a013c028800b195232cc1cb83130a3e44cc102855f05d21712112c17b044a09d46554439995a1b1c21c817b195609f411282758a3e09d221cccad0c9a32c40648ca10d8e187432186a71e46068424280771946036401680411e8a4d1c0058ca9072e0a0c28f8205202a1f1a13fc077194600540278051195209fc659433582563c7a13fc4250aba090c0b183dc844b19346588ca101920044019809d0156026c65a841d083232e47f38cb280ef01dc112817b195609f413a4225828e01dc1128ca104fe0a0c1448ca9195a0b942ac427f84fe32f40268ca103320104016814700ee0894042863f0c9a32c40648033040a07fc17082c306823d1430e80dd196a120c65c8463083a139a13fc04d19420664020802d028e01dc11280850c7e193465880c905160814170861d197210ac03d42258c9a32c40088033080610542098cbd19720a2c102809b05860374231845f0db101de0a3864d1962004401983350512162c1128cab04fe07f417082c301ba118c22f80770806104c04d86d9197101de6508199009a01040648f1d0bf604ac03b427f844a32ac0a383350512162c6508199009a1934658802d00824d5465e8ed12672105410b8c310de2329c309812d25c1089611281a91db108960268ca1033201040a383350512162c016864d1962089465a8407010a18fc3878f2c844b051c19a82890b1601343268cb1194201040088033018a09fc21c809b19723b442018e1b044a0d1461e458b8a3e19346588ca101920044019809d015605ec766809b196a32ac768841d0832086c76c8cb919660b847f34335828e49fc65d833502f632ac10d8ed905860baa19acca10a3e32b465d8531197a1b1c016864d196210540cc8041009a18bc373855919520cd4182858b22650cd6650804d0332010401683348ab332840268199008200b42ac4ed1a4fe30dc2a18ecb8b7e)) (q (ReplayFast.packedGroup 6 0x2c618812d194201ec01c807b007a184c3038ca1034232e4006807d006602ac17382e9016232c4002906b0116021c0058c31008243ec65783b104fe0d4428f839103fe120c2968627197902c665081a119720664651815309260482055c00500f632840cc8ca3001a01f40198cab013a002c6188041015632a49ac8ca707823c12055c1cd20f901ee006807d1942001404e800b186200ac35a8003003a3c7465382e100f501f60028041009e01346548ca320fa41541a48066807b00146508193194a41ac0d08cb9013a002c618909d007a32bc6098cb11f4632da019cca1000a03046528193018a32d404e808d001630c401586f10d6a184c001801f007a3c7c65783af09063aec658400d801a00dc006800b186200cc00e8ca700f7001404583c103f900ce6508cad033e002c618802b000a0274798800d195a32840058c3100820144000800919661fa465780370066184c31c812d1fa500de002808b040e07f2019c005013a002c618807b006a41ac888400d995a01f40068caf0082014465987eb0009003603e800900020b84650819f000a02740058c31001a32ac06280c1196a32941d88129211600da006c07d009a328c00482e11942067c002800b1862010401980ab20d6329409481191eb619040b78695001902ae1708ca1001630c40558639025a0462055c00b1862184c107807a80fb0b84650819f000a02740058c3100561bc479d86551e4601f4650819f000a02740058c31005601040198cb520d603146528cab0e823f746519351197d01f6650819f001630c4170807d0bf632aa03ec005013a002c618802b1942067c79d8f2305c2010401980c1023a32942ee81f902521d047b28ca305824d3c6a9407b803e0ec4759403983263292002c1a9001630c4055826d051632f403d8cb5016232c401c851f041e001201cc00b186206a40bd80ab04da0a2c65e8283195201ec65a80b119620ebc01c8ca7051e14b403e40b180f632d40558283195209b404c81a9001630c465d92b70a6e32bc00f83b103361522002c28f001630c4296859b0462001201cc01d0416091c7b3803880f732ec05582831952013c1448cad051632f413681a9001630c403d8cb10a6e410465984110aa202c410b820105c232840cf85fa816332a40bd800b1862329c1058f0880f701ec0588cb306b60fc41c240b181560a0c654828b197a06a40bd828f0aa202c4103821725b502c6055828319520a2c65e8551016206a40bd828f033a4b6c03ed29b040101ee055828b197a0a246568283195209b40d4817b001630c4657801f075a066c03d8cb300fa184c1078038833705ec0058c31040e085c01c8ca70c32091c875407b816208040058c31195e0eb400f80ab051632f420a82831952013c1448cad04da06a403d8ca5041e05ec0058c311ee21aec0cd8ea1197102c6055828b197a10541418289195a09b404c8091035205ec0058c310a3e14d429581f703f6080c65980b1195e007c1a883ad033a33aa101ccbd082a32a4027828f001630c41db85510ad206744ac8975075a32bc1018ca704c6091c4a5420382f6002c618802b008243ec0f781ed057a09144b4832d1e190676005820f186102ae0d4800b186200cc0ce8cb51e5232cc1018cb1041e02aa101c19d196a00cc20d809b002632ec29b8fc88157067465a8fd9033a32d40d480db197a1aec1398355081a01440bd800b186200ac79d8f37015609cc0bd8051001630c401586310d7235f43358273053e160421d83df0779067665d81a9051e002c618819d1962080c28f8531197a14b4139859b0462083c002c17b001630c40df8005003a1c7c65386a50c1207b4122829a8463166c203800b18620ebc0bd86130c36181c3658248840707fc0ce8cb103520a3c8408ca7001630c4105801d037e1864304934106a632f20cec1a9001630c429b8153197210240ce8cbd04e6081417086bb208232cc02885fb1941067629b8033085206720d4ccab0352153465d41bf875e3aca0cec09b00260e8a005c00b197502ae3948ca0801b06740b2400b843a09d465a80ab06ae32946508193005a3d5c65592e3037e32f40058cb10a5e41043388cb3008e32e420784f10caa4d12005c357194a32840958ca106ae329413a8cb50016121465c8483037e32f47858cb3084a00cc276400b86ae32946508275196a02ac7ab8cab25c6101c0c990d100164384792800d05c20e5c022851f0116080a005cf5719564b8c6508275196a101c1ab8ca5032602ac86881bf197a3c2c6598425009e002c6548397050e157428f8594837f06fc6588275046232d20dfc275196a102c7ab8cab25c602ac1ab8ca51942064c016812b0d2232e427881bf0caa1bc4027800919523d6417092d684eb087475141bf82f606fa118c357194a3c2c659838b04ea3cdc1988cab050232bc13f851f182208c2140c0410fd109fe20383ab1edd09d613a8357194a3c2c65984f30cb20d5c6528ca10326048c203802f0156010413993451e7606ec278804d02de4d0c65c4275a672011a118ccb106ae32942cd8273080e00bc05593391eee182465081930eda18ba0a9d059196d01ee09980a705c200ac020803302a632ac13e8693225601ec65e8cb5080e10142048cb7196232cc65c853f091a4b52112c20d1976329c298908880f7031413e80330806) (ReplayFast.packedGroup 6 0x137421781288e9317445d9474781f2005a338c5790ce10cce0d183328e830b0c1a944b5899212d22b8c3c9265509562b882548e73132c85845258b9e149221bc40b086d103620690c08e63097491042838bb60a0a395c4a325f502d60c180b48e53004c83a471f8b9e381238ec45b24a51c6e26791be849b178c126470f8af2439a376c2c7234d0fae26883ea897b0d641b1847e84db12f413646e383324ba236dc1c706990fd61ad83f507090cce13c83328d970c4c04591fb0476034c033417b990e05ec72743e58b7217041f246c789a20dec98046bb820a036a35cc5c70ca63fe437b85a70f791ad62ac86eb0dda1bd4397916d0f7916ae37a85c709a21ef42bc85ab0e191abe2688c6c8d430a3c21685a08d33173c2bd8ff882e73d740b9903084173fe42f085ab0fa506ae0d5820a871715d41c54693899e4282348c5cb200d19de266814d0e5512de22590af16a612da338c4d5236109262e582488cd703ac84c464d865215dc32946498b9213fc2bc8ec10f7905ee0bd8e5e8c7b15dc92243178c0e3a1c18b463b81de4a92317c9fd098e27da315c517216e184a314cc07181e160460646279fa619247de461d8bb6127230dd25307a6467a30cc5c90b962c52273c5670ac20a1c2cc44b388ee139a127c4b3049e3302309c2b3063e0b52306c71d05d5181e14482048bf70cdc16090148b6b116c80845b38af6078437a86750b66145a2cac4cf06ee45ca076c5cd099e03b42ca85cd099e03b433b45958b6a401a2c5c22d1fe5161e9418b1706ea2d1a2acc4d123bd154623b920e8a6b3ba4084452d898e13743a344f388aa0f3487e847e89e3172c8cb416582ca05ac0d784be89370f8c6c0443d887a126c4bf44e7a2fa0e1a259c05b049e358c1298d6887433f341d0449b931210f41b98972892703ec4f1443d96da262221cc5e720cd104e2098485072d06fe0df8407217510a632985ab0a29103e6868e731cb2029464d440981ae45d2202c1cf1e050fc60698166816b02d403843e59f9a0e921e0c46308c2005a1cac57325890e4e11d8241050e43c21c8c23704d10e2e219859c86af15b436d4353866e0baa1a0c37b21d10cd62d485a509ae401a14fc45d073a1272141c50b073a150a140c01701ee4a6a13ac2fb10f5092626b80eb200d091e00a8108835306a407580ed119506a648780e91499069e02c842320f5066e0d3819b035204c41418334835306a4256423189ba2f220d4c1a7202a09241408246834f016410180d321e6069c8108361002d069e0d3817d03360a7c2568118834f0a7c069819b02ce05ac0d382c1035204620cdc27501a6066c0b3816b034e0b041a682eb0bba42247e08108833709d40be90f3069a0604069819b00b2080c1188213002e1fa47e083611f6a4084256423184fa080c92e8341055a0224118434180b245442ee919d247646541b0854303de4584134429f866a05f414f433585360a7e84f834c8537069c97f4283850607340214283869a08647cd818c84eb09d4140824703510a0692e8097034e0a04141816b058206a2141c203031a367c23f84ae85030b0c8b784ac84eb09240cd826d10ea39ea136c1af24d5092610185df202a126c16082c3035e05b2118c2310bba0bac123c2c1235508c6846905302da00540ff90b50132158c1ee4225844a35740968c66844b04cc0958c548337066c16082c302da069c1a6821b0a99082e76984ec840716ec2e182ea83534054256419b833615120cec66b0d5e161a0cdc5dd05d505ee64383b11915054e2b984ff0b3a1c6c28a4129899615bc1dc86e3216104760628eae8233314c6324113856615b419381e1261e08b488e817505a9036e2519018818f0ca42be805d09b223ea060c56b246102c6256847a815706c42764085846e159a041c79901030e0400b407d879a159a03dd32909ae134c5cb4077802e3a24415404197a22e2c5cb403d87f20ffc05c8f3c806f17942e58b56806b12cc31e40338b2216642128566801b0f1c7ef400b87ea01ca002c03305c232840068005001644546538ffd19520aac96b400b801600dc0068035000900ce0058037001a001401980359956031c13980db197900ce0068ca1000a021c0058c310082047401a8cad006632a47fe8277194e32f488a82130a7a0b9c01e4033806a32b40198ca1001630c401b8ca50252001404e804100ee328c3a4801d194e084c12d92b4806b00140628cb5006632840058c31006e3294094800d010601fc04e82791ed632f401a86132226431a03bd07d00ce4152019c00d001630c40198cad04e209e46558225197900de0068005018232ac1388628806700cc01b400d800a003403b808520d501de652800d00ee32c4002808b00fa01ec653407d9942002c6188129010232ac002809d022601f4006807719624cfc7434081801a00140628085196901f600682e100ee32c40408ca1000a02740058c3100fa329c0428cb520d603146528cab02524b843098639023e120c7aa8cba810b01dc6588409081632e465e853f02a501f6002808b00ee32c403dceb9197501de65080050016101c20a8413196a41ac65e8077197100ce002808b040e07fc2ee8087001630c402082e700f500360028087001630c4020800d0066081c01b82e705d201ee1078cab007b43ec0428cae8073022c0fe40339942))) (q (q (ReplayFast.packedGroup 6 0x11401082e1013a3dcc0308cd719fe33b4002859b024a190430485f9048a0a72030c26d00c600d40108215008a022c99e8047010e00e42a1852b0bba048c170809d1ee6012c0308d1f1ba2032c2058f1d033e06846df83e31b9901861368063006a00b410a8f690072011c022808b267a177404385430a5607ac010812305c202740c980611a7e34dc20583e7004a13bc31b40618326012c06580611e3a102c645426d80c600d410a8045008e00e417080bf1ee63da467d8e5f1b9204e469e84ef1fc9018e10a804501164cf402380870072150c7b48f73013a02fc17085dd0a5600840f5803500c609fc28f812307c233d466c8d09000a0d440c98415019604943018f1d0c86334402886a71a020e5c209848304da34121f0c215008a022c99e8047010e00e42a18f691ee6027405f82e10bba14ac01081eb006a018c13f812300960f846908dd90196105478e81a1196237541f1c2e7093632a436c43e1809608540238f73027e048c01c82e1008a02fc04e80871ed20f8c20a84ef07c10f8e79284832406129213fc02d024604e473a8dd31a064c1406a84150326012c37886031e4a19546d38485037639c40b790e31faa0daa0f5c47503dd018e2038035005a008410a804501164cf402380390a3e048c04e821f1ee63da40ea81eb00c60f8c1d5827f0d461a9479b863f0cb6182437386c907da04e46878cdb1832306c2cd8437032606ec14e804f018d0fb628f82e1000a04942c48cdc87c7018c10a8f690072011c7b9821f008a0274045933d0a3e008401a81eb02460b8467b8cf919aa04e42cd83ed0fda1db417c8efd0f09018e10a8f690072011c7b9821f008a0274045933d0a3e008401a81eb080e021c2a1852b0bba048c170804b00c60f8c09c83ed1a3a032c78e819f034236f46e382e72612122424d86d887db101c01681930c623c7434b80cb0b1234ea1f1c407005a396c6e2819307d9018e13f869f0c3e07b4122806283d74a6c09c8e311b7233c470e819300960eac6514035842a011c01c821f006a32ec6b9403589760854022808b267a011c04380390a86008401a821f1ee60d3410a804501164cf402380870072150c29585dd196d00d60178215008a022c99e852b0072177405f809d010e3dcc0238f69199a36646c88d5b009610542cd813f260a07ac17380351d0a0fec1f18d8507562c2a0f5cca11af607ac0ca82451e3512ee10f8d71097613be12285f88977008410a8045017e02747b980471ed236246c68d59198e361c09c859b1a2e3f8c3398624806b085401c804501164cf42ee8f73008e0b9c1b3813e804317e410a804501164cf402380870072150c170821f1ee63da41228021006a32d413882151ed2011c022803901164cf429585dd043e4a6c09c8e4b05ce0d9c65c43e19cea376468481391fca351a01ac27300420854022808b267a011c04380390a8632cc122852b0bba0b8405f808d0112087c7b98f6909760b9c984849b195232f4653930506ce0d741f083fb062613bc01a4cbd842a011c01c8cbb82724a6a65cc33707c112ee1398279097636dc70b8fe5027234ba010c02104f209cc10a804501164cf402380870072150c29585dd043e35cc6b78cb785ce4c246548e890949008610a8047048a01fc7b98f691b32048c09c8d61199e346c01081770c4532ce1228215008e00e4170821f1ee63da46598cb704ee09cc6d98ce51c0e3f9409c8d2a996f32d41378e1319d236d409c8fe51a5932d67188cf31b7604e47f28d329967087c6598d6d04de35d2659c21f04ee09cc6b44cb18326067c6e04603809a180a1b3c0590b8a0d9c9824c8b9ca60f9c67f43e18ac2322a01ace231c3a38b47128e291b460f8401a4589881609cc2cd8588995f177c24e90cd0b8632a2656ce5f0b36388a655c5d12315328e1a88ca29953490c9424ca799e236e47f28d30994b17444a84ca3805e105479c4ca18bba0aec1754c8ba266099a24dc3c10b890f8e1f1849b19920f9c6c745438bba150c0f7850b2599083610690f4990f02142128ffa98db29843098aea98cf0c8c18f88cc98cb13448e24c558bce2bfa629c23704cd311e0f482de96c7015c8914b07960e2d141bb8b628497378c66f824b1bcd30c626e8b20982714343a342b79dca0adc80849c19e023fb4060403980720112454c31f115107764aa81dd03be269a477c4d909aa23ba416c1a9100a03bc416482986522702310c829134d033601080a3049603320bac09501120ab2066c0cd02ea1882608c3ad182111d615d8efd0b8a11d47d7404f809e09bc79d4c119f66007c7bf434189aa0dec8cd834097a33cf41fe4bc997922da42be8a02979315ec2bc89dc971713fc3de4b6d858603723acc5730eb12d5e2e4926c96a710cc2d04b4788a6036c251872b0e8e0d6423c4b178b8e49b235cc5790d712c560298262944f15d42b98b6a81d3402499b891301d22942510c015021d287e2e08eca9313163c7ef482f81220a2499a409f813e3e92075c82f262203ac0748a4e905f21ac40380ef105d25fe17d888292eb2bac26988e892e7244c2698b98918b133c46249698ae6290a4acc97f0ae626024a5c3cd07f9217642e857310bd23ee96c847e8dab1b5416a48e7944e0c7c19388e691c30c9c1918a1e9197238446288e1064628823e9c5011e211f1e2ec8ac08253) (ReplayFast.packedGroup 6 0x163c04d44218b1a36842108fde8e2f1724854470f9d16059c1f888fa8dcf040c90b46d9895a40ba364c1b921650f9e0a68716820b0aac151809a809f041402783e68d8f1b1c17a82f3101d1b1e41982fd12ad1b16379870512391ad62298bb08d574bcc08446a788e603fc55846a58b8a13f488c46a3845a3d3a350c0dd002d1a7e34f84d909a62c1234fc8f109a223b234bc157253119ce7c985688cd3326c0968d968cb70f0c94e46518d42430a062c7c1219e0db40ea80c48c9f3e4c7fd454396762c342f785431649190e2bd857313a1190626b84d511d918fe1e692111dc918ee0ea90ce8c63078431545f98bea0dec20b85a70b52194488c438d89aa0dec1c685a70b52194487445438866395220bc671217900b601690ce84d301b413443eb8c1e15cc985859e818b430c937903d018a4632016c02d0df90c26190830884ab0e042fc41a3846e475404240398bca2c8c2a184550072178c59c87b5187e2cb40d183cd2022405c855814702c64bd447b89d50106016c31841a3967a2c3c593843b0866068c12a8b0f0072178c59c8c3f25ea23dc4ea805d00ea305a12acb3f0bca2c8c01c8c3f04aa334c94641a3807210ec5878b3d164e10cc6118b2d0bca2c8c2a184550f6617ac2d285e90bda12fc61583b703462cfc9658c2d0bc215343968733040e1af430783eb0716168420b82790e7518c659e8b3f187e17ac2d285ed259617840ea81e10e5a28dc32791cf204d150e59e8b1b165a18c42a14637a3262ab2318c5e5164630fc2f585ed167e18c49658481146e037c07781e111ee40944ea4543965a2c6c5938b3d161e10ec1c48542807300e451b8637167d00e659f8b3d187e179c31d8b1b066e00e4912463b987e2cfc3188b2c8c6f30fc1788337151518c62f585ed259612040ea80df204d150e21985428c4b0f3403e92e5098517be58c85ef1655187e1e092a1002d17e61c2901702c6005a2c4cf930b89150e1bd8c248a73179474c452b870211e2277c31302d1137e28388348977315c0998d5e896f134c965449b825a04ac6344489869604f2240c5a50b5a426223ac4490d210a7626b92ca83830d0c1a641bd820e0a747ff4079838201e40de427f839609fa21bc37709fe45148b191188827041c23f43ef89620f5a1f0c10709010ece1b69042871b15e43634367899212da13fc1010279095615e8876845717441ca41a58ad616042ce4149a18a16fc8084117839a3b9a089c6f30dfa1a24334867d0225013e77883e1057e005c62382df1de2170c415825500ea0d3c1b384a303aa3bf401c8123040e09fc4808bc9082610dc55b87d90fb62f8c5b48bbb14062cac499805d000a474402e842f07de1afc36286ab0cd20ed41d9825904ae006c2c9838d04de02a41158615009e052426f832d036e045c0d244378072311c16f8ef10b8620ac12a84131202179c0ea8b3f1e822df2136c37504d9104e1908323116909fe6238ef10b8620ac12a8367094600e42f38efd0b8e09fc2e885d3154e2aa45448a8f135e235c21783750f2909fe77885c322520b7c6238ef10b8620ac12a80390bce07542e083e11de6102c21b8ff908260c84191827f115a0dd445844138bce104a21bc8fd0bc24a5c90144139ff20c8419192c31161102e10f89d887cf0f9c08283ed83da0b7a0f5c1eb192a4a9c73043e787c23bc415f8105002e12f40828efd188e3bc42a6820107c7496c61b43e1820a3bf404885ff03f90d9e0828ef1053b170c23d427f86420c8c455421f8ac2159c143823a80733bc42e18105007211fa10ac375258507ae728927b191900e60f58ef3020a3bf43d38ef1057e170c1b6821f188e005c415821515e225b45648ad3085e10ec57d854d22a600e464a42159de6041477e821f188e08544af82f314ed08560f58ef3020a0b7c77e8ef10b8616f415f87a7043e311c00b882b22f60db40ea821514f22a042bc92c30d6a174426d8a5914f908562e982f312ce08544b0421f83d63bcc3d38ef1057e087c00b810506da3bc415f85c31de620ac1ad8acf04aa270c5628af1085e238c2e387950bca4b74571421f820a0b7c1b681eb1de61e9c77881d5057e170c10f89c7002e2b24415825515a623a4480826d885e01743cb421f9de61e9c77882bf002e3bcc08282df1dfa3bc42e182bf0f4e087c0ea882b137a2b0c268825511ba0ca49658ac684ab041490b421f86da07543f4801710560954268842f0d6a087c3cb84db2002016c81a425594f226fc2e9857b2585087e2e484d10af2147496186f90b4a174c39089a9065223420f5cef3020a3bf43d38ef105be075415f85c314fe2bac0f585d306da005c4158acd15d208562bc92c283d73bcc08287a7240500d6193803483431f0481f8a16833f44cc13240cb80aa44fa031ce59041210f2030d22914c500b63348254804308540228039008e022c99e80210bba021c0f782bb1f9a4b32010c215008a02fc01080870072022c99e8539005a0aec65485dd0936011c36c8eff0b8a3a242988f6903aa3bf409c93051d6a0d9c02583fb1cf62c8c6188be516261c3c582404b9cb2398c1d58e72806b18ec07786d4805b08540f74021804208540228047017e027410f8f731ed200d4016806304da018409c8cfd1c46372c732804b032632b420584ef1e3501861368063006a08547b48039043e)) (q (ReplayFast.packedGroup 6 0x17fc7448081155e48345f784d109a6250408391f91fde45e41b681d510564b0c5b3427d81024834124caaf04fa3fe20b3cb39165a3294590408183f248341248167010118ee5c984d31219059e655816715f2013c2f08ff90e5a1bd412b866b0ff618ec80d4167857a3bcc764904703aa178446c872d0bd61bd44f290cf0fd9020612484f7241a12b404080f10f66483427b8249095a020407882bd18d632ac16c82db03aa3b7411e80ff11b222b40b3876d238502066558af91ff2020465585e10e5a1bd412b87fb0f96199455147fb97d6133c5d446659956178439686f50f96490212bcb9f099e2f92040ccab15f23fe42ff8e8908f211ec08380ff0102470a124c4f7241a09241ed86bb0cca19ac82381012036170415f909703aa005c12b839d039606343fd843b071249d4449c21703d51fee1ce85db0fae01a490f922c8cd7241447c85ff0ae24b32332caf91ff216a42e991f7154646ec55c42498bb6199425782490bfe27e2124d20d0cca12bc12488d50ba6178439685eb241a0bd44e142498bb609240788af9133e17fc4f04249849216942d685e3106e24f433588928ccb19943edcc6b0925199622985db0cca1ddc08391f922f20b6c16f882b06b6142c1ce8b43094206bc83086a79fae085c91646658bfe13dc90686650bb631943c286a70b820afc2e2801707921fea3c2c921098e133449646a78bb61a9c47987808ccb199463582bd0f02142c58246658b8e2be47fc85d323ee2a1c55c883d15662c5c21a836d08de47e446d44c98eee041c3c243db98d61f6a12bc8ed206a0f6c264805b0ba6095c33285e093f30a7c8bc49e1a2f20e7457140cd819a38ba476c4c913c22f3c11688ec93c327e41168ad7098e2b621edc9e1099e0f6a4fccb89172527965d48a67127909267fc85a90ba620f4551824911b5270e4368a671011267e7fc85a90ba60b6416d81d501be4b2c3488a9c91b34b2c41a8ff88ff7236417a87fb09a6216a353c6a705b5261e15282269247248c19489f8916322c44718329138522c61908323116124264f28329121125ee94980f090832084190884092b7072c09e495792ae261c268897a9177483441dd293033f07a4152819e85e720ec17a82f29077256c17e883a85e70bcc40a48a7933e229c19088ba924b2c2c26784d712492c2e5c884d312152ad60779048922b24248248914925306e427d490f9252243c2698b949253133c26b8928953f434c8248bb2952716a42e985cf153e2a4c8d98ab4960b22b477b4b0186522722578d04505b52926903904c947b493c52484d514792a365468a9109aa2a6a546c4d1099e2a32574c1b109412b8e2e1849c95c344f416c4aad8362126246cc8d909a6136454848d5955a2a6c26988d495a7134c268889a957b07b416c499f86520c8c4cf48d991a6134446c4ab78bc62af23f6cbd30fda2e3a44ecab7113a261a567c15b243a0d240c34acd899613445e64ac78946114c295874701b52b1689e8ac3915a0b6a2e2c453097e13142e284e31a2911ae2d6846a956f135c26788a09563135c267892c901f0c9c407423d812a0cec11e4aad89ae4692554c329064a22ea4f9cf95044d241e1b98b668fb70af477b80f713c61f6a264d273120e13244f942a7854e00fc11341ffa11a07fa547c0d502152316777818c917f231445f84d314912a2622f8a5894ff0f0425f49cd939a2d7426a8b9084fb178c60541ff83fe09f41324a098b9e282253ed05d240929e608c88751a1632646ca92ab1b5529de6858dab02e2376a52cc5df250d28c6038826693b32f645e084dd17cd27461bd84f0939b133c2688b4493973ba4837488d94da0bec44649bf88a612824ded0ff084625c20acc45b02b126a611d856492e3115487e496f88b6138c810495f90ea0bec0304957899e13544be4947811249622e2c4550b8924ce52384d114c524764cc88fb85f229a2479c5bf0a1622b423d48f19d1211ec23c83810e8d23be27681af098923b626484cf15c123a68a4818c91bb040c03b48c589ae23121a9c2c106a522b607f80169157112412448778aea429241ac5e317f520ce0ea80df0c25203e22480ef0dab1b5423647ed97a6135c49144939dee0af494984090fb62ec4249850901fe03dc3d947db881247323ecc45d17611ece15e8edd1dee1e9e069810a8c8319044778b008f2b23cc1938a3089ef2a2c27b8b2d167a15cc54585d3018a00e43ca88f705e60bd4764897910b207a402789d516360ca426b8ff88f2b031415e8a8b208e48623c2ce8908f51db61c090428e77136421c470b8ada1c2a338c3d50ac118fe0368188818b2cfc9468a8b018a013c90c40c5967e031494644f785e228da062cb3f018a2cb459e857300722a2c58d85d31ff2133c59340c58d8e031459f42b7a65a07a415282272296010a062c4f715960c842fa85f3165a2a2c59e8b1b13aa17e42e98b0f0bc21cb439a86f520561bbc59380c506da2ce42fa8ee5056e18fc2df841f218913de59f867109ee1b1e565832311ed13de59f84f70ce3186454585d3165a00e459e8b1b164617842b984c91ea113de59f8a8b0ba60bcc2f0872d165a2b2c19084f7128e25c4363867103960404828896e89ef0c842fa85f30e762c444e5902b054a07a481e84f68e772c6c36690d301be311c4ea46438c862734594458f8b1a) (ReplayFast.packedGroup 6 0xb8c46b4167894a15340ea816700760b8c3348891111e214c433888523ee0e520b3c03b094a0b8c6b28efd002a037c15a838702ce19a44484687942e0d322e5caf9060e24ec5e18ba7089223aa183d1f71ff10b8e163807f1f820b7c2a6896a856b16442a6863b1cfa18a46c185e10e5a1b3459c886f06da11c45d4407f894a153403f814280770c1c01d80cd8042235a01dc915060e12ac1638687056a081c0408d970cd200ec50c88d703d20e241c387b30b9615c400a8241220a042c0b58e1107ee352c6d69089019a343201dc4ab1936171c2f18e59003e21bc428803b109621242e785071e02185c224872d0d0a1c8c17182fe90df396464d8ccb07624bbc739486586b2441241ccefd0f4e2d9215ac30711ae0c1c15a82bd10720e1c00a810b1dfa1ee241cc915060e12ac3438e5903aa326c16d8839021613dc00a8ccb07623a6c73942b583aa1a1c48a8307095619a415a8d65002a0e1c41cc3071aca005434389150956059c2c883a505e739f466589b2856b13dc65582f312a220e443282b510dd059e2558efd0576359406b81211996059a4fcc08b13f1285e484832f1e0e110a4fcc09503a10c1e48a830700423f0476482df026a02f4022808113f2181c1a649f980420b7c7e08ec9026a02f49694307922a0c1c7e0868713f2020411389ff854608124fcc2c7060e3f0416f868712d7278409b8c9b1bfe3b6471781e725ae3842343c9ed122911463638ff8860f048c48a82c713da27840e784a500fe081c04081e91e7a279c30b868505fe0b846cb82e50c0e392203fc4a519360d2c0f68e2f041e071c091824500fe3c1496b87b903fa114404c828b060e4564491896a80ff02a410782c705c20bfc34186871b2e19bc797807f052d1c56882871493db1514040854c922b2cfc48a8bf093cf326c04f8d0c86832c645998b2b06822c324f2c41b253927862528142923327a448c8a02939f3f0476482df1d9e070602280bd8116022405e81c08a6714cc1d0cfcd1d8e0e824e2c1311131270e5918c31164d267e18190a3133d006e00d8019000926ce7bd8b3c8b9721542e58848935f0ec41d68d868143028461c499f99de027c7998004931f0ebc73c494988ee24be1c08822925b10ec84a89279d1211e423d83811159248e73e8e2f0b3639ca118c23117dd24862e0836a8fef17042858ac28bb33bf46b285dd01a9172e3fc8851103a213c26b824c856b11242ec88890b9615ac2f1850106ee46ec78884d7056a1fda48cc37723361f2a439c873176e06e448c4917845a27a248acbaf1796300422484bc921b10bc5bc423184622f7a484c0991e8523ce0d880ab01320d0a472c44911c923b683986f70c9923ae0278ba709ae492c34848e589ae179c191869091bf0ddc930914491b33b4c8ac48d79f720b7a459c5cb0e421be41bb85150b62424a237c43508dd0d0627f8340915f135c2f1856b106d22865668b55098e2d7240fc455103e0d6c262486992fa136445044cd914213344c74863858215c488d4843a0be278c8ce484182ba005a41fc7832186408c02b835b0fd2487474b9180906f0cd47fc48358ba23fe2416c36d04ed20ae5498ff88c7718ec26784d7124d10a6396872f0dea10a2414c4330aea0e2c35791210b424b4413981971e2d11467e88af083930724033427789463f1a117c4511fe2285c7a78277045d1f4e2f187d2904744f416d481f88aa2e1487f47c789a6135c4314115822a25223dccf0525ae3fd238dd0c30fd2408a353c1ed1fdd1946328903c835320b40d48868834b10d40d244978132125a33bc5d10f8d16ce19285b289df0c8455441ad835a13ba106c01d041919ae18882848aa3115c415447388e61542313c5e70ced168e2f1900285030a040f744298b9210a2296c5e50a5911be269846e866b168c19a45538ad6154a24bc093092d186e22d861a8ab3033c31341bf875e06fa1abc5e306ad020e856808289bf02a497e44bd8ada1c6a1edd21b24690dbe2ea84de833f0dbc2818514810307e413e819f0102406c10b81cb20360f6c2ff92cd050607dc88a928f0381020613e819f07b6020402784bc833f09f4027819f0202072c940419f84fa0204027819f097b20ec3b688290cd622c20cfc5f525263b2477b883703aa037c2f0872d0d9a15644a8819f097a0ca44e745598bea242448a9049065227b225ec6cd0bea17cc0cf855906521ee44f3427d83f209f2249c4af093909f6249883b04fa020425e86a70cd6210417a89b306422a02353c81f064229ec17a883e897b208c190884305ea2a0a13ec835092620ec083877723f23fbc13e82db1d1245e423d84bd06b64b645a185bd0b8212b44df81af0d4e05b2414c8af064620a2457c8df064222ba41bc5d10ba626bc19488d6906b124c040883b106a0c8c580483591d60c8445b476d8eda0ca419088e48edb271419188b2892720ec07884928ab327fc194892e892702040fc8c6b092632ac2f087350dde1cb437a883b0f663bdc15e8ec91dba08f41f88e8901a6005c0ea85f50be613dc25684791f120db41c090010a3a136c49185591dc62d9a335c0c50bea4bdc2d491ba833f24348248916810302040f48ec9033d1996035930c833f067c040427d9d1220ac8bc42498712178c41b88351612309a040c1f90102483413e8249175a133c5f7427d84fa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7a44c3413180fe00ec1f3813105ba1fa42a285311fbd0f961f2887f0862216a1f3c03b02620b642e18540850f00ec1f3828705be11dc16c847d07e6129a2a0c0d908f10f9e0f6803b0a9a0a1c03f83e701b20fcc81782db25d610ec1ca917b22090a1e2a6803b009e0364821866910ea0a1a1f3c03b08ee03fc1d087e908764bac1c28c9b1f260d64843808512e20e521e7c3cf013509f658189af04f90a8609682fe838331ac0bc4131842e153203fc03b03820b7c03f8fc11d9205e45628241009e04c423b835b06b20e044b880c5087601d4882854d13da0a8410d8ce08543247c41389f51372271c4fd89ef07ce22d2098c1c105b2170c098803a84fb436462641c1807609f4150892d0a8a070464d84191432421a255c84d10a621543fc884f10a22074269824c84fb00ec02782a1095609f449685410a9207e42ff8ac506b2441459f4549842e12aa2a0c03b054212ac0fc85ff258112ae03f81ec88fb3f04764877d158a03642a581c1018a28641c0843b220901fe01d807f08f9129e2e18fc108f21534975917b07c511f616c8ec9009e11f4132866b048612164fc834c88fb3f0441d8ed880ff01fc01d883b0a920a840e08a19083244141f9843a883316444d98e7c87e70e043b58ac48383410c437839480ff01fc01d8059158a0d6c7448131854211e203fc07f038204c21f2c42f086a217a0e0c03b10760a842a681c107ca3bf477b82db22660f8c133805322f50f9602782d70742499c1c285dd06b2441433482e287430e043b588ac838310ec87c8a7d038104c603f803b054204c402992c0826320ec09882d701fe099c02b8e8910864b5a150c03b01b3013c25640bd895a4b0203fc03b009e20ec15082a900de01fc25680bd01b20e8477e81fc8743096c16b834707fa3fd493383850bba0d6424240d98876036487c81c187021dac61b8ac2817b00ec02784ad00de0ffc21d80bd03f904c68f2847c817b00ec0278efd0576177439480ff115a0e84047817b03a204643a9407f9076153201dc13100fe0f9416f82d90b8200ec2de8a8f02723f047648ecf017a17fc98281c11d7a0d6c1e583d1087e031410e804a838307041f282d90b8200ec764821e838301fc1f282df02620b642e0803b0b7a2a3c09c8fc11d923b3c05e80df057e170c152932122ee0d3483e9103202e07044798905018a087473d8e73046210d45f88aa70bc21cb45cc86cd153d0f960108130872b270c143c4e51cf5073e02c83cb259907062218093083e43c496641318382235c0e0813103aa01fc0f4803b039e0e5430c82870c820f941f985450cd10f9601c885110aa1fe442788ed10390a1e1f9828700fe07a401d81c1039e0e5477284e5138632646ca812d10b10a1e01d807f038207a40e78395026212ac143843b08320f3419784ed1386151473d4287838200ec03f81e9039e00f421d41cf87120e1c1ad90f1002a14342b38287039d0e5601d813107ca0e541f9817a87cb3af483c83e50ac10fce0e084aa872b04c497781c1094e151466541318382235c0e0807f007614242ec81e9072a04c401c84f70c86215c47a8b1f1632274c19488aa872b14241c3835b0ace00544c481cf8476042c77b4131839e01fc0f481c1095600ec28485cb02f63af401e8541072a2a3c098439582f6085c29f8e59124644220e7c07f03d207540e084ab007614242ec85cb11b210ec1a68119142e0b8c1ca8ef7151e042c2dd801501a60e1c80b803d07e613940e745cb8382172c46b42e389ee215a0e7c87514ed070603f81c11f8217fc16c913d00760b8c11389e1039e071c31d854485c701fc0e08fc10bfe0b6489e82bf0b823b2401d82a5054609ec1458205018a1294171817b1d7a14fc2b4428b8fd2159a0e0c07f0076070425287b313c217fc0e781c7259a005431d82051d0e0a2c181463b8b1e07dc7ef83d10135172e109807e89773af42b3449b887e107c79480930ce50b8e21d80d921e1070610b807e82e313dc59f407f80fe011c03f80211f820b7c76481c080ff0b8c46b8171093601fc77b810b01a60d2488b449b93c205c441c87b8853b00cc2b141718a9a01fc0b884a503aa326c334829d041e38bc1a29115211249742ec429d902e20343f98811102a204c191829c872b201440188070fea1ff42e9839482e312944f081190a9a326c6ee81711c5e083c40c41719b2e064c0378d0d003207b4122862302e205dc6d687a71a95121688280c48607158c2b280591f250ad60f580c4822b251408a880a819b31bc6fc83af1be9020683c836a8077020406683031d9200ec04082b510761db47e082df01be18ec90685ca860f0a948cc43038042020215ac021139d070609a81c082cf126c25d408182ce0c0c01d82b50c76129c3348d97111e214c438887d1122174421a8ee3010239cc242886f21f2398a181c2b502ce00ec1818fc11d920b7c11380df054a0a8c102808112762f0c5d38af718122392181c03b094a059c15a81e9117630bc3d9830703d2048c10382c7057a3b740a18cc513ce185c342830301020c5a183c63b0eda0c1c60647b383d2048c10382c705c20bfc342861713ce101479e42b5856a3f04764803b0c7627b48988bf9018a24ec5e18ba715ee0ddc22485e70646424a15ac16713da07a490681d5007618ec5fc8bc3174e237c59b416782ce) (ReplayFast.packedGroup 6 0x17fc03f843b00761f6c06382df05b60e24062913d073a224a063c5ff0076031c16b8409176203dc25782a10199031e01d85db05b2089c2e181f70a6e0a0c1a68451094101c6100813305b60afc77b807f007605142e0843b0a9a0e2406280c708320f8c129839f091a4b5c0fe853f027a022c2b192b900e20f640bc81e70762083c70f41e79912310c6308c911876191464e41799c56083c64a413382f20802063c43b071210f406381331cad05e601d827d01ee098c16b81e700ae021c6358a3102f1098e7648395259a015c029826302f10e5616c841300750a0e758849c84fb01fc0a2c4af072901fe21d803b009e0fb403f8ef7018a09f40a2848484fb3b4c484834c828b0b7c2ff82db227a0e7415f8c471dee085c70681f7050607ac3f48fb680ff0fb402783f3057a0b5c24281f700fe09ac05a80711ef20d3203fc3ed07e60af416b8e0d00ea089c2ff913d0b7a03fc01d845308760b1c1ce81f70a62031424e8477028a11f403f830313da09f417289b888fb26fc228c1b101b10fce07f85ff009e00ec35a848487db00ec1f982db07da0fc42a68ac5085f080420cc39d07c50fce1f982bd08320fc40bc441987e600ec456820108270e74207c54d07c50fce07f803b157a0fc435a820087e3015c0438a3087cf12bc65743e187a2435c16d43d19d6212620dfc4af258d006600c81be875b21941c342fd85fa0e9e2578252872b153406642fd88a6104a16ec4771dbd0ab604c808d05590a862ed852909390a1e6eb83af1b9d09868828fa104a501fe130807f075a0ec471d42619c7231ec1d78e368497142411140cd88760e240664223a29e079e3ec8016837b35ac2734145986605141d883af1c3238240f38dee828b30cc63a8e0b03ce092a099c133085e10d44c04133932210c44be40cd84a60f9a063c4f712ed00ee063803b019a051408080fb1d3e04cc7ca84010fd20ff20a2c0c7007605140c6813f1f2905160e5862c82670334063803b020203ec76780471d3e3e5402180870116022404682ab069a06244a380d904460b74099833703f205b41d3861f00961062099c03b018e010c043808b011203640f49055044603341a1817112f6012c7c984ba81b33f047648342818f031c066c0d90949031e066803b02663bf43348c9b05c20b1c0638d97040e0a8433f86850c72185c32589e7030236b2099c261026600ec17e8183070e0d6c1ac835d028a033417181bd220909860668668818f04cc063803b05fa060c1c3835b06ba051406681ed204619a40dec32f1f5639ec25f887483071ddc083892e818f04cc01d81bd019a0b7c07d87e905b2170c7e081451d920bf41c380c506b244141fb832f1f5612fc0b681890696089c81e80c6819b153401d813305fa15140fc85ff124e3cd48bc835d06be0d6c10b81830232153410d8ec9018a0514163834d207a285c706821f019a0a1c4f68261112a10d4440418385be037c76480c50a9a17fc8bc892702fa060c262854d069645dc10f839313da3384020891914150bf601d813305bb13241c4428798ee38a41d78e2284c3324c0f38e0e82670b7401d83d104a605bc0b88efd04c210040c08183193639646d68ddd003e04cc7a4426180760b741e8825302e23bf407d82bb072a3e3c130917903f2118420c850d07aa187c883836a84c300ec1f082dd07a2094c0b8828719363f040b7897903da083c17e8e2f04c2103a1e8c03b255a00ec16e83d1199619a442c43d188763af420d83ff075701a422142dd80760b740a2c10102890b762a68545007607e42ff917905ba0eac1fc90c31d7a0f2c0bd80f101890eae16e85450a9a00ec0fc85ff22f2142c00a83e107560f441f3c4f7050d0f462a2817b1d7a14bc299856105ae27b44e243ab85ba15142a681f91d92031429b817a85bb15142a6803b03f217fc8bc850b042e10ec16c8ec90b860b741ff836b00d23a9216ec32f087600541e49039078605b48b442878876150a129ce591ce60ec464d423d96762c342198b2482631db44a888b0822b0af476e823d07e1031e6868e2f1bfe326c6cb82531986045205fc855108e10cc42640ab80721a7c228407f98fa0eac63f403b8076013c03f80430112011c15580bb010e3a24256847b01fe249c23c808d069a02ac05f808b0fd640041f8813106860af47649293063a07541118229018e39ec1188e73086210d45b0413180fe04ae0108fc0817b37740958d9680ff0a1c03f803b02620f9c05e83f305ba3f0416c8ec905be089c2ff917b227a031413d847705460aac1c083d122090fce05e828700760fcc2ff92eb07423bf21f9c287026200ec05e843f07e60f9c03f804f1d122b14286847d090a07dc24d82bd24aa3f7a063c03909ee274c5958b0d11ea1724063449b8476159a23ec50d002a3bf415d872921f60ba41a68ed309cd10fe02c835b15890f46620849a817b0a1c09883e700fe00ec05e8fc105b23b2411385ff0b86031415182ab158a081423e8ebd07a20f2c21f81ea817b04c403f803b009e0fcc25384850a82016405e4485840a181c24245418a82004c029808701260e941ff843f0a9307ac3da45419dfa03fc7448ac51f260dac6a08560894f0a1c098807f07ce00ec0fc81f70bfe3a24562847d1d7a0f2c21d81eb02e111f6284836b0242350415e823b0ad10fce109828687cf)) (q (ReplayFast.packedGroup 6 0x75401d85df00324b2477f82bb015640147d7806f00b2021c049926f0886153417e80cc80df00f415d803b0bbe00649648faf1dfa03ec77f91791952484c03740ab807a00ec00c92c91dfe0aec7e080ab03da014c02c85df1f5e021c049844307f6075425780cd042e0452066c7b10f5e1ea43d687ab248e17e496540ab807a3f040f6803d057600ec2ef801925923ebc77e80fb1dfe45e40fc924300df3f342868591095e0334179403d803200ec01e8013010e024c2ff8c6b0eee110c2a680c5070e1d9417e403d807a01bc94987b880df006413f8019007a45e403780ab01ee00640e281cd007a00ec00a81070f061c6c978844321e2026412141078a9a0514083842f05b502ae01e8ed900df006401d917903d24a5415b845d1fde16f4055403d807a070400c806f05b6042c090817d2479048601d801905b603ec1a6833908122ec4102410b803201bc16d8107208e00f401d810b095e031408a868722b23e5c20d83d0822b0eb4129410b803201bc16d80fb038200ec066c5450fb245e2037c01904fe0af42de85c30382006401d806f021612bc24980c5019a45ec17e841b022a110c8ac839d017223a2085c06f0b7a170c0e08019007645e4249839d0a8902ae24985370a8901be15e82bf0b8216f401e81c1003200ec08391f91fde1a9c21f80c506da060c8bd8b4303aa102c21d89bf09b606bc0b68fd700de087c91686070b220d3405581b50c522aec7dd92c30e6a1bbc5f28bff086a13e2037c0190d4e085c7f7403da22a00f2027c907173500f600c82d9007607047f7901b1d922b842de85c3018a12bc24989e522f60e742a282528033013c7e0803d0032401401d85df05763bf4037876b0c1a0aec90985df050204c41f340ff8efe092a037c04f007a401400c803b0bbe0aec77e87cf07424a2c3fb860c807b01bc027803b0bbe0aec00c80ff1f5e042c94585df1f5e32a41b4803c821700ec2ef82bb1f5e00f43b59041039e0f9a07fc06f009e00ec15d8efd00321f3c07f807f06d2143c1c0803c80ff1dac7c9406f809e3f040fc81ec809f01bc027801900fe042c08ad04108363a9c908410ba082031e79a83f880ff00643b5806f00760e74411803b00de01fc06340f79e0a0d32063c03b073a2b8203fc2d70a76088a038c2ad253901be027807100de01fc10040ab9cd2263c64f407f809e01c40378019007601fc2a280ab259a03dc10283170c0e02642b880c681ef01fc88a82d881570b6c08584af002a398c64d8669070e4354171407f8076170c2de82bd09264b342b8807f040a181c04a8099015501fe88a89ff026501c60098087012617fc63584430a9a0e1c15a406f8076013c037807101ee01fc16d40f780de103a063c6db01570d3427583e080df00ec2ed804f00321f6c062806f03d201fc16d85c30b820afc89e84930726085c61b81f7015629f40e7849a815707ac3f4828b20ba2f4203fc5db05ae10245d880f7092501be01d87db0bb60b7c16c85c30b820afc1418493259a12842b88eab00de0a8c15291e104f6086c0638c370516165a037c34d03ee01fa027c019007601bc08a876b01564104027812105b645ec86d4121807602ac82080ff1e2a0e040f6839907f20ffc0358442809f1dac027803b1d920b648bd913d07320fe446c929d0d0d0456037803b0bfe02ac02789ff090902ae1ce817880df00640378201007615341f187810ed61fda038c40f05b101be00c804f007617fc493894921ba03fc03880ab03d2005c2a2848505460aac03780c7065e3abc79489bf0b724932063c3fb03d60f2c1e48115018902ae2ff8927129200ec229804f1d920b642e0913d018a15141b584850cb607aa038c04f003217fc493894921ba00ec22987db02f21fdc062836b07960f0c41d8071253a031a038c1f70bb601c446c868680e301c44df807f83620d0a038cf190699006601d8071003201fc8de803b087601c477e801901560aec2ef8fcd026203dc090801709161ed429b8260826314ec54740ab8576177c7e6845301fe048478a407f857600ec2ef8fcd1dfa07e478a8e21002203fc22f813123410066038801900fe46f401d407f803200ec03885df05763bf421d921300fe013c07b8383002e152400c854c80ff079c15d843b0f9e1fdc2a6807f0f6900660388efd01be00ec2ef82bb087640140fc85450032013c80f8383066e07ac3218341166a173c055401980e207e42a28efd007600640f3c10b00220f9a00cc43b00e23bf403f900500ea0aec01d87cf01fe079c76989f90b320064043808f03a10066103803b0906005c7c9834f1366344c7348e790032327a0f3c0711dfa03fc21d807f200a3f0401d85df04260d344df83370d363eb41818167095504c6257849106ca4b3203fc1eb05ba4412038c07f00e20a8c102807f0bfe01c421d803b0fb604c41ce817904360e2406292cd074d05e63fb913d0f0104c603f803b0fb601c421d813104360e2415a413180e2445403f85ff00761fdc3c085db15c61f6c038843b05be11dc06280c7843607aa03fced900e310ec163807f11f201c410380c702f20b7c77b82db188e075406285c10712151403a81eb090a41048348123081615841248131133e18a464f413190562aec0984179887604cc16b83890a8a08141448317069a031475882528267151411340c780e2) (ReplayFast.packedGroup 6 0x17842d5872c865f048c2bc82070b8e1c8439e870d0d7220d4360860f0dde13dc3218b3d085217647df81b709b60cbc80687c48c8725043b38769105119068e186410bce178c576932317d5190635c8b268a6f15e400c82070b8e25fc20782fb112e20243af875d085206d40db834d065e0cdc29b4627a386132407b862713be18ee0f090908c4f03dc8e18627099116ae2d58038865f1bac38c8b5307164b441974627a12207844ea820b8d720dd410544c9803211162e388bd14c6291c53984450bce16948978a2b0bc21cb439785ab26461322222c0190d7228da214c5c710ee1abc2d28444840310a43138201064e24d2100c627085223e41258935173e03bc10046278852186600c8a688853189c214832712821864481442983ee23e4848842912062d2c16882008a1f0dec1fd44298a1e0fec2148b1b0bc2169435c462da122078429146278032187e5318a51071a291a15fc2fb057d18662fc89128aeb15042ba46118dda4242306c58f0ac5180e1bb86108a7714ec46340e982223fe40748c1c8aeb29942ba8a3e8bff00fc155822687e715ec2bc89a107e5041e009810682db11540b645ef802a2a222f5cebf23cd12062f5848082671434099452b88ae14aa2ecc5750ead172e2a886a08b7b17947e2447381fa11ca2dcd0971189165e00c81f08ad30c8c313455b89ae203a0ccc1990c05152e36581ac8a931aac8174543948e29b45c58a3687c30c7c1f0452f8a5e290a2a0c57912d114fe1b69202872343bc1c8914b00a6068c6258c870b823e4c0ad90128a770c9c18f88e28a6f202439d88448a67174c55144259bca13b20d1c23703460c6c94f84250d2d14c60d792988a5f297c1c68a4c8a5329041bd8a4a8a4727f44ef838d13d5143e1bd83751635135626a837307f513e63f48a7e89df177c22f925e8993275434f88f7007219321fdc5c707f61cb42f085a524910fee36683fa897711540c484c5034e43fa255d0ad266912162428956894f3fe42e887c8893b229c27783271151088e11180170b860e7425043d9917a0be41ec449b88a6128c2ef925e8933114c80c824714b1098e09c8262892b0cdc1424493a3224be2248ca091ff1123617c88ce86171cb4399868b0d5a12341858adf15962bd456a8e8115d9123651b8a6d14ae291c7408a6289173c04446448585f228f223ec1c525790f6e132834707b511ae81d801708ee2b3a228c8e1118110fe193831f11a110be2189233145d106e1958fa8883329bc19391f314dd104e8ff8a62881f43dc8c442759ff2179413a8a5c88170f3486284e704f6107c5e843fb88d61c321f9c5790af626aa1f6c98513a226321f3c4a320390f961e3809a86ab1b14867400f86aa003c20643e192c6259c4b2838d12c1017e64d805f1a190ec61d883e1132d0f8e5b7857917e50f862ba895887b32b4c43443d18b7e15821e7c44d0eb10f062bc857315290ec62bc8958875b131c44f43a79276134c5f443a1a26215b489d4395916a134c4fd439387820f2426284bf1ea606047d583fc870748ac59f436996fa2cfc3248c06847b08f42f743658b923db20bcc1f502f1045608a8b788687179c2f18af6817f0f9405f43418bc21cb437a851d12a2412c597433189ca29e2197c2731e410c5e0098387251509f67c9827d002d0c0e18180571f2619c400b42fd89fe148a179cab112e503362bd89b6807700ec06642e3a3964c0a16fc5e517c10b762e4931285b741048008e21092a415a16cc80709a6220216bc7d7079a139a15fc86110da0e3444140ab8156283c2b98a02857b08c473d403b807615cc410420b8b4a082a15dd18d07fd0ade74f8400828b3e4c0a2805706050ad67e68ec724c90ab60af846107aa1312150d27717dd0a762678bf08517390472383af19090a265d3891715b90a0e2e18920841f083c1248bfc85031c8427890930df21e7213fc50d04fb0e4c099427b811602342cc41458b223e4c2ad80910289098e93a813b031909866418e45075e38fa129c573181d09262b9857916f108f611e82491739092e5138bfe84930dcc1bb8b68847b0dd41bb8b48843b3a0c11e4217899e1ff2109c4d31105083e2ba857316d10806240883683fb21742ba8579110d07de2b9857916f507b67218c81075e38f20f4c5c9231d079e1d18fc3208202644d4416d802a05b20e7d1b90d2107062f285e715c9060e2b88f8f002d05e611d829c82db0f5496e41458a1a0c0c763859882670f2c2b34131a35e1302095c3d31fad04862bd8a10822b0dec5d5410b82ae0362083c159079e1c72080c34b031103ee2f38af281ef03dc2bb85750ae6275a07bc0f7140215f45b340f78af215ec4ed40d98676445a066c03b104902ae2bb857b17f901be01e8e7e808f0f0c1b5403d97e22f8426e8bca807715dc2bd8886803300640958019007a00ec0238f69039604040c6403b803200ec010901a807717fc8bc8015003200ec7ca862d0086022c04482ab069a03641a1818903d203c43ed815f0d963e4c14e403d803201bc01e80211ed23d5c135403d803200ec2ff81e9252a0a949498c470b7a17047679305069a00f48cc826b2642242430386651f2a41941ce8139155901be00c802103820b6400c82df227a16f42e18ecf1d9200ec037834d0c0e0a241a1839d15d101be1988018807b087400cc03d1f82))) (q (q (ReplayFast.packedGroup 6 0x1bd42e4851922b60b2c2348722897b2efc49b8ab517410c8e2f0872d0dea412c847895111920c8c53793151449105e36686f52096145c84785b1064e0b3c236890a83fb07f42a043f380ae2c521f2c6f5071a172482588a10ca6457c98a83291196448447343c18a32147427f857307c50e368fe931515cd0e2e90e838107960fe21afc15b06390ab6156827e86270f2c00b42a189ee190a12ac0190065019e036823524a100ce019840e80c314ac81d4033806601840e582550542040c75f8ef52136019c655813d0bc2011439682a50dea0d346d2826503aa480c1b6838523920d7c28e856716e90a8612a861f04aa048c17883c105422abc550841715290a861788a8d05420c4c54d85f90a1d0c4e030816f071a14cc3c9838b0bc10a861788a9684ab00cc03081cb0b4a03360368189054a19143244033881e018401986e70199061632991eb03d1033601980cd097a01843a881cb030a0ab427b8016830b00cc1f98b4102ab148c30f83250c5903361f98a490c3e37a43164033881e09540308103039646dc2a88185030e01a4066815509ee48740ab8f930c860c4c19c83e500650556066825500c23afc65581030396061c2f0872d0dbe1bd48db81850542055403b42a1830e192c1b683f50542087a066c25500c2040c0e58ebf1956154406680f10c820db4325902924e119062f0872d0dea476c28e8a6f05e24702209c50907c9026604c83c70c8226a212ac06104aa072c2074255881e018412a841309ef056c07a8186882701843a884130979095625e825504fe0e1a24fc18d031203d48fd4255881e018425e928b04aa13dc0c6818700d2056c0ab8f9307ca190c320849e89ef018425e928b01ea104e321857f09ee104c8fa90a7135919061e385a9883e0fe212ac061097a16a40c38255251605747c986408b53018425e928b01ea3e4c320825584aa033625b82f1019909565738a49171a48bc12a44bda41a13dc03080f115f2104c524866b0e5a17842d491f7097a14ca335c5c90dea1c343fd84cf219e27ac0f08a508cb705643eb81048543051c27e8f93223205741504231846241cc4ec464b830e116423f4235839a07141528783046a026c1e3926f20463d3487883868347068c6294649854a0d32322cda50f05190e878801687cb163c1f245638b82489c286921c87cb158c2b092bb07c919061e6821e8ba70dec56d45c797ba312a214c5e7063e1c321c5c7350dde1ccc307872d0d7a3efc414420b87162dca0b9d31b1e01018600c842905e2174c1058641081e233c321841314e6134c2f087350dde05cc53791db06da09dc27b8ee30b8e01820b9c5e10e6a1bbc39686df14e615cc269808314ba17940b98ff88c8710a417885d314a2104c2f0872d14e61eec27b464188520bc42e98a2b119e29cc2f383230ae63fe42698412885310a410586410b4a103c50e8ab311b61e7c55f832709a615cc965825503aa0a948778ab71ff22b1c655464191aa287446d8aa3064e03bc2408642885319142078429143a2acc46d8a8709a619042f3911f106a3fe437c8aab0b4e20b428a464591aa10a450e88db150e2a8c2f380ef0c8720dc320c573157d189e4b886d884ab28748fa92df1375020e22a90ad2022405c12a81631d5e02e404140cd8ae6033212ac45504aa3b92301ca6309a609dc51b8831086a24a22e3ca7309a61e3c8148a37086a3b8c27d84db0372400441885ab87921d1a0b9c4d314e61e3c0b98a5709ee10d427d81b9158e20c225bc573096d1336256810908f512de2bd89a2891b29448a28a56887f307c1b54439846e3fdc643905b189510a621f8428875b133426983ac87172f9c1c68ba4865323fc21c8ad084170064194820b05e208040ea8a9111a62a5419384b68227044c8674329948e082e246832905e20c9c26c820b15150ca62d285ab040e15e4511878d0f16298c53981b7865213642f087330e6a183c377838b16a61abc9688273036d16ae26c857904020754848448d919e0bc446d4445947228b43018a3a87b3082c51b42098a124672100c2090b563f0447d820904022662104c20107b216ac7e08209088a0be4523444592a60c9c44d42098b563f041ec85f3088a0be41d985c7091a0cdc160931514de29cc80a8a570ba232942f082090e66183c5a9448d8b560f642228fc105f245942d58fc1091a11122e3c2f91f82298a222c5ab07b208042228327114911167e0895487b316ac7e083d905f211121ecc201130a08042d58fc107b2082c4bc43b18aea0be41d841dd83ba42422d5c201003216964ae82f91dd910a650a83231171092e0f085e703d107f617d81fc841715e41054201840223f449a824b003229a41938b6b17ca2ffc1788ab9085214de0fc8bf4885310a40da871f1e02179c3998af30c1e0cdc9118b5289932d7426988fe87670ecc1938325116d0ece4678329134d0cbe0f08c14836f06dc790420184020cbc1938325228e22dc991893d05e20b3446d8951066e07e416090151b050cbe00c8201119e0ca44d3832314564c8c53782a5148e29cc1328229138229b40fc8a2323b60dd451b4201840213248e18627054a0cbc90481f716f60ecc2f385e315aa4c8c5bb43b38b8e1c841788ff9106a1be454b85a716a2446495f84a30766126a197c627054a09148e184c9040214dc320832f0b4a) (ReplayFast.packedGroup 6 0x40447e78330808b3a24266801507be09144fc8ed3035616641d4804500d6030c05d84ad1a1a326c3348714808b0b8406584c112be008473f8e67193a38cc6d78d9b082a09cc054812d033100fe1f88023057e008c0fe803f0bbe0114031c1d50a2e148c27e92e6807f3a24011851303fa07546c1803f257a122c39687350e5e1bd437785230212034c098895f12a20f9201fc03f1b06075498a83408097148c022ce93091500fe4fc8ed30b3206ac21d84ad12460b8c15e40238a2603e42ee80450396012c01185fb00c600fc134905101ea44cc38d8421253900fe28980f90046011475f803f0762012c03182a90bf61d8c0fd85dd021e405492e82c302823da414b895b071a037c1f683e082831d8c0809291084214c4111410f868e018e2fd876303f6177495f914b04ca067404d4023809600fc2898045039605bc0918245021e018c252814100da008a0a0c4a5090a0e2421d8e591ce610f42c382f9085e1112011cddd1bfe34341a3802324ae3922031c03f0a260114025810f22aa40f419b84a507120f840318e2e821f072c08181c92269011607c803f0a2601140b5804b04021d8c0a081ff0552082c80a82c3021e071c94c839f186e10ac86b41c7838e44d2105c20103fe0aa42fd876302d6177419f834525320e7c210913501be288409c8c7104164534087420b883a07ac59e8b3916361b1c45788f683ff17ec2ee92bf04d6099403592b3033b108489941418ec6050415491ed038e0d1494c8203073e4be20a0d2bf04d609940358f6902824acc08787d709dd05ae0f78763168d011607c803f0a2605ac02582010ec612940ff82a9068e06745108045091107fe6ff85dd0246091495f826b04ca38bc0358f691936137c13892b31c92108424a416b81f2144c02582010ec623c40ff8347033a177400a85510702115c8ca857102d604dc27281b305d64a641e1839b050507fe3b188f10bba4afc135826500d6082c1a681ff026e1542105c5dd066e0cf48328421048507fe88d82ea833b080c92e919c81f3012c01f81fe80bf072c8db81031ed204f2025c1ef007f07e428982a5257e03e401f81f50096067415383f3044e026c02f903d04161f5c132813902760d3419b82e7035a090c6548a1f00fd017e1c4852f0b0e017c72c82d1027234e20cecc0503aa0a9412284ff0b9e3c044a8872d0e661bd438185190042173c24182070246149417e8415182231e4139819d0531082e0fa8405042e1f5c04d405f8416161c2f08e930781012e01f81f50a260a9495f804b0ed6017c1538227207a099404d87d7042e04e409d834d066e0b9c0d682431952287c7c942178bbe17bc8ba925e80bf012c01f81f50a2603e415281d502e6017c0e591550f0601b48288337093e090c07a807f05ad017e49292cb127229b2025c573007e07d428980f9054a082c0258307054e0fcc8aa82e7052e32a41c68b4109fa17847fc872d0dea145c166861e8097082c2b985c903aa17841a0872d262a1bd483983c1139a14a458384290ba500fe28980f9054a081c09182450b920b846c184a50bc238bc617872d0e661cbc381804b007e017c6ff903d121e30145d682fd04e60a64337868305fe0b2c10b405f807e144c02580f90ed60a940ea805f039645540368215a0a20cdc24f80f50725017e6c185e10e5a1bd46028bad09fe412c28c82cb136100fe289804b01f21dac1ef8d830bc21ccc381872d0dea1cbc2528c2f054a38bc95f8207048a0b842b9803f03aa0a9c0fa8265207a026c114840300be432c4e0852505fa0d442bf858512463eac7948e7b1cda0ef435b86950c120ccc7b18e490692377202fc5c9124a194c2388a6c807f15cc289804b1b0603e42f0872d0dea129415292bf040e048c12290730a3a0db410a816f22aa01b493790c3067a017c01f8f28842b17843968925082e0c8a025c2a501f2129421d83891cb2161c19489230396455483c8fad009648dc59340f9854a19b46c18215264e1dac47885e10e5a1bd434580f9056a089c1328e89027204ec114935b0aa20cac19b82e7002e239c06e8147061a2bf215acd830bc21cb437a80f903aa254460284ff0a320db4901874704be302a07cc2a511e215cc07c82271d1204e409d847f26b60db417482e70d4903e615288f103aa145c28e8e8909fa0db423f813701f21d1c1a682e905ce0ad421f4215854a19b46c1821503964554081909b030e0cac19b9203028e0db418585e0842b19b46c1820103aa0ca42f0872d0dea08540fb904a842b2dbc1f1821516610ca610081d51b0617242b985e106821cb498a86f520e614cc10a84c9065114ce10081d50d3e1e5496542978c36041c7af4065852e3cac032452383aa14fc1e0423189ca08c47004513a63a15321f6c4850c3e0be416683ec8a1f227417c88be87c30ec46f4861f21220be41f044bd8ec20bec3c743ff83ea128c395900d080a0e7c999420b8b9e082a1c9c393002d072608181c881030e0487883cb0101097e09983810796097c1ff42bf80320afc30f44519ff242441688480842f0b3432940e9917e0bec3e38217100103066c185e10e5a1c1c36684a901d211c41918a6d03aa09941148a51018206a48248a5281830304537931508a240248244471859a105a165c6cd0ae617c42f485f3097a13fc165851305a211c2165c6cd0cea)) (q (ReplayFast.packedGroup 6 0xecc0dc85e504ea1c3432992cf0b4e1bac37b895f0a2a0db43018a7281470bec4418621016a131c26987fe80ef00fc552803f0046188403b8045007e008c0518a5d14c6179426380b103f20cdc078848b14da29cc1c587330d3205cc216860f04a102c6022803f0146297453184c70bca008c524869903f229b2051c2fb016a21ec263888280ef00fc0118621008a00fc03b81f909161cb437a854280ef0c940f08b592121011601f8aa5004601dc01f804501821884051883114c6233c51b80b11455030604191a2816317242378a7281470bec05a8213101101de01f80230c4200fc98b80231492011403b80b1048207c432d83df01461e343c58a2b14de28dc060822d0a0212c437a868b0e0e145c3e0819f0aaa3d3c0f181d706da0edc20890291f1a0eec0a381810d66093c18780d10c01028e05180c18e5a07e42454077808a00fc030c4ad00c10116011804503e20802022d317007e008c52480450c4202d41ec8a46808b24cc17d888309a2218201fc019004600fc087803f00ee011428780c0808b008c01f810f008902f60f080f8808b00fc03b8045017a030601183b3020d02f61d682f911850116011803f06fa11540118045007e01dc1d9810701821cb405e91ef14c500fe01180dd007e081c03b812300460b8406585fb05e6127484880e914a21e343c589a705fe233c51583fb03c6075c34085e706e217f4072883681d3424405a80e905a222dc19a89ea819700fc03b802303f20ecc6c185e10e5a1b340658ff901d2123401c40e9816a11444f540cb917e03a4487892503c205ca01fc023008a01dc09083b30f0a032c52b803f14b9032e011807702420ecc3c281f9019602d42f28490824301141d9812114c6295c46784d3106a04b4848912f03aa04fa090c3b3024222dc4fe89f109a620d484885e70bc607544e48a0d027f020c100412188aa02f439680b5018317842e8891b09a62ee203bc0c1004601dc087c57b0ae612dc17c894c81f317240c2407780ee03040e5802301f205540838a49066e414c5b280f102ae0d3490e82a10e620f2c27483fc820f18440ee40f980ca0be4673899481a707d406980f5002e07c407c810681a7072c4ad813f0242098a060c02301ba01dc01185c90182055406985fb149207c4848810f01962b9c32986cf028202d416890d313d5050652888b3146d043e0fa81590fae043a069c02300ee03040a0931716ca051c06941419492424409680b505a227c44f5848108e904b652b8a2b0bce20d2060c065171a37a407481e1018204860fa81590fae07c4087c09b01f34c742ff40e993fa133c4f540c19bd22e3406084cf17062c6c5d685d1194a17848ee843517521ccc27e860f21ca4312060cbef17722c9c1158b9880ef008c0e58103030e051c75f80c100ee034a06ec5730241034e06580d3016a27c44fe89d5224a28442e88ee281a7298c52b8a73247228da065c9f7016a2972060c1031d7e01dc901836d0c5e17c406084c714c62ee40f085d1258503063a48a5d03c24b0a03bcebf0396040c0c391b7205205741fa9001128e01dc03940bf8af62f6a05ec6f50b66471c85f40b58af60c9431d40b188a6405c156884081471bd42d990bf01be0db486e901880cb1c445314045958e3afc2cb8200807f179441a40238032008c55281f9004600fc1528aa4807f008c552803f04d6008c28989f2807f008c55282a5007e05bc0118513048a081c02283df00da30d4058806724a2164403289cb002e12bc22e871b0bbe125c8ac4065895238bc73e8d0d04e6028c03240b1986a1e0c03084ad00960d348288337067a03f400b825f0485012e1a481f5266a154412f817d1f4d011601f851300460afc61a804b002a0114058834d066e02f408b8bdd04f602d205ec34d067a0cdc2ef80151d1211f414b809b23f60e640c3925f096610ec02181eb02ce2162058cc3508fa07341a481f5052e026c02583990bbe3a2492e925f137e108c24584730e5a1bd429140458a26008c01f82bf186a3a2402284ad016102d62a58303050902c605e843b017e39ca022c47d040e07341a481f50136100c022404b802e03f40254045804202c40e680b502fa12ec4af84e51c6639346888c9d1b3635541388736807f07bc1528023007e30d402281110182032c95e834d066e0cf40698599013601ac82d828521e2005c837855f2171034e3eb816901a6005c88d927c81a712bc1cc845d25f1032e61a89f91da6166406580d300d6030c20083fd06b64cd2069c5df1d5206fc17540cb9da627e461a8337067e07446ab905b01860a1487882e7002e117c06e894b03590306011811101d2144c06084a90ae606a46a54045807e30d401181d51d120114245872d0dea01341a68337013a01ac82d828504be005c83784fd0abe49e428c409d869a0cf419b92bd093230d404d87d705ce05a42e587cf048e12cc29a9289078e48fc810404d8692177c17593351db61542022c03f0a26008c0f78207048a3a242668015008a4af41a683370196023404e905b04f6251c1d482850292257c0b48ddf1cfe399c7198daf082a09cc017804d03223c32065c34d067a0cdc95e80231d12133400a85130136032c2568043074a11ec23c8c9b0cd2034c4de83f7210e139491b884c81970d3419b92bd040e0b841338285078e1d0c74f8fab095a) (ReplayFast.packedGroup 6 0xb0c3a0906f01fa287c0f39015094208ec8798fad0ac901fe03f91d704f905160a2891f12020f340418626828b07e4030813a8283296c5eb8ae513ea13fc318413b8a8a12b421d812d1ce503761048509073a0f2c06e412585ae044e80b815d028903761c0836a803f11342de40138032007c00993310eea01de1528c348027008c00f87ef003e01545b280230f4a179c03b87e500321e242b9801280ef007c02a8b65011e006401187890fa21f9c3d8807707fe1efc26783770281004e06e87d1002600443d88f150e561efc26788b281bb1f0c2ea857309fe1f442e485e7056601e43e690ad0f7e133c09d40798baa131c1e740778f861fbc3e88093010e004c2e487b1088610d429687cd215a1efc1c384a506ee01da037c1e10225007e00f806f00f10346166832706aa24ea037c1f90046034403793150bf615142c88629094a39f2037c01900dd03460fc85f50032008c09b85fb01ba03440928325146a295421b8a6a824b281c4e9812513dd01be0aa8019026e09142f9820702b20c7c3c38a61146a01bc53841598be62bec5758ac90f4601ba0aaca4f063e2b72037c37700dd04de09b89a5064228a209bc325063e271a09ac0ab1746293c4f48add09fe092a092c377024901e6011801f00f217ec62a81f9026a04dc5d7413583ea17ec00c907100f601040e5865b0fae034c82885990f0603d4181824280f3008c091820705c20c043418659003e07e409184a50a8a034406e8c2f00f204d209bc131026b15cc4598b3e81bb151409a80dc80f3135c2678079094a151403d81cb1bb90346252854517562e0458c8ba301a204da0a0cc550195009e21d8389094a009a092c4ff0892442c77086d10da6049453a409f813e069204cc79901320eac772413b889246b423a4137894a2e5c58c8b8117460e3c21a886f1cc63e647394135978a2eaa092c6f9024904c60118c0e824b172428a85190bd20b242db40dd98062cec2528bc71cb203461c78a191cc5032e2e484f105a20a02054c1e905a21a4204fc6ff06dd01de21a8e5480df17d421a86930f76429c35486eb0e324b441da84fb0b4200ac0548197136900e65be837b175d009e11e812d1ca9007e01380230246081c17083010d0a185c03b803900de07e409f85910c521514478813908ee04dc64f8e5d1bc2007c87a407598ce2bfa037c0dd054a4afc3a3931502da126c01e84e503f210ec09680538a8a39da01cc0270046048c10382e106021a04358807700de00e40fc85910c5219b41ef80df0a8a014c258886305b639a420685ab1cdd01be0138077004600e406f81f90cda0344029c0190766014a01cc077004e01d40118123040e0b8418086850c2e07e448080ab02460064103843b025a151401c8d07007e027c24e8c95066e04d49ad40278196008c091820705c20c0434286170cfe18e401382a501ba07e42a285910c52354471a88f10b26327c6ce813b024a3782013c02301960e84091820705c20c0434086b100ee006401383df0aa2036c92581f90a8a164431483a51cd201bc2589029081a0db40d08419074e0112079c02301bb07e409840cb8a9e008c091820705c20c04341866f0d021ac403b802707be154406d80cb054a4c5495f80171d122db410481690a8a12c480883cd1f5613b4201842b077e39bc7138f771cd5032e011802701b601dc00c81f90a8a0304272803d1a9e03740f88e008183115480883cd128e3abc5e8402780ee009c15280230246081c17083010d0a185c21d812d03f215146a283071c56164c0108c94804f01dc21d8023025a009c0fc80cb0a8a00f42728e76804f008c096843b01ee048c10382e106021a043198467003207c40fc8545018235146fd910d059e009c079413f8cda304c3a3808188ae0202098c591087615143148e79025b08745f6890d167504861db87d51819043e4a184d317e101be272806e820f1724761931305a229aa074c455182601f2072c50103c217c422a90fd12ea0edc159822d0a361c2203ed011218a01f480b8947035e2d8a029c2df123e02ac05881d500a6284a06ec1d505a2014c4d240d19826102a05ac383180d02c62e487210df2412c07c8a6a8073240401c80b512862fc45098b7d03aa09b201fc045016200fa065c45309460f9c2f784928163172439086f9008a412c05889dd06ea274a060c90120520db40f88075008a02d64a18a7514260cbc5be40458b9201149898a06816307842888a450f7a28d2051c455026101de08180770392072c1529327030e4af48aa8337067a116404d847f25b247ec27c842b027a0c0c142802104c901de00c81f102061b9c0118123040e0b8418086810c663afc0b7807709ca00f446e80c903f215147008fb11a9d01de08181cb030e057446e405389ca00f42a28e0103c229d2022c5c9017e4c4c535403f96660dd45b8403b97e213445be40238076008c00c84bc8047008c01d803f0ae615ec3bc403f807e00ec011801903e21d4418b8200807f00ec011808f215a126c02a8b65215a1e8402991b700321dd43c284a6807700640118045096e008c01f804505f600ea022c07714c6011403b803f154a29440fc848b14e61cb43dd8a3680ef011401f802300ee02d4310407785f6220c267886c808b01dc022803f0046028c5318023007e01dc02280a3118620c42e488cf14ba)))) (q (q (q (ReplayFast.packedGroup 6 0xfe2a68dea805b001402a80050092017c01f8023026e0014024812305c201845098a33005a04dc05581f30a9a018a016c975074e01bc0168293127d00fe002804900be008c09b800503e60124509803f146615340558063123e240422a80dd0181018e61080bd017e037c1b6902907ce139401e8e00807f151c5098a3303e604dc055806301be00fc48f890101b6030201fcc21026e02ac2e480bf0e4200fc1b686f904ee13cc11840639842349c07c891f120219b40744061946602ac180876f0ee2264c4a7896d11461a042f384d3017e03e40f4802901c6140c28285fc80ab0d4c82985dd21190126024802314ea008c17b889880930014011899c804308a48e9859e803709e46a94015a12616c438b4013857610ea002c023000a01540098b650f4a1f4403b80190f121d6c3ee877b0fde15ec18f85e70e9601242e480ed0f7e42b43e684c7017e10a407c81e900521bac070812f0a061414357915706fd001600c802314ea0054030806300460c7c002833715fd001619382cf063e0b341528245040e008c1a68aff20a62d940fc82290c521644068817d02fe34cc69a8d29000a09c4010873f00363112031c019004629d400a831f00c24c540118afe80c3005400c802314ea0136011920a8087293c3098adc802b010c00a8013004607e43148591095e0552021c0150026008c035804300c2012a021c0150026008c021804b895e08f41c4812d08763952021c06b009a005401180130032019c05581f900862ebc44584ff05be041c23480a914e9010e0268015008601ac01180190026019c16f80630bbe1d040258019021901ae00a801300460064075811103f2012a031c5c901561cf4369814121a604d2025c4af0289010e0118015004e004c00a804b0086018600c80988097008c00980150952006407581110096348c0318873183a0134030824908e9018e4358b9703722442030c013002a008c254801901d604440258d2310e63074021804d00c2251c031833f068e18d47d58d311a9a350c2cd813080c70d3415280ab08ea2eba030d0110b7616fc2e1862505d5012e0098ed313f2005401180430356009c0a481f90b31010e00a80130952013401185c90086139401e80611bb6012c16f801900ce02ac39e86d30dca2ebc1b381cf025e21e2030c043036a00f416f85c900c209240414061836a08d40558082808712a400c811101d6139401e8d48802b013401180150086414c0fc82290c520d5c6064045848e1542021c015009a004c011804303f2018400c81f9139630345ab836d00890186009801900460e841a185c90c52194c37b806108aa1b6409090fc808b042486d404380460054026804503f2010c152815c80c32fc46068a75181e2f2c5f08c07219e0b2403c4045802a03ca021ca13181a303c1268c06802b0134009801900460054021806100c60b0419b8b6503f23fdc0cd82df24ba158402285a909cd018e03181f9067e025c035845324ba41bc00c918709cd01ae03081f9007a139403540838eaa2fc2035c545095a39ea031c061038200640318349068e07e4058808308a6027476b827b00d643c4997914d002d02c600c80ab008a020c86d854501be02c40ea82271f2a0ada041c03d17e2250c44c86c9181d018e0fc80610382018c152834d13f23b4c0e88d570176030c275866508020ff40ea836d0fd241042a2914d1d8a00f47ed8b3a80c707e4089404581560112030c08308aa404480b81af079a05b44b886d903f212ac417812b06924ccc7c289a90cca00840724043802a004c021806103f20cfc04b809500321664101925d0ac206f41eb824708fd0186021801500c21c3c5b240618046004c02680150086012c0e081f90bbe092400c85c90ca600fc37b8062808b0db40224043802a004c030804302c22d92021c09703f205b402183a312dd0186009801503f2013401185c900c20cdc62a80430bbe092432986f701fa018e00c854500c60c1a07ec249003200fa072cc3d11310186009801503f200640118061025604141a681d1017603941608ff70a8a07c411340e582da12aa030c1f90275010e25682e2802b0134009802300860cf4072834903f201842ef8453002a0b9c82880fd0b110396011804d01ca07e401182df06d1012e272803d087604b42568e708087010c0fc812703ea00541528783207a012c1a6412780c2010e07281f905be172412486530dee00642a2803f054a0d340e68043044e075429180df0161044e92e817881cb115407281f900f9039698b8c5503f20da2026c023009a01fe14e8bae809b008c8f1807f0226004c00c802302b20b640b380e5054a4c740fc89cb03060cdc5b2834d0536013411340e580462d6c1d391a3048207c41ca897503c203941168d25024e358a0b3c4ad0a92251c0d580430231056698b80610cb605640aed1330f05056632d931702de0064103824103e207e42c886290a8a38d41138e031c2a09bc7ca87451a2505562a28e7c8227008c01d407f8026008c03f8112828b15146a5411380320104838807b0133019c04c407d824a044c03e4099a62e09fc1c3809880ff008c00981f9113205142ef845300fe247c48083cd2022020c87e85c50ae249744178349187a2d347ca83fc80ff151401d81f5002a01b4152917704ce00840258166802b114c2ef807f002a) (ReplayFast.packedGroup 6 0x196403c8f23075e3f4c6c640799b2601bc6d44075992e316403a8c6280ef072c15182ab2666050c0e184a50906047401882a5035e061c07a808f0092063c091816f040e413c947851f13c6087c182921d069e165c10d807900ee01ec628814f18bd01ee7b0801d1bf501e603c8f6100f600746f9407b9e1e196430a820d1bed01e662e814f189901de2038f0f0d3a0e5a038c4272666070c0d78101018e01ca024c03103960a941558427020a06bc0a181011f463f2a018c21b03960164211810500e200c40a181af020240e415282ab001601cc151804900ee4c1c0f5404980b23834024855d054101de02c8423020a06bc0d8831b00ee0a8c002820480ef07e40624071839601642118105035e06c40809039031e05bc0918219043601c203ac06f1e1d01c664a80711e1e31a2038c6591e46320c62b8c61019e3f4a037c6570c8e196479180cf0dc60544241806b8962139202fc05f1349019e0e6809a80c7072c0664061800a05c2027c1b120c90126078823e808f0e041b5839d23cd010e62583188083140474686e10dee446201ec5cd064e1c8201ac58107d5008628d868c800b008400287e280430064010402d89b61762011c39b008d00860108005123a3002010c043000a008c020802d1d7e00842fd8bff14d2289c5cf8b6b165a2bcc18f84d4805b0084021820103aa001447e8041004617ec5a380fb0a7601842ba8a2715de2ca45cd89310566013c01a40218046010401e802100da0a942fd802c804300145ff80050086008c0208ac70fda17ec07d853b00c215ac5fd802300822b1c00287ed008601240028b9f165a008403185cf0a6d018e771909909b6111c225901117a901867fc8b9f126a008419a402d839645543c181f9093e0a1422d81248047008c03080050876009c252802d0ba21784596872d0d9a2e7c3028b6a805b0e245da8b7f163a35fc5a74023800a2ffc030803d0082008c0e48005054a072c8aa8ef5066e00b42f592d90fd247ec8008635060607e40314023800a2ffc0028bbd008200f403081f9054a081c885800511fa019c0118b6b144e2f946008bf50fbe1f8449a81b70e3d019e95f80050146018c98a8f4702da0e149014061808200f4030806d054a072c10a915480c3001403081f90fda30045de8021173e360c9514061807a010403081f9000a2ffc031cbe5177a2fd4596809f17f5018615292bf262a07e47448005027e154400b8b6d02d2404426d8bff18022f9449a8b2d1b064ac2020c0050081015696a92ef00c100f60028b2d007a0152020c04114d1018650c83f880ab00145ff404d8a0e168a01fc2791af900f601e803f05f20014534403f97e200f40028435040e15340f98a0303b60a4c6fd8071007d00f601e8049800a2f9201ec005007a2662021c005180100f60028a69009207e401e8005008619b45c380d30fd9012601e918303f200142fd8c01140a2fd45798f010aee10a4396403d800a00f40fc8bbd09a6131c5fa8a9917aa24d404f8bfb00fa115412b403da30607e45de8545007a28142528577064a30bc41a8c00807b10d45028577064a00f45fa8545071e300441a80fb18520b0416d4043800a010644482fb180100f65de852d17a9008e2f28bd4804324d453480ef173d001600c8023000a00840f787890ee6077c3d887d10126021c3f7854d088610d46fd4029889a14e2012cf5d0dd240c2010c02314ea0084014816f048a012409180050046072c031804d00860b042fd8b6520a60cdc98a931702b613948aa83a1008200f4147825b04ba063406f921d004a077c166899b00aa264a012cded1c0236c46718547032a188c2ee80251d0a37c202ac5c9206e03e4216843303be1c6c4c140438046094c0248021005201340e5800500460154838804100ce01b482881df01be010c2678aeb18da18ac33c85010df201845f4404395ba010c31586790a021be45d380618a3a0db43cc405580920084014804d0046018c0e5800500aa266c57d81df063e3b0c07c917102290156011804900aa0c7c57f4055804600140e5806300aa077c76180f901be414411e40558b92262c4b6831f085217dc06587190cfa0db41bd89830ca220cc828404da64e040c00280230a9a04b421d929b1a8a0b446fd402d9d1e1162014c02304a6001402a8023005201ec010802d0b9201d432986cf0e421be4026892b1222165447a404d804601ec03a8005133a077c07c80ef175d00a60118021005a0124129810f005100b662a9315249500a60028023005245742e480f903d23b0c06f85b106da250c02a83e7205200f457f856917c100a6002802303be2672010c021004629d2010c02d00920084026802300c6001451980ab02460b84030807f0051019e4c984cf1315018e62a931705bd00a6847816f0b9203e439081e91d8600a433385030a0a018c60787190cbe0a4c2d08259014a0842031c3010ede1dc44c5868101ce17f2030c0231425008601680490046019c03d80051466048c17080210bf6414c031822900c1019e88691e880c328cc05580611425018e2d78bcb175e156c4a140618b9203e439091430cce18f445180ef1315008603d8a330156172409b8c5501f20184931872103d2199c27e805f228618f401091390511008603d87210c1e199c31e82930041017e4f480ef116900b6011802d14e9)) (q (ReplayFast.packedGroup 6 0x41c00c80eb0562007c03281050072112c38980790d7e1bdc36782d317ed007e0c8810f013a007a012c013006a08dc052831a802700d40ab8013046e2f7401f401382be051c0078113022a042406580f30026019405e40138226041401c8040801f0424095806d0282045400c80bb001e051c009818d004a01940a8900f021d0096079804901a5004e0958141001e056c0a380bb006a04240da81cd06961e0c01283150142043c2ed90fa801f01b400c863f031600bc08b810103960d24007883f0632004c16280e1021900d601a815f028a044c03681410c7e062c00c81370b22072c1a48055264a0c620a2c03502be050c06583df022a030c0a280f3026e05c40a983b7032600e201ac03501e605160658141022615e40a1812b022a030c0a287190dea41cc0ea8390828b08dc0a2859d0afe193a0a0c23700da1e0c1a38158806b050c065854f033a044c08a81370b22006401a80eb0da2015408280490cc600c202ac14300ca01540a0814a833b0ee40b840bd817a043a0b8c54f0196050c27f8115018604dc2a9416d82da05c499940c3818604520c0c15f0301066e1768120833303ac07780fa819b027406680fd0c16065e226810e832b051c0bf419381ce05fa0c8c10909ba043a093c4c70996049a0c7c0e701a10106225804080c30de40304185896211920c1c4b109d5020e26080828303130c041417f898a020a0bec3c5010505ee1e6808282f30f4c041416182c2020a0bac3d5010505ce1e4808282e31384041416d89c6020a0b1c1630105057e0af808282d71184041416988c6020a0b3c45b010502963bf80a481031434040403f8efe00fa0aec5db053d011e22b804682b3486c0d14155a44e10e20a8c43500c1008628081e10b160acc010414f887604b4616414b8a8a39a20a4c10909a603ea07ec2b3056203f20a2c2c506bd04a603f8120817b03cc03083750252020c22a815f0179032e0658c008093032c02440cd8196033204ec0cb0139017e065805e8287032c60340b5819602d201cc0cb007100ee065803a804f032c013404b8196012a0a0c0cb070504b6065812c827f032c11e413d8196083a055c0cb015504ee0658c54826f032c314413581960aba098c0cb249504be06583a08257032c3f8412781962d7a092c0cb1255048e0658a4e8243032c4ce411f819627a208ec0cb141d046e06589fa822b032c607411381962df2088c0cb15fd043e0658bca8213032c5f8410781962b02082c0cb175d03f60658a8481f7032c4a140f9819627ba07ac019264e00ca079c0cb181903b60658a1281d7032c53a40e99d2e020a073c4550105022e284902d0116025411c860c81cb16d404140cb800a032a071d029010503861c0846a81bb4a2c90140d382b60432068c4bf0105031687f8082817701b404180c502be00bc08b863f01360d241e28636809330040248baf0176037c077917f128502ee2b685e300122ebc5f880d10df61be436990d308da44b4041844717961f5c01e894300da031405d900a81a32ebc3e58060819f05ec03040cd94c6233451492a914a9032e06582552369032e12a8618818f0dd403040c5838a45aa061c43100c1006e00d881a81830ddc03040bf820616e2052c0a50a12321a05ec81f23cd02ee0af802f022e4cca058c37300c102be028803080ff006403f40a982ea1b6a03fc00500fe0bb417c8ac080ff081c03f8a7481072f8400c8a5d000a4802018c03101062262053c56b0571029611b85c6813f027c1fc405180a2048c018405780ae016404880930e99028e1ac838480cb006475f80338066019444c40a180da004c861409f80b20c4a04ec6771795004600892d88133113436b4011802223c47c5408385e20064418407d8b9201f2011c50b004501fe00285a480f7136403d4079899601e2038c5cf00e100362c6800c80fb15b43e9407b8afa052a03cc56f24d101de2e683250aee1cf203ac50106c901c62ea8bca80df14ac00b40658062014617782f50093006453a403f8b1e4aba019c005081d00c600c80050062462450d40318062001417d8ac08063001441e402f84660ce418d402b91de139200ec4b107b90026002801900fe0194178800880370014019400f834e3fa481140099546133c5594003805e014400740018436072c030811d0002000c143821918d1000610c800080070a8c155811d00620a940384001868e018408e812302de081c01f8403084e10ac004802b014e006c0ca81bb1ec2196432a80010006007479186f104f23f4c03c8d9280370024015803f0856109c0e58061023a00c4091816f051607b409e8103094a120c03d81931af20ebc6bb4009807e10ac213840303960a8c030811d00620a94091816f027a050c32e8103094a120c0048c97191e31fc03e805104f206040508d5280131974057801b03263c3c32c86551e46046c08f80090de20124172828a809309e410d82608037313c62c8c4900a2006a01fc1cb05460aac030811d0062048c0b782a5040e070c999808f031e06bc02481430cba1294241807700ea01ec03e80af1e1e19540378c4f007e3122037c6591e46047c03782e518b501f663f8c5118be15640a78c73060a08ea03dc2071ec2029c001801d0376196432a8f230e4a01e46bc803f1b1d01e61d78d670442362a03ac28b00ea3d8405380030376) (ReplayFast.packedGroup 6 0xe00180ae80170c9c01f40038006003c09b8001029203cc2f18129028600640659183025e002c07582a50e1600f401f400b8292178c1d992630036093401a87b6800704a400780190012164409b801507be032c8c1812f0a8a00140018063020603ac6a882d10b2e380a001c137001200440a1807101e6141c2f1814922ce002c39e870d0e4e0b743ea92630dca1c0403083b703a60334290800301ce03240214015801e04dc2c8843b025a151473c40138022039c0bd802b0071003e0028009002a004400983a50a8a0024008800f032201ac023400f8012004401c800f0409011e05a8e66807305ec0c74015825a10ec004801100260e942a280b51cc1004e00480110a1a004c040856109ce0024008841f085604b42a2818f032239da009c009002600441e5817500d60644096805280270f2c21d400f812a3bea004c013002a04440048327007e003a004c0090292173402a80490bee19f40238005006e003c00482c7007204ac0124047801205242e680550092194c3678009058e00e48698104804b0b540ea8022801f012401280090292173416380550766046c0239033001d012601280ed020a178c07985af0b5a17942f6800902920b1c02b80390046075436a4025809a041400480fb009209140238325001205242e6811501de009403b864d0da63bac8ad40258b5e0b5433d86d3004a0422024c015022100ce02780ec804b00241638048802b032c0048149063e179c02a80150209003e00482c7023e017c89680f8801300940078111025200941638009000a018c01940098b9a009408a800f027604a418f800900aa032c3938689054a081c122804b00ca04fc1c4812d087640dc0e581d916ae370c056866108360d32012c2c7004a000402c80658276032c00480550b9a1c8437c851d0182041202cc0010196078408f813b058e009402a8009002b030400a4055822a15cc065405182a20422021c16502fd00b60a4873d0dde1abc0a4873d0d86037c073847f06da04b43c883e902ee0edc092802d01a100fe00780fa8047008c0b08089012e010c2e1833b063608dc079822901b203ac007814902fe0edc065802f226d008e76480eb0046001411b8265054a00fa011c0eb000a008a024c10f020a00e489640238b9a003c07d83270292041c17780310092032c007814901f60454079856b026200f437c850100fe0484152911906da031c0608113020a099433280e701ba4acc01187468093045407980a70e02175c0a140478002045400281490092004c2e682c7076603b42bb86531dd6011c08382b1009f0b54026c1e101950126023801301da04242f180f30b5a17a42f282c707660524008810501f60544236874f0da2136c36080e5022602c403d40478026004416380398332041201bc2b1020d009e079813100e9004605782770022009c01c80db06da037c152801901d6128c032814903aa032c61a88f1027a147437e867d006e47c47614039802200640f74027803207c4008c0af0946009c216812d04ee0044220806e804f006401380330ed62b1a013c43b004e00640198441158d009e01380ae806f03ac017c32701f5009e01384a3007205742a2402788a637ec0578ebf094609dc35d814901460db430e80cb028613fc61681f70e2e0b340754025949200041d9401f888e039c26e84c70a71002e0a180f3026e0132000c013001e0b1c0f88027001600940098325003e0644065857b0002051c01b810502ae01ac007802f03c203c47008545082600340458069017e12b46fe404180a20102013c005020e004c00f800f05de009c020c6e70061007e00c80331d7e007a01fc19b020d00e62299126806b046c0a8811c803f007c0004025801e03b200fc10902b6051c00980192282002400780f10016179401780ab01da04540828077064a112c3728051097200c41db81cb1f26159c82a834d051e054481b4013803203aa005c15f002500065b2800f01e20094000808d00161e6c00682048017072c057400196ca003c0788025002600bc00f8189030e037c00083b72072002c04480690166060c09380f7006a0c6401c8191096a089401886e71df2450409a811f02460c9429c403981fe181a01ac00f005e03c4012801f0312000481c800b0166004c03483ef06c202240c183b7030e037c86b8191096a089401886e70209002e005807300860b1404f4001801e00bc0788025003e061c0c48013006a060c044810b067637940398563243a0b142738047021a02a4000834c806b003c0788025005e007c0c38189002600d405c80b3007200fc744840901ae06141ae8363094a033a01fc00f01e200943a68311005e00fc27b80ae807f16247c984e70a7a158201cc00f005e03c4012801f031200d405b834c806b003c01780f1004a007c04d8c4b036500be02b80f08027004c02c8087011e024404993330301004e00780f1004a004c0bc818102fe10ac1e84025a5760c7418d85c10519004e00780f10026007c0c48187243a485400b831d01d205a427b804f128e05fc01880b30abe03542478118803f0714033401382d605d40bf400f803e004c007812b005e045c012803501ce009a01ac02f022e05fc04181a7084606246259185063500960b3816d0105007e009800f0226030c08a803b0212032c2e485e5004a03cc28083b916ca))) (q (q (ReplayFast.packedGroup 4 0x1dac00f800b002e0074011818f03aa251c75783f9019604bc1b68026803b04c407980090b9a00040a48011013a032c0978501006e065c74a40178012000c000801b001e1dac00f800b02620064075824502920c1400883b71d7a005c1a784570a5601142a881730272064432e80f30b9a032c097801d0e4e14e40f28705045d005e1db80090006000400d800f0ed6007c005813101e6006407581490022005c0be8191004a032c89b822907b50096004800102920754744801d81e6173400480cb025e140432991d90a71005e004876b242a004400e8425018a058c00b401f8a1208dc0aa81332429003e00c80eb000200bc014801b0006142404283b70012000400c80eb0b9a05240088115144e043c0078019003603ac00280090022173401480570006142404292af022a289c08382b102120edc087801f022605d401292150a4e053a014c019003603ac00280f302622dd4014800b8032006c00580ea8053173400081490e4e1b7400480110256043c0848115022600dc01281910e71009600081490b9a17dc33e8009005a009200dc01900020ecc0a480030012004405580cb00360424075811501da07840a88e91211e03cc375800d09ea0644009401b800200560658149003203ac08980ed018603ec0f0805d018e1e5a007c1910051) (ReplayFast.packedGroup 3 0x140488c86f30d12043c22786f50e321c1407385a10b3a03b40838111052a0a442c1830900421a8c1968006801f0024073801123ce0db4000801900162924001800f01962d5c00680f2801f0024020800b80020064075800f00160c7c088400f829200ec07a80088017000c004800b027a0034097400b8196006407585cd000204ec0058113025a031c08a87911d8a01fc02d81d522ee0482005c0030012002c006c00d0025002e00c80eb0b9a000409d87270e0a17dc3478653000a03f400480e701e6140428d81d503be048415282650452155c08883b7032a3fca000c0050006006400480110002052400d80eb001e)) (q (ReplayFast.packedGroup 2 0x1400180190012002c52480070292003c00680f301d603f4009836d16ae032a009c14900120034906813b0b9a17dc33e80e301be00ca007c00700160052003c00b001201040078009000200640058a49000a000c00680f301d6045400480e70022479c06583df0be20db40b780510012004404e80fd00fa) (ReplayFast.packedGroup 1 0x90022043c00080090022000c0c880050212045408384c702a2403c04c8147029a00c424380fa8003000408840038002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27408 : (runProg 6 (evenMask 217) (s27408,get4 s27408 0) p27408).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 43] [57] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6583 := (m.poolC false [30, 39] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h44 h52 h63 h64 h66 h75 h81 h83 h94 h96 h100 h114 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u19 := (R u83 Z917 83)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u128 (R u126 (R u96 Z3294 96) 126) 128)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u120 := (R u128 (R u126 (R u96 Z3305 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have u67 := (R u83 (R u71 (R u65 Z126 65) 71) 83)
  have good : Claims4 f s27408 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4744 u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u83 (R (R Z967 u67 67) u81 81) 83),(R (R Z5300 u114 114) u120 120),(R u83 (R (R Z967 u67 67) u81 81) 83),(R u83 (R (R Z967 u67 67) u81 81) 83)⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R (R (R Z5862 u63 63) u114 114) u124 124) u127 127),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z3321,(R Z7564 u52 52),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4887 u112 112) u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1165 71),(R Z5425 u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z6852 u44 44),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3582⟩,⟨⟨Z478,(R Z5010 u124 124),Z478,Z478⟩,⟨(R (R u28 Z1419 28) u32 32),(R Z5653 u100 100),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨(R u57 Z2512 57),Z7022,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3786⟩,⟨⟨Z683,(R Z5145 u120 120),Z683,Z683⟩,⟨Z1743,(R Z5759 u124 124),Z1743,Z1743⟩,⟨Z2826,(R Z7266 u75 75),Z2826,Z2826⟩,Z4260⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4778 u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1009,(R Z5333 u112 112),Z1009,Z1009⟩,⟨(R u71 Z2016 71),(R Z6395 u52 52),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3375,Z7713,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z336 7),(R Z4914 u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u96 Z1210 96),(R Z5470 u120 120),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2241 u75 75),(R Z6884 u75 75),(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3645⟩,⟨⟨Z519,(R (R Z5035 u63 63) u127 127),Z519,Z519⟩,⟨(R u62 Z1509 62),(R (R (R Z5679 u63 63) u100 100) u127 127),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2634 u52 52),Z7077,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3833⟩,⟨⟨(R u7 Z723 7),Z5197,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1813 u67 67) u100 100),(R Z5780 u120 120),(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,⟨(R (R Z2904 u52 52) u64 64),(R Z7339 u44 44),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩,Z4392⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R Z4820 u114 114),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R Z1074 u81 81),Z5368,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z6744 u44 44),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨Z3428,Z7781,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z368 71),Z4943,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1274 121),(R (R (R Z5508 u63 63) u124 124) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6905 u75 75),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3675⟩,⟨⟨(R (R Z596 u75 75) u92 92),(R (R (R Z5055 u63 63) u120 120) u127 127),(R (R Z596 u75 75) u92 92),(R (R Z596 u75 75) u92 92)⟩,⟨Z1591,Z5709,Z1591,Z1591⟩,⟨(R u83 Z2659 83),Z7158,(R u83 Z2659 83),(R u83 Z2659 83)⟩,Z3876⟩,⟨⟨(R Z784 u32 32),Z5225,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1897,(R (R Z5810 u63 63) u127 127),Z1897,Z1897⟩,⟨(R u121 Z2962 121),Z7456,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4588 u63 63) u127 127)⟩⟩,⟨⟨⟨Z269,(R (R Z4858 u63 63) u127 127),Z269,Z269⟩,⟨Z1114,(R (R Z5401 u112 112) u124 124),Z1114,Z1114⟩,⟨(R u121 Z2126 121),(R Z6777 u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3517,(R Z7825 u52 52),Z3517,Z3517⟩⟩,⟨⟨Z443,(R Z4972 u112 112),Z443,Z443⟩,⟨Z1341,(R Z5559 u112 112),Z1341,Z1341⟩,⟨Z2438,(R Z6955 u44 44),Z2438,Z2438⟩,Z3737⟩,⟨⟨Z641,Z5104,Z641,Z641⟩,⟨(R u65 Z1698 65),(R (R (R Z5737 u63 63) u112 112) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7201 u75 75),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,(R (R Z4048 u63 63) u127 127)⟩,⟨⟨Z882,Z5269,Z882,Z882⟩,⟨Z1925,(R (R (R Z5837 u63 63) u124 124) u127 127),Z1925,Z1925⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z7488 u52 52),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩,(R (R (R Z4691 u63 63) u114 114) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4750 u63 63) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u28 Z981 28),(R (R Z5306 u63 63) u127 127),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u7 Z1986 7),(R (R Z5869 u120 120) u124 124),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3326,Z7660,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4893 u63 63) u114 114) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u83 (R u71 Z1172 71) 83),(R Z5445 u100 100),(R u83 (R u71 Z1172 71) 83),(R u83 (R u71 Z1172 71) 83)⟩,⟨Z2216,(R Z6861 u52 52),Z2216,Z2216⟩,Z3589⟩,⟨⟨(R Z487 u66 66),(R Z5015 u114 114),(R Z487 u66 66),(R Z487 u66 66)⟩,⟨Z1469,(R Z5659 u100 100),Z1469,Z1469⟩,⟨(R u121 Z2544 121),Z7030,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3805⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5151 u114 114),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R (R Z1764 u66 66) u100 100) u114 114),Z5764,(R (R (R Z1764 u66 66) u100 100) u114 114),(R (R (R Z1764 u66 66) u100 100) u114 114)⟩,⟨(R Z2850 u63 63),(R (R Z7274 u44 44) u75 75),(R Z2850 u63 63),(R Z2850 u63 63)⟩,(R Z4308 u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4783 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1023,(R Z5338 u124 124),Z1023,Z1023⟩,⟨(R u71 Z2022 71),(R Z6647 u52 52),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3384,(R Z7723 u44 44),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z340 7),Z4923,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u96 Z1222 96),(R Z5475 u114 114),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R (R Z2291 u112 112) u124 124),Z6889,(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,Z3653⟩,⟨⟨Z551,(R (R Z5039 u112 112) u120 120),Z551,Z551⟩,⟨(R u62 Z1520 62),(R (R (R Z5695 u100 100) u114 114) u120 120),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2642,Z7094,Z2642,Z2642⟩,Z3854⟩,⟨⟨(R u71 Z739 71),Z5208,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1817 u67 67),(R (R Z5785 u63 63) u127 127),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u57 Z2940 57),Z7391,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4472 u100 100)⟩⟩,⟨⟨⟨Z194,(R Z4839 u100 100),Z194,Z194⟩,⟨Z1078,(R Z5375 u112 112),Z1078,Z1078⟩,⟨(R u57 Z2086 57),(R Z6755 u75 75),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3445,(R (R Z7792 u44 44) u52 52),Z3445,Z3445⟩⟩,⟨⟨Z387,Z4947,Z387,Z387⟩,⟨(R u28 Z1290 28),(R (R Z5530 u100 100) u124 124),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u62 Z2354 62),(R Z6911 u75 75),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3691⟩,⟨⟨Z602,Z5064,Z602,Z602⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5715 u124 124),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R (R (R Z2715 u100 100) u114 114) u120 120),(R Z7167 u44 44),(R (R (R Z2715 u100 100) u114 114) u120 120),(R (R (R Z2715 u100 100) u114 114) u120 120)⟩,Z3881⟩,⟨⟨Z795,(R (R Z5234 u63 63) u127 127),Z795,Z795⟩,⟨Z1902,(R (R (R Z5815 u63 63) u120 120) u127 127),Z1902,Z1902⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7469,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4620 u63 63) u127 127)⟩⟩,⟨⟨⟨Z288,(R Z4865 u120 120),Z288,Z288⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R (R Z5407 u63 63) u114 114) u127 127),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2145,(R Z6791 u52 52),Z2145,Z2145⟩,⟨Z3534,(R Z7832 u52 52),Z3534,Z3534⟩⟩,⟨⟨Z452,(R Z4977 u124 124),Z452,Z452⟩,⟨(R u83 Z1385 83),(R (R Z5566 u112 112) u114 114),(R u83 Z1385 83),(R u83 Z1385 83)⟩,⟨(R (R Z2450 u112 112) u127 127),Z6981,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,Z3758⟩,⟨⟨Z649,Z5111,Z649,Z649⟩,⟨(R u65 Z1704 65),(R (R Z5741 u114 114) u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2771 u125 125),(R Z7227 u75 75),(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R (R Z4119 u63 63) u127 127)⟩,⟨⟨Z901,(R Z5275 u124 124),Z901,Z901⟩,⟨Z1945,(R (R Z5848 u112 112) u124 124),Z1945,Z1945⟩,⟨(R u62 Z3181 62),(R Z7518 u44 44),(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R Z4716 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4758,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z993 u19 19) u52 52),(R (R (R Z5311 u63 63) u120 120) u127 127),(R (R Z993 u19 19) u52 52),(R (R Z993 u19 19) u52 52)⟩,⟨(R u7 Z1993 7),Z6029,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3337,(R (R Z7683 u44 44) u52 52),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z325 71),(R Z4899 u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1186,(R Z5457 u112 112),Z1186,Z1186⟩,⟨Z2223,(R Z6872 u52 52),Z2223,Z2223⟩,Z3606⟩,⟨⟨(R Z492 u66 66),(R Z5019 u124 124),(R Z492 u66 66),(R Z492 u66 66)⟩,⟨Z1484,(R Z5664 u100 100),Z1484,Z1484⟩,⟨Z2570,(R Z7034 u52 52),Z2570,Z2570⟩,Z3823⟩,⟨⟨(R u7 Z707 7),(R (R Z5175 u112 112) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1787,(R Z5769 u112 112),Z1787,Z1787⟩,⟨(R (R Z2872 u120 120) u127 127),(R (R Z7283 u44 44) u75 75),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩,(R Z4324 u100 100)⟩⟩,⟨⟨⟨Z141,(R (R Z4798 u63 63) u127 127),Z141,Z141⟩,⟨Z1046,(R Z5358 u100 100),Z1046,Z1046⟩,⟨Z2042,Z6713,Z2042,Z2042⟩,⟨Z3390,(R Z7729 u44 44),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z344 7),(R Z4931 u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1239 57),(R (R Z5487 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2295,Z6894,Z2295,Z2295⟩,Z3663⟩,⟨⟨(R u28 Z560 28),(R (R Z5044 u114 114) u120 120),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R (R Z1576 u32 32) u63 63),(R (R Z5699 u100 100) u120 120),(R (R Z1576 u32 32) u63 63),(R (R Z1576 u32 32) u63 63)⟩,⟨(R u83 Z2646 83),(R Z7124 u44 44),(R u83 Z2646 83),(R u83 Z2646 83)⟩,Z3861⟩,⟨⟨(R u71 Z751 71),(R Z5215 u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1831,(R Z5794 u124 124),Z1831,Z1831⟩,⟨(R u57 Z2945 57),Z7408,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4508 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4844 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1087,(R (R Z5381 u63 63) u127 127),Z1087,Z1087⟩,⟨(R u57 Z2102 57),(R Z6759 u75 75),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3458,(R Z7801 u52 52),Z3458,Z3458⟩⟩,⟨⟨(R u1 Z401 1),Z4952,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u28 Z1302 28),Z5537,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u62 Z2362 62),Z6927,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3712⟩,⟨⟨Z621,(R (R Z5072 u63 63) u127 127),Z621,Z621⟩,⟨(R u1 Z1663 1),(R (R Z5724 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2735,(R Z7172 u52 52),Z2735,Z2735⟩,Z3992⟩,⟨⟨(R Z806 u112 112),(R (R Z5255 u100 100) u120 120),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1909,(R (R Z5821 u112 112) u124 124),Z1909,Z1909⟩,⟨(R u57 Z3021 57),Z7473,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4668 u112 112) u124 124)⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4872,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u7 Z1137 7),(R (R Z5415 u120 120) u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2162 u44 44),Z6818,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3548,(R Z7843 u44 44),Z3548,Z3548⟩⟩,⟨⟨Z461,(R (R Z4995 u100 100) u112 112),Z461,Z461⟩,⟨(R u28 Z1398 28),(R (R Z5575 u114 114) u124 124),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2463,(R Z6988 u44 44),Z2463,Z2463⟩,Z3763⟩,⟨⟨Z654,(R Z5128 u100 100),Z654,Z654⟩,⟨Z1720,(R Z5745 u124 124),Z1720,Z1720⟩,⟨(R u62 Z2781 62),(R Z7241 u75 75),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z4183 u124 124)⟩,⟨⟨(R (R (R Z915 u66 66) u81 81) u114 114),(R (R Z5284 u63 63) u127 127),(R (R (R Z915 u66 66) u81 81) u114 114),(R (R (R Z915 u66 66) u81 81) u114 114)⟩,⟨Z1951,(R (R (R (R Z5852 u63 63) u112 112) u124 124) u127 127),Z1951,Z1951⟩,⟨(R u62 Z3191 62),Z7543,(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R (R (R Z4732 u63 63) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4767 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u83 Z1002 83),Z5319,(R u83 Z1002 83),(R u83 Z1002 83)⟩,⟨(R u71 Z2007 71),(R Z6085 u44 44),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3357,Z7705,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4903 u63 63) u124 124) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1204 u32 32),Z5465,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R Z2237 u75 75),(R Z6878 u44 44),(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3620⟩,⟨⟨Z514,(R Z5027 u124 124),Z514,Z514⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5670 u100 100) u124 124),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2584 u52 52),(R (R Z7049 u44 44) u75 75),(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3827⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5182 u63 63) u114 114) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1802,(R (R (R Z5773 u63 63) u112 112) u127 127),Z1802,Z1802⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R Z7289 u44 44) u75 75),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,Z4340⟩⟩,⟨⟨⟨Z164,(R Z4807 u114 114),Z164,Z164⟩,⟨Z1064,Z5363,Z1064,Z1064⟩,⟨Z2055,Z6726,Z2055,Z2055⟩,⟨Z3422,Z7771,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z364 71),Z4937,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1251 57),(R (R (R Z5498 u63 63) u114 114) u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2320,Z6898,Z2320,Z2320⟩,Z3670⟩,⟨⟨Z587,(R (R Z5050 u63 63) u127 127),Z587,Z587⟩,⟨(R u96 Z1581 96),(R (R (R Z5704 u63 63) u100 100) u127 127),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u83 Z2652 83),(R Z7150 u52 52),(R u83 Z2652 83),(R u83 Z2652 83)⟩,Z3868⟩,⟨⟨Z771,(R Z5220 u124 124),Z771,Z771⟩,⟨Z1879,(R (R (R Z5801 u63 63) u112 112) u127 127),Z1879,Z1879⟩,⟨(R u121 Z2955 121),(R Z7440 u44 44),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4560⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4848 u63 63) u100 100) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1102,(R Z5390 u112 112),Z1102,Z1102⟩,⟨(R u121 Z2119 121),(R Z6763 u75 75),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3471,(R (R Z7813 u44 44) u52 52),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z430 65),(R Z4959 u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z5544 u112 112),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R u62 Z2368 62),Z6941,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3718⟩,⟨⟨Z629,Z5098,Z629,Z629⟩,⟨(R u65 Z1689 65),(R (R Z5731 u63 63) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2757,(R Z7195 u75 75),Z2757,Z2757⟩,(R Z4028 u114 114)⟩,⟨⟨Z873,Z5264,Z873,Z873⟩,⟨Z1920,(R (R Z5831 u63 63) u127 127),Z1920,Z1920⟩,⟨(R u57 Z3034 57),Z7482,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4685 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4881 u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1149 7),Z5420,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z6837 u52 52),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3568,(R Z7848 u52 52),Z3568,Z3568⟩⟩,⟨⟨Z470,Z5002,Z470,Z470⟩,⟨(R u28 Z1409 28),(R (R Z5583 u63 63) u127 127),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R (R Z2479 u44 44) u64 64),Z7015,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3780⟩,⟨⟨Z675,(R (R (R Z5137 u63 63) u100 100) u127 127),Z675,Z675⟩,⟨Z1728,(R (R Z5750 u120 120) u124 124),Z1728,Z1728⟩,⟨(R u62 Z2789 62),(R Z7260 u75 75),(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R Z4244 u120 120)⟩,⟨⟨(R u83 Z952 83),(R (R Z5292 u112 112) u114 114),(R u83 Z952 83),(R u83 Z952 83)⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R Z5858 u114 114) u124 124),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z3317,(R Z7557 u44 44),Z3317,Z3317⟩,(R Z4739 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4745 u114 114),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u83 (R Z968 u67 67) 83),(R (R Z5301 u114 114) u124 124),(R u83 (R Z968 u67 67) 83),(R u83 (R Z968 u67 67) 83)⟩,⟨Z1977,(R (R Z5866 u120 120) u124 124),Z1977,Z1977⟩,⟨Z3322,(R Z7566 u52 52),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4888 u63 63) u112 112) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u83 (R u71 Z1167 71) 83),Z5427,(R u83 (R u71 Z1167 71) 83),(R u83 (R u71 Z1167 71) 83)⟩,⟨Z2189,(R Z6854 u52 52),Z2189,Z2189⟩,Z3583⟩,⟨⟨Z479,(R (R Z5011 u63 63) u127 127),Z479,Z479⟩,⟨(R (R u28 Z1420 28) u32 32),(R Z5655 u100 100),(R (R u28 Z1420 28) u32 32),(R (R u28 Z1420 28) u32 32)⟩,⟨(R u57 Z2515 57),(R Z7027 u44 44),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3789⟩,⟨⟨Z689,(R Z5146 u124 124),Z689,Z689⟩,⟨(R (R Z1760 u66 66) u100 100),(R (R Z5760 u63 63) u127 127),(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,⟨Z2828,(R Z7267 u75 75),Z2828,Z2828⟩,(R Z4292 u114 114)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4780,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1012,(R Z5334 u114 114),Z1012,Z1012⟩,⟨(R u71 Z2018 71),Z6583,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3376,(R Z7714 u44 44),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z337 7),(R Z4919 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u96 Z1213 96),(R (R Z5472 u63 63) u127 127),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2272,Z6885,Z2272,Z2272⟩,Z3647⟩,⟨⟨Z546,(R (R Z5036 u112 112) u114 114),Z546,Z546⟩,⟨(R u62 Z1510 62),(R (R (R Z5686 u63 63) u100 100) u127 127),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R Z2635 u19 19) u52 52),(R Z7078 u44 44),(R (R Z2635 u19 19) u52 52),(R (R Z2635 u19 19) u52 52)⟩,Z3835⟩,⟨⟨(R u7 Z725 7),(R Z5205 u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1814 u67 67) u100 100),(R Z5781 u124 124),(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨(R u57 Z2933 57),(R Z7349 u44 44),(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R Z4415 u124 124)⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),Z4822,(R (R (R Z189 u66 66) u67 67) u100 100),(R (R (R Z189 u66 66) u67 67) u100 100)⟩,⟨(R Z1075 u81 81),(R Z5370 u120 120),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),(R Z6746 u52 52),(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨Z3430,(R Z7787 u44 44),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z369 71),Z4944,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1277 121),(R Z5521 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6906 u75 75),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3677⟩,⟨⟨(R (R Z597 u75 75) u92 92),(R (R (R Z5056 u63 63) u124 124) u127 127),(R (R Z597 u75 75) u92 92),(R (R Z597 u75 75) u92 92)⟩,⟨(R Z1605 u127 127),(R Z5710 u112 112),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2660,(R Z7163 u44 44),Z2660,Z2660⟩,Z3877⟩,⟨⟨Z785,(R Z5229 u114 114),Z785,Z785⟩,⟨Z1898,(R Z5812 u124 124),Z1898,Z1898⟩,⟨(R u121 Z2963 121),Z7463,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4616 u124 124)⟩⟩,⟨⟨⟨Z270,(R Z4861 u112 112),Z270,Z270⟩,⟨(R Z1123 u94 94),(R (R (R Z5402 u63 63) u112 112) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2128 121),Z6778,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3521,(R (R Z7828 u44 44) u52 52),Z3521,Z3521⟩⟩,⟨⟨Z446,(R Z4973 u114 114),Z446,Z446⟩,⟨(R u28 Z1344 28),(R Z5560 u114 114),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2440,Z6956,Z2440,Z2440⟩,Z3738⟩,⟨⟨Z644,Z5105,Z644,Z644⟩,⟨(R u65 Z1700 65),(R Z5738 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7203 u75 75),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z4064⟩,⟨⟨Z883,(R Z5270 u112 112),Z883,Z883⟩,⟨Z1928,(R (R (R Z5841 u112 112) u114 114) u124 124),Z1928,Z1928⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7507,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R (R (R Z4692 u63 63) u114 114) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4751,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z982,(R Z5308 u124 124),Z982,Z982⟩,⟨(R u7 Z1987 7),(R (R (R Z5870 u63 63) u120 120) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3327,Z7662,Z3327,Z3327⟩⟩,⟨⟨(R u71 Z321 71),(R Z4896 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u83 (R u71 Z1174 71) 83),(R (R (R Z5453 u63 63) u100 100) u127 127),(R u83 (R u71 Z1174 71) 83),(R u83 (R u71 Z1174 71) 83)⟩,⟨Z2217,(R Z6865 u44 44),Z2217,Z2217⟩,Z3591⟩,⟨⟨(R Z488 u66 66),Z5016,(R Z488 u66 66),(R Z488 u66 66)⟩,⟨Z1470,(R (R Z5660 u100 100) u120 120),Z1470,Z1470⟩,⟨(R u121 Z2547 121),(R Z7031 u44 44),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3806⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5155 u124 124),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1765,(R Z5766 u124 124),Z1765,Z1765⟩,⟨(R Z2851 u63 63),(R (R Z7276 u52 52) u75 75),(R Z2851 u63 63),(R Z2851 u63 63)⟩,(R (R Z4309 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4791,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1028,(R (R Z5339 u63 63) u127 127),Z1028,Z1028⟩,⟨(R u71 Z2023 71),Z6679,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3385,(R Z7725 u52 52),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z341 7),(R Z4925 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u96 Z1225 96),(R (R Z5480 u63 63) u127 127),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R (R Z2292 u100 100) u124 124),Z6890,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3654⟩,⟨⟨(R u28 Z552 28),(R (R Z5040 u112 112) u124 124),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1553,(R (R (R Z5696 u100 100) u114 114) u124 124),Z1553,Z1553⟩,⟨(R u83 Z2643 83),Z7107,(R u83 Z2643 83),(R u83 Z2643 83)⟩,Z3858⟩,⟨⟨(R u71 Z740 71),Z5211,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1819,(R (R Z5786 u120 120) u124 124),Z1819,Z1819⟩,⟨(R u57 Z2942 57),(R Z7392 u44 44),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4476 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4840 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1079,Z5377,Z1079,Z1079⟩,⟨(R u57 Z2089 57),(R Z6756 u75 75),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3446,(R Z7793 u44 44),Z3446,Z3446⟩⟩,⟨⟨(R u1 Z389 1),(R Z4949 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1291 28),(R (R (R Z5531 u63 63) u100 100) u127 127),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u62 Z2356 62),(R Z6912 u75 75),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3696⟩,⟨⟨Z605,Z5069,Z605,Z605⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R Z5716 u63 63) u127 127),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R (R (R Z2717 u100 100) u120 120) u124 124),(R (R Z7168 u44 44) u52 52),(R (R (R Z2717 u100 100) u120 120) u124 124),(R (R (R Z2717 u100 100) u120 120) u124 124)⟩,(R Z3966 u124 124)⟩,⟨⟨(R u96 Z796 96),(R Z5250 u100 100),(R u96 Z796 96),(R u96 Z796 96)⟩,⟨Z1903,(R (R (R Z5816 u63 63) u124 124) u127 127),Z1903,Z1903⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7470 u44 44),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4628 u114 114)⟩⟩,⟨⟨⟨Z289,(R Z4866 u124 124),Z289,Z289⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5410 u124 124),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R Z2157 u44 44),Z6794,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3545,(R Z7835 u52 52),Z3545,Z3545⟩⟩,⟨⟨Z453,(R (R Z4978 u63 63) u127 127),Z453,Z453⟩,⟨(R (R Z1390 u75 75) u92 92),(R (R Z5570 u112 112) u124 124),(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,⟨(R (R Z2451 u112 112) u127 127),Z6983,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3759⟩,⟨⟨Z650,(R Z5112 u120 120),Z650,Z650⟩,⟨Z1706,(R (R (R Z5742 u63 63) u114 114) u127 127),Z1706,Z1706⟩,⟨(R u62 Z2774 62),(R Z7233 u75 75),(R u62 Z2774 62),(R u62 Z2774 62)⟩,(R (R Z4120 u63 63) u127 127)⟩,⟨⟨(R (R Z911 u66 66) u81 81),(R (R Z5276 u63 63) u127 127),(R (R Z911 u66 66) u81 81),(R (R Z911 u66 66) u81 81)⟩,⟨Z1948,(R (R (R Z5849 u63 63) u112 112) u127 127),Z1948,Z1948⟩,⟨(R u62 Z3182 62),(R Z7520 u52 52),(R u62 Z3182 62),(R u62 Z3182 62)⟩,(R (R Z4720 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4762 u114 114),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u83 Z997 83),(R (R (R Z5312 u63 63) u124 124) u127 127),(R u83 Z997 83),(R u83 Z997 83)⟩,⟨(R u7 Z1995 7),Z6031,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3351,(R Z7684 u44 44),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4900 u63 63) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1195,Z5459,Z1195,Z1195⟩,⟨Z2226,(R Z6874 u44 44),Z2226,Z2226⟩,Z3610⟩,⟨⟨Z500,(R (R Z5020 u63 63) u127 127),Z500,Z500⟩,⟨Z1487,(R (R Z5665 u100 100) u112 112),Z1487,Z1487⟩,⟨Z2579,(R Z7036 u52 52),Z2579,Z2579⟩,Z3824⟩,⟨⟨(R u7 Z710 7),(R (R Z5176 u112 112) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1788,(R Z5770 u112 112),Z1788,Z1788⟩,⟨(R (R Z2873 u120 120) u127 127),(R Z7286 u75 75),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩,Z4329⟩⟩,⟨⟨⟨Z160,(R Z4801 u100 100),Z160,Z160⟩,⟨Z1051,(R (R Z5360 u100 100) u120 120),Z1051,Z1051⟩,⟨Z2044,Z6717,Z2044,Z2044⟩,⟨Z3413,(R Z7730 u52 52),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z361 71),Z4933,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1242 57),(R (R (R Z5493 u63 63) u112 112) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2310,Z6895,Z2310,Z2310⟩,Z3665⟩,⟨⟨(R u28 Z563 28),(R (R Z5045 u114 114) u124 124),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R (R Z1578 u32 32) u63 63),(R (R Z5700 u100 100) u124 124),(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨Z2647,Z7127,Z2647,Z2647⟩,Z3862⟩,⟨⟨(R Z754 u75 75),(R Z5216 u114 114),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R Z5795 u63 63) u127 127),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u57 Z2946 57),Z7423,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R (R Z4509 u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4845 u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1088,(R Z5387 u120 120),Z1088,Z1088⟩,⟨(R u121 Z2112 121),(R (R Z6760 u44 44) u75 75),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3467,Z7802,Z3467,Z3467⟩⟩,⟨⟨(R u65 Z418 65),Z4955,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1305,(R Z5540 u124 124),Z1305,Z1305⟩,⟨(R u62 Z2364 62),(R Z6928 u44 44),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3713⟩,⟨⟨Z625,Z5077,Z625,Z625⟩,⟨(R u1 Z1666 1),(R Z5725 u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2740,(R Z7173 u75 75),Z2740,Z2740⟩,(R Z4004 u100 100)⟩,⟨⟨(R u1 Z817 1),(R (R Z5256 u100 100) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1911,(R (R (R Z5822 u63 63) u112 112) u127 127),Z1911,Z1911⟩,⟨(R u57 Z3022 57),(R Z7479 u44 44),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R (R Z4672 u63 63) u112 112) u127 127)⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4874 u124 124),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u7 Z1139 7),(R (R (R Z5416 u63 63) u120 120) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2166,Z6824,Z2166,Z2166⟩,⟨Z3550,(R (R Z7844 u44 44) u52 52),Z3550,Z3550⟩⟩,⟨⟨Z466,(R Z4997 u100 100),Z466,Z466⟩,⟨(R u28 Z1403 28),(R (R (R Z5576 u63 63) u114 114) u127 127),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2469,Z6991,Z2469,Z2469⟩,Z3775⟩,⟨⟨Z655,(R (R Z5132 u100 100) u114 114),Z655,Z655⟩,⟨Z1723,(R (R Z5746 u63 63) u127 127),Z1723,Z1723⟩,⟨(R u62 Z2783 62),(R (R Z7244 u44 44) u75 75),(R u62 Z2783 62),(R u62 Z2783 62)⟩,(R Z4184 u124 124)⟩,⟨⟨(R (R Z916 u66 66) u114 114),(R Z5285 u112 112),(R (R Z916 u66 66) u114 114),(R (R Z916 u66 66) u114 114)⟩,⟨Z1954,(R (R Z5854 u114 114) u120 120),Z1954,Z1954⟩,⟨(R u62 Z3192 62),Z7547,(R u62 Z3192 62),(R u62 Z3192 62)⟩,Z4733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4769,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u83 Z1003 83),(R Z5325 u124 124),(R u83 Z1003 83),(R u83 Z1003 83)⟩,⟨(R u71 Z2010 71),(R Z6087 u44 44),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3359,Z7707,Z3359,Z3359⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4910,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1205,(R Z5466 u112 112),Z1205,Z1205⟩,⟨(R Z2238 u75 75),(R (R Z6879 u44 44) u52 52),(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3632⟩,⟨⟨Z515,(R (R Z5028 u63 63) u127 127),Z515,Z515⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R (R Z5671 u63 63) u100 100) u127 127),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2585,(R Z7052 u75 75),Z2585,Z2585⟩,Z3828⟩,⟨⟨(R u7 Z719 7),(R (R Z5190 u120 120) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1803,(R (R Z5776 u114 114) u120 120),Z1803,Z1803⟩,⟨Z2888,(R (R Z7290 u52 52) u75 75),Z2888,Z2888⟩,(R Z4348 u114 114)⟩⟩,⟨⟨⟨Z165,(R Z4810 u120 120),Z165,Z165⟩,⟨(R Z1070 u81 81),Z5364,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),(R Z6729 u52 52),(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨Z3424,Z7777,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z365 71),Z4938,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1265 121),(R (R Z5502 u63 63) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2334,(R Z6899 u52 52),Z2334,Z2334⟩,Z3671⟩,⟨⟨Z590,(R Z5052 u124 124),Z590,Z590⟩,⟨(R u96 Z1582 96),(R (R (R Z5705 u100 100) u120 120) u124 124),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u83 Z2655 83),Z7151,(R u83 Z2655 83),(R u83 Z2655 83)⟩,Z3873⟩,⟨⟨(R Z779 u32 32),(R (R Z5221 u63 63) u127 127),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1893,(R (R Z5805 u114 114) u124 124),Z1893,Z1893⟩,⟨(R u121 Z2956 121),Z7443,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4568 u114 114)⟩⟩,⟨⟨⟨Z247,(R Z4852 u112 112),Z247,Z247⟩,⟨Z1103,(R Z5395 u124 124),Z1103,Z1103⟩,⟨(R u121 Z2121 121),Z6770,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3472,(R Z7814 u44 44),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4965 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5546,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2401,(R Z6942 u44 44),Z2401,Z2401⟩,Z3719⟩,⟨⟨Z631,(R Z5099 u120 120),Z631,Z631⟩,⟨(R u65 Z1692 65),(R (R Z5732 u112 112) u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2758,(R (R Z7198 u44 44) u75 75),Z2758,Z2758⟩,(R Z4044 u124 124)⟩,⟨⟨Z875,(R Z5265 u120 120),Z875,Z875⟩,⟨Z1921,(R Z5833 u124 124),Z1921,Z1921⟩,⟨(R u121 Z3058 121),(R Z7483 u44 44),(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R (R Z4687 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z4882 u63 63) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1158 71),Z5421,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6848,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3569,(R (R Z7849 u44 44) u52 52),Z3569,Z3569⟩⟩,⟨⟨Z472,(R Z5005 u112 112),Z472,Z472⟩,⟨(R u28 Z1410 28),(R (R Z5584 u120 120) u124 124),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R (R Z2480 u44 44) u64 64),Z7017,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3782⟩,⟨⟨Z677,Z5138,Z677,Z677⟩,⟨Z1729,(R (R (R Z5751 u63 63) u120 120) u127 127),Z1729,Z1729⟩,⟨(R u62 Z2790 62),(R (R Z7261 u44 44) u75 75),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z4248 u124 124)⟩,⟨⟨(R u83 Z961 83),(R (R Z5296 u112 112) u124 124),(R u83 Z961 83),(R u83 Z961 83)⟩,⟨(R Z1973 u118 118),(R (R (R Z5859 u63 63) u114 114) u127 127),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3318,(R Z7559 u52 52),Z3318,Z3318⟩,Z4740⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4748 u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u83 (R (R Z969 u67 67) u81 81) 83),(R (R (R Z5302 u63 63) u114 114) u127 127),(R u83 (R (R Z969 u67 67) u81 81) 83),(R u83 (R (R Z969 u67 67) u81 81) 83)⟩,⟨(R u7 Z1981 7),(R (R (R Z5867 u63 63) u120 120) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3323,Z7638,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z317 7),(R Z4890 u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1169 71),(R Z5429 u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2207,Z6855,Z2207,Z2207⟩,Z3585⟩,⟨⟨Z482,Z5013,Z482,Z482⟩,⟨Z1447,(R (R Z5656 u100 100) u112 112),Z1447,Z1447⟩,⟨(R u57 Z2516 57),Z7028,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3801⟩,⟨⟨(R Z699 u94 94),(R (R Z5147 u63 63) u127 127),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R (R Z1761 u66 66) u100 100) u114 114),(R Z5761 u112 112),(R (R (R Z1761 u66 66) u100 100) u114 114),(R (R (R Z1761 u66 66) u100 100) u114 114)⟩,⟨Z2832,(R (R Z7268 u44 44) u75 75),Z2832,Z2832⟩,(R Z4303 u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4781 u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1015,Z5335,Z1015,Z1015⟩,⟨(R u71 Z2019 71),Z6611,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3378,(R Z7719 u44 44),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4920 u63 63) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u96 Z1219 96),Z5473,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),Z6886,(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,Z3649⟩,⟨⟨Z547,(R Z5037 u112 112),Z547,Z547⟩,⟨(R u62 Z1518 62),(R (R (R Z5691 u100 100) u112 112) u124 124),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R (R Z2637 u19 19) u52 52),Z7083,(R (R Z2637 u19 19) u52 52),(R (R Z2637 u19 19) u52 52)⟩,Z3837⟩,⟨⟨Z728,(R Z5206 u124 124),Z728,Z728⟩,⟨(R (R Z1815 u67 67) u100 100),(R (R Z5782 u63 63) u127 127),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R u57 Z2938 57),Z7367,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4416 u124 124)⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),(R (R Z4825 u63 63) u127 127),(R (R (R Z190 u66 66) u67 67) u100 100),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,⟨Z1076,(R Z5371 u124 124),Z1076,Z1076⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z6747,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨Z3441,(R Z7789 u52 52),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z370 71),(R Z4945 u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1280 121),(R (R Z5526 u100 100) u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6909 u75 75),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3679⟩,⟨⟨(R Z598 u92 92),Z5058,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u96 Z1640 96),Z5712,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R (R (R Z2713 u100 100) u114 114) u120 120) u124 124),(R Z7165 u52 52),(R (R (R (R Z2713 u100 100) u114 114) u120 120) u124 124),(R (R (R (R Z2713 u100 100) u114 114) u120 120) u124 124)⟩,Z3878⟩,⟨⟨(R u96 Z787 96),Z5231,(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1899,(R (R Z5813 u63 63) u127 127),Z1899,Z1899⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7464 u44 44),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R (R Z4617 u63 63) u127 127)⟩⟩,⟨⟨⟨Z271,(R Z4862 u114 114),Z271,Z271⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5405 u114 114) u120 120),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2131,(R Z6789 u44 44),Z2131,Z2131⟩,⟨Z3528,(R Z7829 u44 44),Z3528,Z3528⟩⟩,⟨⟨Z447,Z4975,Z447,Z447⟩,⟨(R u28 Z1347 28),(R Z5564 u124 124),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R (R Z2448 u112 112) u127 127),Z6971,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,Z3739⟩,⟨⟨Z646,(R Z5108 u112 112),Z646,Z646⟩,⟨(R u65 Z1701 65),(R Z5739 u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7204 u75 75),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R Z4116 u124 124)⟩,⟨⟨Z884,(R Z5271 u114 114),Z884,Z884⟩,⟨Z1931,(R (R (R (R Z5842 u63 63) u112 112) u114 114) u127 127),Z1931,Z1931⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7508 u44 44),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R Z4704 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4754,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u28 Z984 28),(R (R Z5309 u63 63) u127 127),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u7 Z1990 7),(R (R (R Z5871 u63 63) u124 124) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3328,Z7668,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4897 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1175 71),Z5454,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2220,(R Z6867 u52 52),Z2220,Z2220⟩,Z3593⟩,⟨⟨(R Z490 u66 66),Z5017,(R Z490 u66 66),(R Z490 u66 66)⟩,⟨Z1471,(R (R Z5661 u100 100) u124 124),Z1471,Z1471⟩,⟨(R u121 Z2550 121),(R (R Z7032 u44 44) u52 52),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3818⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z5156 u63 63) u127 127),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1770,(R (R Z5767 u63 63) u127 127),Z1770,Z1770⟩,⟨Z2863,(R Z7277 u75 75),Z2863,Z2863⟩,(R (R Z4311 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4796 u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1032,(R Z5352 u100 100),Z1032,Z1032⟩,⟨Z2030,(R Z6683 u52 52),Z2030,Z2030⟩,⟨Z3386,(R Z7727 u44 44),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z342 7),Z4926,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1231 u120 120),(R Z5481 u112 112),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R (R (R Z2293 u100 100) u112 112) u124 124),Z6892,(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124)⟩,Z3656⟩,⟨⟨(R u28 Z554 28),(R (R (R Z5041 u63 63) u112 112) u127 127),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1565,(R (R (R (R Z5697 u63 63) u100 100) u114 114) u127 127),Z1565,Z1565⟩,⟨Z2644,Z7117,Z2644,Z2644⟩,Z3859⟩,⟨⟨(R u71 Z745 71),Z5212,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1822,(R (R (R Z5787 u63 63) u120 120) u127 127),Z1822,Z1822⟩,⟨(R u57 Z2943 57),(R (R Z7393 u44 44) u52 52),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R Z4492 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4842 u100 100) u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1081,(R Z5379 u120 120),Z1081,Z1081⟩,⟨(R u57 Z2095 57),(R Z6757 u75 75),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3451,(R Z7794 u52 52),Z3451,Z3451⟩⟩,⟨⟨(R u1 Z392 1),(R Z4950 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u28 Z1299 28),(R Z5535 u112 112),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u62 Z2358 62),(R (R Z6913 u44 44) u75 75),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3708⟩,⟨⟨Z609,(R Z5070 u120 120),Z609,Z609⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),Z5717,(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨(R (R (R (R Z2718 u100 100) u114 114) u120 120) u124 124),(R Z7169 u44 44),(R (R (R (R Z2718 u100 100) u114 114) u120 120) u124 124),(R (R (R (R Z2718 u100 100) u114 114) u120 120) u124 124)⟩,Z3976⟩,⟨⟨(R u96 Z798 96),(R (R Z5252 u100 100) u114 114),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1905,(R Z5818 u112 112),Z1905,Z1905⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7471,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4644 u124 124)⟩⟩,⟨⟨⟨Z293,(R (R Z4867 u63 63) u127 127),Z293,Z293⟩,⟨Z1129,(R (R Z5411 u63 63) u127 127),Z1129,Z1129⟩,⟨(R Z2159 u44 44),Z6795,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3546,(R (R Z7838 u44 44) u52 52),Z3546,Z3546⟩⟩,⟨⟨Z456,(R Z4991 u100 100),Z456,Z456⟩,⟨(R u28 Z1396 28),(R (R (R Z5571 u63 63) u112 112) u127 127),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R (R Z2452 u112 112) u127 127),Z6985,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3760⟩,⟨⟨Z651,(R Z5113 u124 124),Z651,Z651⟩,⟨Z1712,Z5743,Z1712,Z1712⟩,⟨(R u62 Z2777 62),(R Z7237 u75 75),(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R Z4179 u120 120)⟩,⟨⟨(R (R (R Z913 u66 66) u81 81) u114 114),(R Z5279 u114 114),(R (R (R Z913 u66 66) u81 81) u114 114),(R (R (R Z913 u66 66) u81 81) u114 114)⟩,⟨Z1949,(R (R (R Z5850 u112 112) u120 120) u124 124),Z1949,Z1949⟩,⟨(R u62 Z3183 62),Z7536,(R u62 Z3183 62),(R u62 Z3183 62)⟩,(R (R Z4723 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4765 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u83 Z999 83),Z5313,(R u83 Z999 83),(R u83 Z999 83)⟩,⟨(R u7 Z1996 7),Z6047,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3353,(R Z7687 u52 52),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4901 u120 120) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1198,(R Z5461 u120 120),Z1198,Z1198⟩,⟨Z2232,(R Z6876 u52 52),Z2232,Z2232⟩,Z3611⟩,⟨⟨Z503,(R Z5023 u114 114),Z503,Z503⟩,⟨Z1490,(R (R Z5666 u100 100) u114 114),Z1490,Z1490⟩,⟨(R Z2581 u52 52),(R Z7038 u75 75),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3825⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5177 u63 63) u112 112) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1790,(R (R Z5771 u112 112) u120 120),Z1790,Z1790⟩,⟨(R Z2874 u120 120),(R (R Z7287 u44 44) u75 75),(R Z2874 u120 120),(R Z2874 u120 120)⟩,Z4332⟩⟩,⟨⟨⟨Z162,Z4803,Z162,Z162⟩,⟨Z1053,(R (R Z5361 u100 100) u124 124),Z1053,Z1053⟩,⟨Z2047,Z6719,Z2047,Z2047⟩,⟨Z3415,(R Z7732 u52 52),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z362 71),(R Z4935 u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1248 57),(R Z5494 u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2316,Z6896,Z2316,Z2316⟩,Z3666⟩,⟨⟨Z583,(R (R (R Z5046 u63 63) u114 114) u127 127),Z583,Z583⟩,⟨(R Z1579 u63 63),(R (R (R Z5701 u63 63) u100 100) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u83 Z2648 83),Z7144,(R u83 Z2648 83),(R u83 Z2648 83)⟩,Z3863⟩,⟨⟨Z758,Z5218,Z758,Z758⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z5796 u112 112) u114 114),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u57 Z2947 57),Z7433,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R (R Z4512 u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4846 u100 100) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1098,(R Z5388 u124 124),Z1098,Z1098⟩,⟨(R u121 Z2115 121),(R Z6761 u75 75),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3469,(R Z7808 u44 44),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z421 65),Z4956,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1313,(R (R Z5541 u63 63) u127 127),Z1313,Z1313⟩,⟨(R u62 Z2365 62),Z6938,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3715⟩,⟨⟨Z626,(R (R Z5087 u63 63) u127 127),Z626,Z626⟩,⟨(R u1 Z1672 1),Z5727,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2741,(R Z7179 u75 75),Z2741,Z2741⟩,Z4012⟩,⟨⟨Z864,(R (R (R Z5257 u63 63) u100 100) u127 127),Z864,Z864⟩,⟨Z1914,(R (R (R Z5827 u63 63) u114 114) u127 127),Z1914,Z1914⟩,⟨(R u57 Z3032 57),Z7480,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4680 u114 114)⟩⟩,⟨⟨⟨(R Z298 u66 66),(R (R Z4875 u63 63) u127 127),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u7 Z1143 7),(R (R (R Z5417 u63 63) u124 124) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2171,Z6834,Z2171,Z2171⟩,⟨Z3564,(R Z7845 u44 44),Z3564,Z3564⟩⟩,⟨⟨Z467,(R (R Z5000 u100 100) u124 124),Z467,Z467⟩,⟨(R u28 Z1404 28),(R (R Z5580 u63 63) u127 127),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R (R Z2475 u44 44) u64 64),Z7011,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3776⟩,⟨⟨Z657,(R Z5134 u100 100),Z657,Z657⟩,⟨Z1724,(R Z5747 u120 120),Z1724,Z1724⟩,⟨(R u62 Z2786 62),(R Z7247 u75 75),(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z4192⟩,⟨⟨(R u83 Z948 83),(R Z5290 u124 124),(R u83 Z948 83),(R u83 Z948 83)⟩,⟨Z1957,(R (R (R Z5856 u63 63) u114 114) u127 127),Z1957,Z1957⟩,⟨(R u62 Z3193 62),(R Z7548 u44 44),(R u62 Z3193 62),(R u62 Z3193 62)⟩,Z4736⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4772 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u83 Z1006 83),(R (R Z5326 u63 63) u127 127),(R u83 Z1006 83),(R u83 Z1006 83)⟩,⟨(R u71 Z2012 71),(R Z6155 u44 44),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3372,(R Z7708 u44 44),Z3372,Z3372⟩⟩,⟨⟨Z334,Z4911,Z334,Z334⟩,⟨(R Z1206 u32 32),(R Z5467 u114 114),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R Z2239 u75 75),(R Z6881 u52 52),(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3642⟩,⟨⟨Z517,(R Z5029 u112 112),Z517,Z517⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5674 u100 100) u114 114),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2586 u52 52),Z7074,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3829⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5192 u63 63) u124 124) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1805,(R (R Z5777 u114 114) u124 124),Z1805,Z1805⟩,⟨(R (R Z2899 u52 52) u64 64),(R (R Z7292 u52 52) u75 75),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩,(R Z4364 u124 124)⟩⟩,⟨⟨⟨Z166,(R (R Z4812 u63 63) u127 127),Z166,Z166⟩,⟨(R Z1072 u81 81),(R Z5366 u112 112),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R (R Z2078 u100 100) u112 112),(R Z6731 u75 75),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨Z3425,(R Z7778 u44 44),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z366 71),Z4941,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1268 121),(R (R Z5505 u63 63) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2336,Z6900,Z2336,Z2336⟩,Z3672⟩,⟨⟨(R (R Z593 u75 75) u92 92),(R (R Z5053 u63 63) u127 127),(R (R Z593 u75 75) u92 92),(R (R Z593 u75 75) u92 92)⟩,⟨(R u96 Z1584 96),(R (R (R (R Z5706 u63 63) u100 100) u120 120) u127 127),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u83 Z2657 83),Z7153,(R u83 Z2657 83),(R u83 Z2657 83)⟩,Z3874⟩,⟨⟨(R Z781 u32 32),(R Z5223 u100 100),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1894,(R (R (R Z5806 u63 63) u114 114) u127 127),Z1894,Z1894⟩,⟨(R u121 Z2957 121),Z7453,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4576⟩⟩,⟨⟨⟨Z267,(R Z4853 u114 114),Z267,Z267⟩,⟨Z1105,(R (R Z5396 u63 63) u127 127),Z1105,Z1105⟩,⟨(R u121 Z2123 121),Z6772,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3489,(R Z7817 u52 52),Z3489,Z3489⟩⟩,⟨⟨(R Z436 u75 75),(R Z4967 u100 100),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5549 u124 124),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2402,Z6945,Z2402,Z2402⟩,Z3733⟩,⟨⟨Z632,(R (R Z5101 u63 63) u127 127),Z632,Z632⟩,⟨(R u65 Z1694 65),(R Z5733 u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2761,(R Z7199 u75 75),Z2761,Z2761⟩,(R (R Z4045 u63 63) u127 127)⟩,⟨⟨Z877,(R Z5266 u124 124),Z877,Z877⟩,⟨Z1923,(R (R Z5834 u63 63) u127 127),Z1923,Z1923⟩,⟨(R u121 Z3059 121),(R (R Z7484 u44 44) u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4688 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4885 u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u83 (R u71 Z1161 71) 83),Z5422,(R u83 (R u71 Z1161 71) 83),(R u83 (R u71 Z1161 71) 83)⟩,⟨(R Z2186 u122 122),Z6849,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3570,(R (R Z7851 u44 44) u52 52),Z3570,Z3570⟩⟩,⟨⟨Z473,(R Z5006 u114 114),Z473,Z473⟩,⟨(R u28 Z1414 28),(R (R (R Z5585 u63 63) u120 120) u127 127),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2507,(R Z7018 u44 44),Z2507,Z2507⟩,Z3783⟩,⟨⟨Z679,(R Z5141 u112 112),Z679,Z679⟩,⟨Z1732,(R (R (R Z5752 u63 63) u124 124) u127 127),Z1732,Z1732⟩,⟨(R u62 Z2792 62),(R Z7262 u75 75),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R Z4252 u63 63) u127 127)⟩,⟨⟨(R u83 (R (R Z964 u67 67) u81 81) 83),(R (R (R Z5297 u63 63) u112 112) u127 127),(R u83 (R (R Z964 u67 67) u81 81) 83),(R u83 (R (R Z964 u67 67) u81 81) 83)⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R (R Z5860 u114 114) u120 120) u124 124),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z3319,(R Z7561 u44 44),Z3319,Z3319⟩,Z4741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4749 u124 124),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z970,(R Z5305 u124 124),Z970,Z970⟩,⟨(R u7 Z1984 7),(R (R (R Z5868 u63 63) u124 124) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3324,(R Z7639 u44 44),Z3324,Z3324⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4891 u114 114) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1171 71),(R (R Z5430 u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2212 u44 44),(R Z6859 u44 44),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3586⟩,⟨⟨Z485,(R Z5014 u112 112),Z485,Z485⟩,⟨Z1461,(R Z5658 u100 100),Z1461,Z1461⟩,⟨(R u57 Z2518 57),(R Z7029 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3803⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5150 u112 112),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R (R Z1762 u66 66) u100 100) u114 114),(R Z5762 u114 114),(R (R (R Z1762 u66 66) u100 100) u114 114),(R (R (R Z1762 u66 66) u100 100) u114 114)⟩,⟨(R Z2849 u63 63),(R Z7273 u75 75),(R Z2849 u63 63),(R Z2849 u63 63)⟩,(R Z4307 u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4782 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1022 u92 92),(R Z5337 u120 120),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u71 Z2021 71),(R Z6623 u52 52),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3382,(R Z7721 u52 52),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z339 7),Z4921,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1220,(R Z5474 u112 112),Z1220,Z1220⟩,⟨(R (R Z2290 u100 100) u112 112),Z6887,(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,Z3651⟩,⟨⟨(R u28 Z549 28),(R Z5038 u112 112),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u62 Z1519 62),(R (R (R (R Z5692 u63 63) u100 100) u112 112) u127 127),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2640,(R Z7093 u52 52),Z2640,Z2640⟩,Z3840⟩,⟨⟨(R u71 Z733 71),(R (R Z5207 u63 63) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1816 u67 67) u100 100),(R Z5784 u124 124),(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,⟨(R u57 Z2939 57),(R Z7388 u44 44),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4420 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),(R Z4838 u100 100),(R (R (R Z191 u66 66) u67 67) u100 100),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,⟨Z1077,(R (R Z5372 u63 63) u127 127),Z1077,Z1077⟩,⟨Z2083,(R Z6749 u75 75),Z2083,Z2083⟩,⟨Z3443,Z7790,Z3443,Z3443⟩⟩,⟨⟨Z386,(R Z4946 u114 114),Z386,Z386⟩,⟨Z1288,(R (R Z5529 u100 100) u120 120),Z1288,Z1288⟩,⟨(R u62 Z2351 62),(R Z6910 u75 75),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3689⟩,⟨⟨Z599,(R Z5061 u100 100),Z599,Z599⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5714 u120 120),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R (R (R Z2714 u114 114) u120 120) u124 124),Z7166,(R (R (R Z2714 u114 114) u120 120) u124 124),(R (R (R Z2714 u114 114) u120 120) u124 124)⟩,Z3879⟩,⟨⟨(R u96 Z790 96),(R Z5233 u124 124),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1900,(R (R Z5814 u120 120) u124 124),Z1900,Z1900⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7465,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4619 u63 63) u127 127)⟩⟩,⟨⟨⟨Z287,Z4864,Z287,Z287⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5406 u114 114) u124 124),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2136,Z6790,Z2136,Z2136⟩,⟨Z3531,(R Z7830 u52 52),Z3531,Z3531⟩⟩,⟨⟨Z450,(R Z4976 u120 120),Z450,Z450⟩,⟨(R u83 Z1378 83),(R (R Z5565 u63 63) u127 127),(R u83 Z1378 83),(R u83 Z1378 83)⟩,⟨(R Z2449 u112 112),(R Z6978 u44 44),(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3756⟩,⟨⟨Z647,(R Z5109 u114 114),Z647,Z647⟩,⟨(R u65 Z1703 65),(R (R Z5740 u114 114) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7208 u75 75),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,(R (R Z4117 u63 63) u127 127)⟩,⟨⟨Z885,Z5273,Z885,Z885⟩,⟨Z1937,(R (R (R Z5846 u63 63) u112 112) u127 127),Z1937,Z1937⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7517,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R Z4712 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4756 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u28 Z987 28),(R (R Z5310 u120 120) u124 124),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u7 Z1992 7),(R (R (R (R Z5872 u63 63) u120 120) u124 124) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3335,(R Z7678 u44 44),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z324 71),(R Z4898 u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1182,Z5455,Z1182,Z1182⟩,⟨Z2221,Z6869,Z2221,Z2221⟩,Z3596⟩,⟨⟨(R Z491 u66 66),(R Z5018 u120 120),(R Z491 u66 66),(R Z491 u66 66)⟩,⟨Z1472,(R (R (R Z5662 u63 63) u100 100) u127 127),Z1472,Z1472⟩,⟨(R (R Z2556 u81 81) u114 114),(R Z7033 u44 44),(R (R Z2556 u81 81) u114 114),(R (R Z2556 u81 81) u114 114)⟩,Z3821⟩,⟨⟨Z705,(R Z5165 u112 112),Z705,Z705⟩,⟨Z1773,(R (R Z5768 u112 112) u114 114),Z1773,Z1773⟩,⟨Z2864,(R Z7278 u75 75),Z2864,Z2864⟩,(R (R Z4312 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4797 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1044,(R (R Z5356 u100 100) u112 112),Z1044,Z1044⟩,⟨Z2041,(R (R Z6695 u44 44) u52 52),Z2041,Z2041⟩,⟨Z3388,(R (R Z7728 u44 44) u52 52),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z343 7),Z4927,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1235,(R Z5486 u124 124),Z1235,Z1235⟩,⟨(R (R (R Z2294 u100 100) u112 112) u124 124),Z6893,(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R (R Z2294 u100 100) u112 112) u124 124)⟩,Z3661⟩,⟨⟨(R u28 Z558 28),(R Z5043 u114 114),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R Z1574 u32 32),(R Z5698 u100 100),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2645,Z7119,Z2645,Z2645⟩,Z3860⟩,⟨⟨(R u71 Z746 71),Z5213,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1825,(R (R (R Z5788 u63 63) u124 124) u127 127),Z1825,Z1825⟩,⟨(R u57 Z2944 57),(R Z7395 u52 52),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R Z4504 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4843 u100 100) u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,(R Z5380 u124 124),Z1082,Z1082⟩,⟨(R u57 Z2099 57),(R Z6758 u75 75),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3452,(R Z7799 u44 44),Z3452,Z3452⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4951 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 Z1300 28),(R Z5536 u114 114),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u62 Z2360 62),(R Z6916 u75 75),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3710⟩,⟨⟨Z620,(R Z5071 u124 124),Z620,Z620⟩,⟨Z1659,(R Z5719 u114 114),Z1659,Z1659⟩,⟨Z2719,(R Z7170 u52 52),Z2719,Z2719⟩,Z3988⟩,⟨⟨(R u96 Z801 96),(R Z5254 u100 100),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1908,(R Z5819 u112 112),Z1908,Z1908⟩,⟨(R u57 Z3020 57),(R Z7472 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4648 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z4870 u114 114),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u7 Z1132 7),(R (R Z5414 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2161,(R Z6802 u44 44),Z2161,Z2161⟩,⟨Z3547,(R Z7842 u52 52),Z3547,Z3547⟩⟩,⟨⟨Z459,(R Z4992 u100 100),Z459,Z459⟩,⟨(R u28 Z1397 28),(R (R Z5574 u114 114) u120 120),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R Z2453 u127 127),Z6987,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3762⟩,⟨⟨Z652,(R Z5127 u100 100),Z652,Z652⟩,⟨Z1715,(R Z5744 u120 120),Z1715,Z1715⟩,⟨(R u62 Z2780 62),(R Z7239 u75 75),(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R Z4181 u124 124)⟩,⟨⟨(R (R (R Z914 u66 66) u81 81) u114 114),(R Z5283 u124 124),(R (R (R Z914 u66 66) u81 81) u114 114),(R (R (R Z914 u66 66) u81 81) u114 114)⟩,⟨Z1950,(R (R (R (R Z5851 u63 63) u112 112) u120 120) u127 127),Z1950,Z1950⟩,⟨(R u62 Z3190 62),Z7539,(R u62 Z3190 62),(R u62 Z3190 62)⟩,(R (R Z4724 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),(R Z4766 u124 124),(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81)⟩,⟨(R u83 Z1000 83),Z5318,(R u83 Z1000 83),(R u83 Z1000 83)⟩,⟨(R u7 Z1997 7),Z6083,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3355,(R Z7701 u44 44),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4902 u63 63) u120 120) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1203 u32 32),(R (R Z5463 u63 63) u127 127),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2236,Z6877,Z2236,Z2236⟩,Z3613⟩,⟨⟨Z512,Z5025,Z512,Z512⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5669 u100 100) u120 120),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2582 u52 52),(R Z7046 u75 75),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3826⟩,⟨⟨(R u7 Z714 7),(R (R Z5180 u114 114) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1791,(R (R Z5772 u112 112) u124 124),Z1791,Z1791⟩,⟨(R (R Z2875 u120 120) u127 127),(R (R (R Z7288 u44 44) u52 52) u75 75),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩,Z4336⟩⟩,⟨⟨⟨Z163,(R Z4806 u112 112),Z163,Z163⟩,⟨Z1058,(R (R (R Z5362 u63 63) u100 100) u127 127),Z1058,Z1058⟩,⟨Z2053,Z6720,Z2053,Z2053⟩,⟨Z3417,Z7769,Z3417,Z3417⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4936 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1250 57),(R (R Z5497 u114 114) u124 124),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2318,(R Z6897 u44 44),Z2318,Z2318⟩,Z3668⟩,⟨⟨Z585,(R Z5048 u120 120),Z585,Z585⟩,⟨(R u96 Z1580 96),(R (R Z5703 u100 100) u124 124),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u83 Z2649 83),Z7145,(R u83 Z2649 83),(R u83 Z2649 83)⟩,Z3866⟩,⟨⟨Z762,(R Z5219 u120 120),Z762,Z762⟩,⟨Z1871,(R (R Z5800 u112 112) u124 124),Z1871,Z1871⟩,⟨(R u57 Z2948 57),Z7435,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4548 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4847 u100 100) u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1101,(R (R Z5389 u63 63) u127 127),Z1101,Z1101⟩,⟨(R u121 Z2117 121),(R (R Z6762 u52 52) u75 75),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3470,(R Z7810 u52 52),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z422 65),Z4957,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1322,Z5543,Z1322,Z1322⟩,⟨(R u62 Z2367 62),Z6939,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3716⟩,⟨⟨Z628,(R Z5090 u100 100),Z628,Z628⟩,⟨(R u1 Z1675 1),(R Z5730 u124 124),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2744,(R Z7185 u75 75),Z2744,Z2744⟩,Z4020⟩,⟨⟨Z871,(R Z5262 u114 114),Z871,Z871⟩,⟨Z1919,(R Z5830 u124 124),Z1919,Z1919⟩,⟨(R u57 Z3033 57),(R Z7481 u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4684 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u7 Z302 7),Z4879,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1145 7),(R Z5419 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2177,(R Z6835 u44 44),Z2177,Z2177⟩,⟨Z3566,(R Z7846 u52 52),Z3566,Z3566⟩⟩,⟨⟨Z469,(R (R (R Z5001 u63 63) u100 100) u127 127),Z469,Z469⟩,⟨(R u28 Z1408 28),(R Z5582 u124 124),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z7012 u44 44),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3778⟩,⟨⟨Z663,(R (R Z5136 u100 100) u124 124),Z663,Z663⟩,⟨Z1726,(R (R Z5749 u63 63) u127 127),Z1726,Z1726⟩,⟨(R u62 Z2787 62),(R Z7258 u75 75),(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z4200⟩,⟨⟨(R u83 Z950 83),(R (R Z5291 u63 63) u127 127),(R u83 Z950 83),(R u83 Z950 83)⟩,⟨Z1963,(R (R Z5857 u114 114) u120 120),Z1963,Z1963⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z7550 u52 52),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩,Z4737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4774,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1008,Z5331,Z1008,Z1008⟩,⟨(R u71 Z2013 71),Z6245,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3373,(R Z7710 u52 52),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z335 7),Z4913,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1207 u32 32),Z5468,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2240 u75 75),(R Z6883 u52 52),(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3644⟩,⟨⟨Z518,(R Z5034 u124 124),Z518,Z518⟩,⟨(R u62 Z1507 62),(R (R Z5678 u100 100) u124 124),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2613,Z7075,Z2613,Z2613⟩,Z3830⟩,⟨⟨(R u7 Z722 7),Z5194,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1808,(R (R (R Z5778 u63 63) u114 114) u127 127),Z1808,Z1808⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z7316 u44 44),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩,(R (R Z4368 u63 63) u127 127)⟩⟩,⟨⟨⟨Z184,Z4816,Z184,Z184⟩,⟨Z1073,(R Z5367 u114 114),Z1073,Z1073⟩,⟨(R (R Z2079 u100 100) u120 120),Z6733,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3427,(R Z7780 u52 52),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z367 71),Z4942,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1271 121),(R (R (R Z5507 u63 63) u120 120) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6903 u75 75),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3674⟩,⟨⟨(R (R Z595 u75 75) u92 92),(R (R Z5054 u120 120) u124 124),(R (R Z595 u75 75) u92 92),(R (R Z595 u75 75) u92 92)⟩,⟨(R u96 Z1585 96),(R (R (R (R Z5707 u63 63) u100 100) u124 124) u127 127),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u83 Z2658 83),Z7157,(R u83 Z2658 83),(R u83 Z2658 83)⟩,Z3875⟩,⟨⟨(R Z783 u32 32),Z5224,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1895,(R Z5808 u120 120),Z1895,Z1895⟩,⟨(R u121 Z2961 121),Z7454,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4584 u124 124)⟩⟩,⟨⟨⟨Z268,(R Z4856 u120 120),Z268,Z268⟩,⟨Z1108,(R (R Z5400 u112 112) u120 120),Z1108,Z1108⟩,⟨(R u121 Z2125 121),Z6774,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3509,(R Z7823 u44 44),Z3509,Z3509⟩⟩,⟨⟨Z440,Z4969,Z440,Z440⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R Z5558 u63 63) u127 127),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2408,Z6954,Z2408,Z2408⟩,Z3735⟩,⟨⟨Z635,(R Z5103 u100 100),Z635,Z635⟩,⟨(R u65 Z1695 65),(R (R Z5736 u112 112) u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2764,(R (R Z7200 u52 52) u75 75),Z2764,Z2764⟩,(R (R Z4047 u63 63) u127 127)⟩,⟨⟨Z879,(R (R Z5267 u63 63) u127 127),Z879,Z879⟩,⟨Z1924,(R (R (R Z5836 u63 63) u120 120) u127 127),Z1924,Z1924⟩,⟨(R u121 Z3060 121),(R Z7486 u52 52),(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R (R (R Z4689 u63 63) u114 114) u127 127)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z4886 u112 112) u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1163 71),(R Z5424 u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6851,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3581,(R Z7852 u52 52),Z3581,Z3581⟩⟩,⟨⟨Z476,Z5007,Z476,Z476⟩,⟨(R (R u28 Z1415 28) u32 32),(R (R (R Z5586 u63 63) u124 124) u127 127),(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨(R u57 Z2509 57),Z7021,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3784⟩,⟨⟨Z680,(R Z5142 u114 114),Z680,Z680⟩,⟨Z1734,(R Z5755 u114 114),Z1734,Z1734⟩,⟨Z2825,(R Z7265 u75 75),Z2825,Z2825⟩,Z4256⟩,⟨⟨(R u83 (R (R Z966 u67 67) u81 81) 83),(R Z5299 u114 114),(R u83 (R (R Z966 u67 67) u81 81) 83),(R u83 (R (R Z966 u67 67) u81 81) 83)⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R (R (R Z5861 u63 63) u114 114) u120 120) u127 127),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z3320,(R (R Z7562 u44 44) u52 52),Z3320,Z3320⟩,Z4743⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27408 ok27408)
