import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s40648 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359035) (lf 90117) (lf 90117)) (node (lf 123705863938193) (lf 8043537104443686584344) (lf 123705863938193) (lf 123705863938193)) (node (lf 96114251522628260181950494) (lf 112162266251316) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 9371950412022486253726) (lf 972881980969123902) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 1155085) (lf 3391851) (lf 1155085) (lf 1155085)) (node (lf 127005875364007) (lf 963853891194765336) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829979623499) (lf 963870383869182006) (lf 58829979623499) (lf 58829979623499)) (node (lf 16577798375) (lf 8559982881516640485388) (lf 16577798375) (lf 16577798375))) (node (node (lf 12013756563) (lf 1144000076588236828) (lf 12013756563) (lf 12013756563)) (node (lf 1351106279510458404) (lf 9371954881531346681884) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 132505178579089) (lf 123159664394326) (lf 132505178579089) (lf 132505178579089)) (node (lf 1144042963649282222) (lf 7453250302382673575962) (lf 1144042963649282222) (lf 1144042963649282222))) (node (node (lf 1269787) (lf 15301640203) (lf 1269787) (lf 1269787)) (node (lf 12282388627) (lf 1008898683561574440) (lf 12282388627) (lf 12282388627)) (node (lf 53332287348761) (lf 1035944470581657684) (lf 53332287348761) (lf 53332287348761)) (node (lf 140204243140798) (lf 7969849217236121141290) (lf 140204243140798) (lf 140204243140798)))) (node (node (node (lf 1335443) (lf 3293511) (lf 1335443) (lf 1335443)) (node (lf 12013838499) (lf 98966247473176) (lf 12013838499) (lf 12013838499)) (node (lf 175926021586976) (lf 8486457135990288580660) (lf 175926021586976) (lf 175926021586976)) (node (lf 123709957996704) (lf 7969660047360073564168) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 647185) (lf 3408249) (lf 647185) (lf 647185)) (node (lf 3288670245) (lf 1053925883742339096) (lf 3288670245) (lf 3288670245)) (node (lf 8634058124478226456714) (lf 116560715481146) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 66528037642343) (lf 8560054939110678544396) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 117108257235091) (lf 837764098019508268) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288719399) (lf 774711502937882664) (lf 3288719399) (lf 3288719399)) (node (lf 14295916691) (lf 128657893703776) (lf 14295916691) (lf 14295916691)) (node (lf 974931) (lf 8560027928508030550048) (lf 974931) (lf 974931))) (node (node (lf 8043618172539944263818) (lf 112159515148364) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 65425170161703) (lf 837764096744439852) (lf 65425170161703) (lf 65425170161703)) (node (lf 123159866671256) (lf 9371972927815693402198) (lf 123159866671256) (lf 123159866671256)) (node (lf 3178765) (lf 7969903271426765963326) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11074084997) (lf 3539285) (lf 11074084997) (lf 11074084997)) (node (lf 95119098552483) (lf 7822257240352062128152) (lf 95119098552483) (lf 95119098552483)) (node (lf 1613893) (lf 8412724202890844700724) (lf 1613893) (lf 1613893)) (node (lf 15772442819) (lf 8560036922513145774088) (lf 15772442819) (lf 15772442819))) (node (node (lf 1187857) (lf 3408255) (lf 1187857) (lf 1187857)) (node (lf 128104447402121) (lf 7822230220953321111580) (lf 128104447402121) (lf 128104447402121)) (node (lf 114362968260804) (lf 8855401027962940342330) (lf 114362968260804) (lf 114362968260804)) (node (lf 131957033582760) (lf 6272613642368306118676) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 10671562899) (lf 981883684142137396) (lf 10671562899) (lf 10671562899)) (node (lf 3288719405) (lf 8412553059507934543912) (lf 3288719405) (lf 3288719405)) (node (lf 119311307415701) (lf 16107110512) (lf 119311307415701) (lf 119311307415701)) (node (lf 958517) (lf 7969903254934091546656) (lf 958517) (lf 958517))) (node (node (lf 88521223348365) (lf 1026940571136852058) (lf 88521223348365) (lf 88521223348365)) (node (lf 8120606761) (lf 8855401020266358947884) (lf 8120606761) (lf 8120606761)) (node (lf 999919527894007962) (lf 8855473103149164445786) (lf 999919527894007962) (lf 999919527894007962)) (lf 3277083))) (node (node (node (lf 9740061028098951421958) (lf 3408225) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 8412526037914533249156) (lf 139648178307096) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026937276495052932) (lf 112162400469046) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 127558718603428) (lf 6272559594774731063308) (lf 127558718603428) (lf 127558718603428))) (node (node (lf 11879456905) (lf 756690508633669660) (lf 11879456905) (lf 11879456905)) (node (lf 96218878664867) (lf 126454307012636) (lf 96218878664867) (lf 96218878664867)) (node (lf 13893198023) (lf 123158993305676) (lf 13893198023) (lf 13893198023)) (node (lf 16175128783) (lf 7969903248337021779988) (lf 16175128783) (lf 16175128783))) (node (node (lf 2214797333) (lf 981886982677020730) (lf 2214797333) (lf 2214797333)) (node (lf 1080961229026328744) (lf 8265096200508301541416) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 122610110881991) (lf 8634040113371674230868) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577781943) (lf 7969849213937586257956) (lf 16577781943) (lf 16577781943))) (node (node (lf 1564831) (lf 131950724448368) (lf 1564831) (lf 1564831)) (node (lf 12819325083) (lf 6863008549512073887796) (lf 12819325083) (lf 12819325083)) (node (lf 123710025162959) (lf 1080989262948466788) (lf 123710025162959) (lf 123710025162959)) (lf 3309863)))) (node (node (node (node (lf 286731) (lf 3522875) (lf 286731) (lf 286731)) (node (lf 1008894837821505680) (lf 8633832914803465977880) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 140200551833775) (lf 123157382692916) (lf 140200551833775) (lf 140200551833775)) (node (lf 53332689952801) (lf 5903588682303826657288) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 81000834017446539126980612) (lf 3375473) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1035927981531652258) (lf 981868289704280088) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 113813212455107) (lf 9371927874227233570870) (lf 113813212455107) (lf 113813212455107)) (node (lf 128108608413863) (lf 7010483400919983849484) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 29139004465171) (lf 11275427880) (lf 29139004465171) (lf 29139004465171)) (node (lf 97318390292645) (lf 1035913684256079900) (lf 97318390292645) (lf 97318390292645)) (node (lf 1080978823360118928) (lf 131955757547606) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 202317723664432) (lf 8560081968405024210970) (lf 202317723664432) (lf 202317723664432))) (node (node (lf 50031738740763) (lf 16107266160) (lf 50031738740763) (lf 50031738740763)) (node (lf 3557187621) (lf 9371972902526925963304) (lf 3557187621) (lf 3557187621)) (node (lf 66526426865689) (lf 1144030862041350228) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227907) (lf 8560262121186212380714) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1089541) (lf 3244363) (lf 1089541) (lf 1089541)) (node (lf 15235080355) (lf 8264952076524132401176) (lf 15235080355) (lf 15235080355)) (node (lf 5033746499) (lf 8043744285419708792884) (lf 5033746499) (lf 5033746499)) (node (lf 6913040483) (lf 6493974564656153624584) (lf 6913040483) (lf 6913040483))) (node (node (lf 81605370723245044590002182) (lf 3506553) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7046766629) (lf 92369446043676) (lf 7046766629) (lf 7046766629)) (node (lf 44535388921925) (lf 125356808634426) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129454227497) (lf 7231979437793722482700) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 99516071190661) (lf 981879286095626284) (lf 99516071190661) (lf 99516071190661)) (node (lf 4228243495) (lf 7896017203845363302440) (lf 4228243495) (lf 4228243495)) (node (lf 14698569923) (lf 126459138850916) (lf 14698569923) (lf 14698569923)) (node (lf 679987) (lf 7969759139746015428640) (lf 679987) (lf 679987))) (node (node (lf 18143888236565) (lf 1008922874092453972) (lf 18143888236565) (lf 18143888236565)) (node (lf 135802505322663) (lf 119858310889516) (lf 135802505322663) (lf 135802505322663)) (node (lf 1558297154224275530) (lf 8855491115348650704982) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293453) (lf 8560262132181328658494) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221601413) (lf 3490135) (lf 13221601413) (lf 13221601413)) (node (lf 125906229436579) (lf 837753101628162072) (lf 125906229436579) (lf 125906229436579)) (node (lf 55531042021381) (lf 1026919679140855860) (lf 55531042021381) (lf 55531042021381)) (node (lf 57731139264581) (lf 8191147077034557440008) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 5435957261) (lf 3539327) (lf 5435957261) (lf 5435957261)) (node (lf 128104984289417) (lf 8633886960198017777692) (lf 128104984289417) (lf 128104984289417)) (node (lf 114362968211596) (lf 1008908579166224442) (lf 114362968211596) (lf 114362968211596)) (node (lf 199018786078794) (lf 7969714097152671875092) (lf 199018786078794) (lf 199018786078794))) (node (node (lf 14429905049) (lf 1080962875944468532) (lf 14429905049) (lf 14429905049)) (node (lf 3288702993) (lf 117659019165736) (lf 3288702993) (lf 3288702993)) (node (lf 117112082825364) (lf 8855401037858544992332) (lf 117112082825364) (lf 117112082825364)) (node (lf 8121147479) (lf 6494001601647080685604) (lf 8121147479) (lf 8121147479))) (node (node (lf 4228128799) (lf 1035951068926492768) (lf 4228128799) (lf 4228128799)) (node (lf 991257) (lf 8486484153190006341676) (lf 991257) (lf 991257)) (node (lf 69825498701911) (lf 1080983765390327898) (lf 69825498701911) (lf 69825498701911)) (lf 3440925))) (node (node (node (lf 83572548509828) (lf 3375461) (lf 83572548509828) (lf 83572548509828)) (node (lf 88858040197222780681601030) (lf 7896161310237346398232) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12027664488512300269574) (lf 123157516910646) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1892455) (lf 7305577262904345001996) (lf 1892455) (lf 1892455))) (node (node (lf 14027202705) (lf 837755301926486044) (lf 14027202705) (lf 14027202705)) (node (lf 129204361715875) (lf 7896125283639350624284) (lf 129204361715875) (lf 129204361715875)) (node (lf 1695943) (lf 131955086458956) (lf 1695943) (lf 1695943)) (node (lf 17114685671) (lf 8560262109091584475156) (lf 17114685671) (lf 17114685671))) (node (node (lf 5972893705) (lf 1053944576715079738) (lf 5972893705) (lf 5972893705)) (node (lf 1080961228892078224) (lf 9371900844932887904296) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 16577667287) (lf 8486484175180238897236) (lf 16577667287) (lf 16577667287)) (node (lf 8121147497) (lf 8191291207615796346916) (lf 8121147497) (lf 8121147497))) (node (node (lf 18144022470681) (lf 6862891440528599253016) (lf 18144022470681) (lf 18144022470681)) (node (lf 1532085) (lf 7896026217641687826484) (lf 1532085) (lf 1532085)) (node (lf 140202833862815) (lf 1080992561483350122) (lf 140202833862815) (lf 140202833862815)) (lf 3195179)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522881) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 6641602569237720039448) (lf 2617548835) (lf 2617548835)) (node (lf 1144019321196298398) (lf 131953475846196) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1585320401457250336) (lf 6493884492663606050824) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 112710479093893) (lf 3482023) (lf 112710479093893) (lf 112710479093893)) (node (lf 22542605918217) (lf 8855446045267516456984) (lf 22542605918217) (lf 22542605918217)) (node (lf 129206375243971) (lf 8855473083357955145782) (lf 129206375243971) (lf 129206375243971)) (node (lf 16577781959) (lf 7969732107153134878732) (lf 16577781959) (lf 16577781959))) (node (node (lf 46731190542357) (lf 1035920282600914984) (lf 46731190542357) (lf 46731190542357)) (node (lf 11611234445) (lf 1144000075715772444) (lf 11611234445) (lf 11611234445)) (node (lf 5839167571) (lf 125358956118106) (lf 5839167571) (lf 5839167571)) (node (lf 16175145137) (lf 7969885237237047148570) (lf 16175145137) (lf 16175145137))) (node (node (lf 120407194837147) (lf 17046790270) (lf 120407194837147) (lf 120407194837147)) (node (lf 12148170917) (lf 1080956277599633448) (lf 12148170917) (lf 12148170917)) (node (lf 123709622509781) (lf 9371927891819419615318) (lf 123709622509781) (lf 123709622509781)) (node (lf 3482023) (lf 7969876242132420296752) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630585349) (lf 3178833) (lf 4630585349) (lf 4630585349)) (node (lf 1351717) (lf 810731503863889944) (lf 1351717) (lf 1351717)) (node (lf 14161584323) (lf 963869284357554228) (lf 14161584323) (lf 14161584323)) (node (lf 6913024035) (lf 6272631650169745866760) (lf 6913024035) (lf 6913024035))) (node (node (lf 1695889) (lf 3391869) (lf 1695889) (lf 1695889)) (node (lf 57727649128457) (lf 8412471988117571960860) (lf 57727649128457) (lf 57727649128457)) (node (lf 1495239061920104516) (lf 12483231802) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 13282196222757368004648) (lf 8191327223218675843084) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 117110136348821) (lf 1053936880133685292) (lf 117110136348821) (lf 117110136348821)) (node (lf 1450159) (lf 810740299956912168) (lf 1450159) (lf 1450159)) (node (lf 48933972369477) (lf 139653278580836) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023603) (lf 7231979448788838760480) (lf 2023603) (lf 2023603))) (node (node (lf 1279039888305635348) (lf 1144030862913814612) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 450613) (lf 131952938975276) (lf 450613) (lf 450613)) (node (lf 122610245066955) (lf 1144031961552978006) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260687) (lf 8560289157077627813956) (lf 3260687) (lf 3260687)))) (node (node (node (lf 7231862348606289805445) (lf 3440987) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125906229469349) (lf 117657945423896) (lf 125906229469349) (lf 125906229469349)) (node (lf 125908377182403) (lf 1080962874669400116) (lf 125908377182403) (lf 125908377182403)) (node (lf 107598678058756990325784612) (lf 8191237149027105013768) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 3288604689) (lf 837753102903230488) (lf 3288604689) (lf 3288604689)) (node (lf 1044928033423917192) (lf 819740902141902876) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 6376005711) (lf 1035930176930496570) (lf 6376005711) (lf 6376005711)) (node (lf 15772442795) (lf 8560036929110215540756) (lf 15772442795) (lf 15772442795))) (node (node (lf 14429905055) (lf 918834388870463542) (lf 14429905055) (lf 14429905055)) (node (lf 97318524526761) (lf 126455112319016) (lf 97318524526761) (lf 97318524526761)) (node (lf 52232775721031) (lf 1026932873280389196) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800631) (lf 7231889378995314442276) (lf 8523800631) (lf 8523800631))) (node (node (lf 6375858207) (lf 125353654681700) (lf 6375858207) (lf 6375858207)) (node (lf 34638576115739) (lf 1008900882584829996) (lf 34638576115739) (lf 34638576115739)) (node (lf 69825364418591) (lf 1035951067651424352) (lf 69825364418591) (lf 69825364418591)) (lf 3211553))) (node (node (node (lf 106507) (lf 3506533) (lf 106507) (lf 106507)) (node (lf 88859811120685952352403462) (lf 8634031073187070640152) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821735768159698950) (lf 131953610063926) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 56631493189671) (lf 8191020978444014092300) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 10109185075051814354963) (lf 963856091493089308) (lf 10109185075051814354963) (lf 10109185075051814354963)) (node (lf 8633913991695816810634) (lf 8486457122796149047324) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 12396644407632502292496) (lf 123159530176596) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 17114685615) (lf 6493974574551758274586) (lf 17114685615) (lf 17114685615))) (node (node (lf 10805780617) (lf 13690830855) (lf 10805780617) (lf 10805780617)) (node (lf 3959873587) (lf 8486466136592473571368) (lf 3959873587) (lf 3959873587)) (node (lf 16577716439) (lf 8855446078252865290324) (lf 16577716439) (lf 16577716439)) (node (lf 2089087) (lf 8560081975002093977638) (lf 2089087) (lf 2089087))) (node (node (lf 6509830173) (lf 702645112806801432) (lf 6509830173) (lf 6509830173)) (node (lf 1482909) (lf 8486322028001467220020) (lf 1482909) (lf 1482909)) (node (lf 140202699612367) (lf 792710508083281932) (lf 140202699612367) (lf 140202699612367)) (lf 3375405)))) (node (node (node (node (lf 1597573) (lf 3162439) (lf 1597573) (lf 1597573)) (node (lf 3422871587) (lf 8264916047727113371672) (lf 3422871587) (lf 3422871587)) (node (lf 516145) (lf 918833288083767348) (lf 516145) (lf 516145)) (node (lf 123710025113761) (lf 5682263782215928414216) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 7526974222789667537028) (lf 3506547) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 57727649128487) (lf 1026904285978066968) (lf 57727649128487) (lf 57727649128487)) (node (lf 129207314800843) (lf 1053942376416755766) (lf 129207314800843) (lf 129207314800843)) (node (lf 1908841) (lf 6494019602851450667020) (lf 1908841) (lf 1908841))) (node (node (lf 46732801122309) (lf 92367030124555) (lf 46732801122309) (lf 46732801122309)) (node (lf 11611185293) (lf 7822194198753371848744) (lf 11611185293) (lf 11611185293)) (node (lf 5839151123) (lf 14630715482) (lf 5839151123) (lf 5839151123)) (node (lf 974965) (lf 8191327230915257237530) (lf 974965) (lf 974965))) (node (node (lf 120409073901723) (lf 1008918476045942860) (lf 120409073901723) (lf 120409073901723)) (node (lf 1499191) (lf 100067101294636) (lf 1499191) (lf 1499191)) (node (lf 123159866687700) (lf 9371954913417183887446) (lf 123159866687700) (lf 123159866687700)) (node (lf 3227913) (lf 7969930285327948841008) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483200005) (lf 3375445) (lf 2483200005) (lf 2483200005)) (node (lf 55528894275589) (lf 8855256894083166552088) (lf 55528894275589) (lf 55528894275589)) (node (lf 15235342531) (lf 8486484157588052852788) (lf 15235342531) (lf 15235342531)) (node (lf 15369789603) (lf 8560027915313891016712) (lf 15369789603) (lf 15369789603))) (node (node (lf 1433759) (lf 3506557) (lf 1433759) (lf 1433759)) (node (lf 92919941079177) (lf 8412490002516081475612) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912724082885) (lf 8265096210403906191418) (lf 114912724082885) (lf 114912724082885)) (node (lf 132506789388457) (lf 7010456383720266088468) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 7822230220957885309074) (lf 819754097556504628) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12819226791) (lf 819747499211669544) (lf 12819226791) (lf 12819226791)) (node (lf 12544308434414017740820) (lf 139653412798566) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 135255098540210) (lf 8560145022098342395936) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 88521223397525) (lf 1080981567642140758) (lf 88521223397525) (lf 88521223397525)) (node (lf 991287) (lf 8265096202707324796972) (lf 991287) (lf 991287)) (node (lf 122060489244874) (lf 1008926171352268890) (lf 122060489244874) (lf 122060489244874)) (node (lf 3195157) (lf 8560289168072744091736) (lf 3195157) (lf 3195157)))) (node (node (node (lf 79790579942186610048679940) (lf 3162463) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 125906229436549) (lf 126454038577176) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377182341) (lf 8264979114614571089974) (lf 125908377182341) (lf 125908377182341)) (node (lf 128108474425509) (lf 5682263784414951669772) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 10805715085) (lf 981868290979348504) (lf 10805715085) (lf 10805715085)) (node (lf 58827831877675) (lf 116558702215196) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027448523) (lf 1144016568390189114) (lf 14027448523) (lf 14027448523)) (node (lf 17114734827) (lf 7969849205141493235732) (lf 17114734827) (lf 17114734827))) (node (node (lf 117659959279768) (lf 1080963975456096310) (lf 117659959279768) (lf 117659959279768)) (node (lf 132503030833321) (lf 139649252048936) (lf 132503030833321) (lf 132503030833321)) (node (lf 12618104422856315822162) (lf 1080976068808933452) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 17114783975) (lf 7969786163542802956324) (lf 17114783975) (lf 17114783975))) (node (node (lf 14966595743) (lf 1144040758518464614) (lf 14966595743) (lf 14966595743)) (node (lf 1414164371814629402) (lf 1035922480349102124) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123710025195735) (lf 8855473108646722584676) (lf 123710025195735) (lf 123710025195735)) (lf 3309861))) (node (node (node (lf 1155211) (lf 3424615) (lf 1155211) (lf 1155211)) (node (lf 100617059377319) (lf 8412679151501408124952) (lf 100617059377319) (lf 100617059377319)) (node (lf 126458200121538) (lf 918834387595395126) (lf 126458200121538) (lf 126458200121538)) (node (lf 13208400238163494748198) (lf 6272586616372495335436) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 14161191059) (lf 1035913685531148316) (lf 14161191059) (lf 14161191059)) (node (lf 26941055131685) (lf 8634040082585348653084) (lf 26941055131685) (lf 26941055131685)) (node (lf 132505178595533) (lf 131955623329876) (lf 132505178595533) (lf 132505178595533)) (node (lf 1144046262452797614) (lf 8560009910810986151962) (lf 1144046262452797614) (lf 1144046262452797614))) (node (node (lf 119307817394325) (lf 14362435670) (lf 119307817394325) (lf 119307817394325)) (node (lf 12148170915) (lf 8412697174696010661928) (lf 12148170915) (lf 12148170915)) (node (lf 53332287348821) (lf 8855464092651374805076) (lf 53332287348821) (lf 53332287348821)) (node (lf 210015244501054) (lf 8191147095726255112234) (lf 210015244501054) (lf 210015244501054))) (node (node (lf 123705863954589) (lf 92369177608216) (lf 123705863954589) (lf 123705863954589)) (node (lf 4228341815) (lf 102266661453876) (lf 4228341815) (lf 4228341815)) (node (lf 8265145767599913156766) (lf 972865488294707232) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3309873))))) (node (node (node (node (node (lf 155653) (lf 3391803) (lf 155653) (lf 155653)) (node (lf 123705863905425) (lf 8264898033328603856920) (lf 123705863905425) (lf 123705863905425)) (node (lf 105015911309487) (lf 116560312827956) (lf 105015911309487) (lf 105015911309487)) (node (lf 1843297) (lf 999917872384557144) (lf 1843297) (lf 1843297))) (node (node (lf 42334217805837) (lf 3441003) (lf 42334217805837) (lf 42334217805837)) (node (lf 819750800968704162) (lf 9371909843336049639448) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 99739700883462732043010058) (lf 8486484158687564480566) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15638257863) (lf 6125039685380314759180) (lf 15638257863) (lf 15638257863))) (node (node (lf 14161240211) (lf 774711504212951080) (lf 14161240211) (lf 14161240211)) (node (lf 1351106279510458380) (lf 8486529180390187106332) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 132506252353681) (lf 125358687682646) (lf 132506252353681) (lf 132506252353681)) (node (lf 1974385) (lf 7969759136447480545306) (lf 1974385) (lf 1974385))) (node (node (lf 32437673631771) (lf 15301959780) (lf 32437673631771) (lf 32437673631771)) (node (lf 12550824099) (lf 8486529186987256873000) (lf 12550824099) (lf 12550824099)) (node (lf 66526426882073) (lf 9371981933915436531796) (lf 66526426882073) (lf 66526426882073)) (node (lf 3162371) (lf 8560145027595900534826) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597587) (lf 3342663) (lf 1597587) (lf 1597587)) (node (lf 15235063971) (lf 7527082313574408159256) (lf 15235063971) (lf 15235063971)) (node (lf 1597507) (lf 8634031088580233429044) (lf 1597507) (lf 1597507)) (node (lf 1013431976446263456) (lf 8559955857719852957704) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 385055) (lf 3424633) (lf 385055) (lf 385055)) (node (lf 26940786647049) (lf 1080947481506611224) (lf 26940786647049) (lf 26940786647049)) (node (lf 8634058123378647646346) (lf 117660227125306) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 62129454243881) (lf 7010555458514021908492) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 117108525670547) (lf 11543863340) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228259887) (lf 9371720700947792756776) (lf 4228259887) (lf 4228259887)) (node (lf 14698602707) (lf 131956428636256) (lf 14698602707) (lf 14698602707)) (node (lf 974899) (lf 6494001599448057430048) (lf 974899) (lf 974899))) (node (node (lf 8043618171440365453450) (lf 1144026464867303500) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819292339) (lf 112161729380396) (lf 12819292339) (lf 12819292339)) (node (lf 1794139) (lf 8855473100950141190230) (lf 1794139) (lf 1794139)) (node (lf 3195149) (lf 7969930293024530235454) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221568645) (lf 3359063) (lf 13221568645) (lf 13221568645)) (node (lf 99517145063587) (lf 7896044216647034552344) (lf 99517145063587) (lf 99517145063587)) (node (lf 46734412128323) (lf 1008905280631341108) (lf 46734412128323) (lf 46734412128323)) (node (lf 15772442787) (lf 6494019600652427411464) (lf 15772442787) (lf 15772442787))) (node (node (lf 1140957193) (lf 3441023) (lf 1140957193) (lf 1140957193)) (node (lf 97318121808009) (lf 8043591149838238384156) (lf 97318121808009) (lf 97318121808009)) (node (lf 936861435992506508) (lf 963872582892437562) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 131957033566376) (lf 6493974571253223391252) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 12282175635) (lf 1026919680415924276) (lf 12282175635) (lf 12282175635)) (node (lf 7583703087) (lf 837761897721184296) (lf 7583703087) (lf 7583703087)) (node (lf 118761551708356) (lf 139654083887216) (lf 118761551708356) (lf 118761551708356)) (node (lf 2023543) (lf 7969930276531855818784) (lf 2023543) (lf 2023543))) (node (node (lf 10805813389) (lf 1053962168901124186) (lf 10805813389) (lf 10805813389)) (node (lf 8120606745) (lf 963864886311043116) (lf 8120606745) (lf 8120606745)) (node (lf 1826911) (lf 1035947769116541018) (lf 1826911) (lf 1826911)) (lf 3293467))) (node (node (node (lf 92919001325701) (lf 3440993) (lf 92919001325701) (lf 92919001325701)) (node (lf 8412526040113556504708) (lf 8855355973274968883224) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670172895966150788) (lf 116560447045686) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1044961022799544484) (lf 6493920523659648335884) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 14026940553) (lf 774704907143184412) (lf 14026940553) (lf 14026940553)) (node (lf 102815948431523) (lf 131951865233436) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966972619) (lf 125358016593996) (lf 14966972619) (lf 14966972619)) (node (lf 16175128751) (lf 7969930269934786052116) (lf 16175128751) (lf 16175128751))) (node (node (lf 1677893641) (lf 1008908580441292858) (lf 1677893641) (lf 1677893641)) (node (lf 8855234388183685070992) (lf 8412670153098246389800) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 135804653084887) (lf 8855401042256591503444) (lf 135804653084887) (lf 135804653084887)) (node (lf 16577650871) (lf 8560145024297365651492) (lf 16577650871) (lf 16577650871))) (node (node (lf 1826975) (lf 139647305891960) (lf 1826975) (lf 1826975)) (node (lf 105015911276699) (lf 100067638165556) (lf 105015911276699) (lf 105015911276699)) (node (lf 140202833862871) (lf 1144039658134372452) (lf 140202833862871) (lf 140202833862871)) (lf 3326247)))) (node (node (node (node (lf 548875) (lf 3277119) (lf 548875) (lf 548875)) (node (lf 1008894837821472912) (lf 8855193843688383250456) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 140200551833759) (lf 125356405981236) (lf 140200551833759) (lf 140200551833759)) (node (lf 53332287299617) (lf 6051162634893771505672) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 112709673787525) (lf 3408241) (lf 112709673787525) (lf 112709673787525)) (node (lf 1384489) (lf 9371927857734559154200) (lf 1384489) (lf 1384489)) (node (lf 120410416455883) (lf 1008906380142968886) (lf 120410416455883) (lf 120410416455883)) (node (lf 15504007367) (lf 7453205258689818394636) (lf 15504007367) (lf 15504007367))) (node (node (lf 46731190509587) (lf 918826692289069096) (lf 46731190509587) (lf 46731190509587)) (node (lf 11879686315) (lf 9371981903129110954012) (lf 11879686315) (lf 11879686315)) (node (lf 1080987069898670224) (lf 14362280022) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 202317723467824) (lf 7231979445490303877146) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 85231410240267290920763402) (lf 983047) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 3557187605) (lf 8855473075661373751336) (lf 3557187605) (lf 3557187605)) (node (lf 66526963769369) (lf 8486484176279750525014) (lf 66526963769369) (lf 66526963769369)) (node (lf 3293443) (lf 7969849220534656024624) (lf 3293443) (lf 3293443)))) (node (node (node (lf 872488965) (lf 3342667) (lf 872488965) (lf 872488965)) (node (lf 12013887651) (lf 8412526029114077249560) (lf 12013887651) (lf 12013887651)) (node (lf 5570617411) (lf 8412679166894570913844) (lf 5570617411) (lf 5570617411)) (node (lf 7181475939) (lf 7969714090555602108424) (lf 7181475939) (lf 7181475939))) (node (node (lf 1187979) (lf 3187075) (lf 1187979) (lf 1187979)) (node (lf 57727112224777) (lf 7527028272577902870556) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535388921869) (lf 126456320278586) (lf 44535388921869) (lf 44535388921869)) (node (lf 66527500738601) (lf 7969849200743446724620) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 117108257235077) (lf 1008900883859898412) (lf 117108257235077) (lf 117108257235077)) (node (lf 11879702699) (lf 8264952085320225423400) (lf 11879702699) (lf 11879702699)) (node (lf 14698569875) (lf 128658162139236) (lf 14698569875) (lf 14698569875)) (node (lf 13651122103079349665842) (lf 8560054950105794822176) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 18143888236557) (lf 1026937272601968724) (lf 18143888236557) (lf 18143888236557)) (node (lf 16577454263) (lf 125355869110316) (lf 16577454263) (lf 16577454263)) (node (lf 1558297154224275482) (lf 1053959968602800214) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162383) (lf 8560181070686570725444) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074183301) (lf 3277145) (lf 11074183301) (lf 11074183301)) (node (lf 95119098552453) (lf 9371783742546483036184) (lf 95119098552453) (lf 95119098552453)) (node (lf 11953940561512599404548) (lf 9371972909123995729972) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 57731139018789) (lf 8560081958509419560968) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 2214731785) (lf 702645114081869848) (lf 2214731785) (lf 2214731785)) (node (lf 792726454291169416) (lf 810733702887145500) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1695823) (lf 8486529196882861523002) (lf 1695823) (lf 1695823)) (node (lf 199018786078762) (lf 7969732111551181389844) (lf 199018786078762) (lf 199018786078762))) (node (node (lf 12282224787) (lf 98965375615028) (lf 12282224787) (lf 12282224787)) (node (lf 7583703085) (lf 119858042454056) (lf 7583703085) (lf 7583703085)) (node (lf 118761551593620) (lf 963882478497087564) (lf 118761551593620) (lf 118761551593620)) (node (lf 8121147447) (lf 7969741127546529169444) (lf 8121147447) (lf 8121147447))) (node (node (lf 6375612447) (lf 1053965467436007520) (lf 6375612447) (lf 6375612447)) (node (lf 8120508441) (lf 8634058105779951190060) (lf 8120508441) (lf 8120508441)) (node (lf 69825364451415) (lf 1144034160576233562) (lf 69825364451415) (lf 69825364451415)) (lf 3473693))) (node (node (node (lf 92368641532036) (lf 3391845) (lf 92368641532036) (lf 92368641532036)) (node (lf 88859811084653856798556166) (lf 8043735262827291246616) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027736546106338197510) (lf 125356540198966) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 57731273482311) (lf 7453151215494289850380) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 7674638256168252833928) (lf 10470121500) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 129205167022243) (lf 918820093944234012) (lf 129205167022243) (lf 129205167022243)) (node (lf 1827023) (lf 13691191372) (lf 1827023) (lf 1827023)) (node (lf 15772475599) (lf 8560289130689348747284) (lf 15772475599) (lf 15772475599))) (node (node (lf 10805780629) (lf 1080966174479351866) (lf 10805780629) (lf 10805780629)) (node (lf 1466419) (lf 8043744278822639026216) (lf 1466419) (lf 1466419)) (node (lf 14967038163) (lf 981901275053113428) (lf 14967038163) (lf 14967038163)) (node (lf 8121032793) (lf 8560262117887677497380) (lf 8121032793) (lf 8121032793))) (node (node (lf 2214846493) (lf 85772107743256) (lf 2214846493) (lf 2214846493)) (node (lf 1532077) (lf 8043600170231632674868) (lf 1532077) (lf 1532077)) (node (lf 122610245099727) (lf 1144042956669255786) (lf 122610245099727) (lf 122610245099727)) (lf 3244331)))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 1138821) (lf 1138821)) (node (lf 2885984291) (lf 94568200896536) (lf 2885984291) (lf 2885984291)) (node (lf 1144019321196232862) (lf 12080578612) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1585320401054597152) (lf 7453115184498247565320) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 112711552835717) (lf 3359091) (lf 112711552835717) (lf 112711552835717)) (node (lf 57727112241189) (lf 1008889887468552216) (lf 57727112241189) (lf 57727112241189)) (node (lf 129207314784459) (lf 1035927977907241014) (lf 129207314784459) (lf 129207314784459)) (node (lf 16577781927) (lf 8560027917512914272268) (lf 16577781927) (lf 16577781927))) (node (node (lf 46732801155093) (lf 1053934681110429736) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879686309) (lf 6641602578033813061672) (lf 11879686309) (lf 11879686309)) (node (lf 6107603027) (lf 126458467762266) (lf 6107603027) (lf 6107603027)) (node (lf 16174948529) (lf 7969903251635556663322) (lf 16174948529) (lf 16174948529))) (node (node (lf 120407060603027) (lf 954875280517398604) (lf 120407060603027) (lf 120407060603027)) (node (lf 12148170901) (lf 1144006672785539112) (lf 12148170901) (lf 12148170901)) (node (lf 119311441764505) (lf 8412724221582542372950) (lf 119311441764505) (lf 119311441764505)) (node (lf 3514795) (lf 8560172052492199690288) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409392645) (lf 3211601) (lf 1409392645) (lf 1409392645)) (node (lf 29140078370853) (lf 9371756720948718764056) (lf 29140078370853) (lf 29140078370853)) (node (lf 15235326147) (lf 9371909858729212428340) (lf 15235326147) (lf 15235326147)) (node (lf 15504023779) (lf 6493992579054663139336) (lf 15504023779) (lf 15504023779))) (node (node (lf 1302667) (lf 3416479) (lf 1302667) (lf 1302667)) (node (lf 7046766601) (lf 8855193845887406506012) (lf 7046766601) (lf 7046766601)) (node (lf 1495239061920104460) (lf 139650460008506) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 132506789404901) (lf 8560262104693537964044) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 117110136283269) (lf 1080958477897957420) (lf 117110136283269) (lf 117110136283269)) (node (lf 11745452199) (lf 9371756729744811786280) (lf 11745452199) (lf 11745452199)) (node (lf 46734814781461) (lf 128658296356966) (lf 46734814781461) (lf 46734814781461)) (node (lf 1859795) (lf 7674701306558673305632) (lf 1859795) (lf 1859795))) (node (node (lf 1279039888305635340) (lf 1008923973604081750) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 8120623157) (lf 11543707692) (lf 8120623157) (lf 8120623157)) (node (lf 122610245066907) (lf 8486511200076538052698) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293455) (lf 8191327255104513048646) (lf 3293455) (lf 3293455)))) (node (node (node (lf 73735) (lf 3473755) (lf 73735) (lf 73735)) (node (lf 125905424130181) (lf 119856968712216) (lf 125905424130181) (lf 125905424130181)) (node (lf 125908377247941) (lf 1144013269855305780) (lf 125908377247941) (lf 125908377247941)) (node (lf 13134604253569890156580) (lf 7674755336560062316552) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 5436088337) (lf 10201686040) (lf 5436088337) (lf 5436088337)) (node (lf 1044931881915957384) (lf 102265050841116) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 5302214727) (lf 9371981919621785370682) (lf 5302214727) (lf 5302214727)) (node (lf 15772246187) (lf 7969759133148945661972) (lf 15772246187) (lf 15772246187))) (node (node (lf 100066162573458) (lf 981884783653765174) (lf 100066162573458) (lf 100066162573458)) (node (lf 132503030849709) (lf 128654135607336) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232641470535) (lf 8855473095452583051340) (lf 52232641470535) (lf 52232641470535)) (node (lf 7986798679) (lf 7969759141945038684196) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805829787) (lf 1144039659006836836) (lf 10805829787) (lf 10805829787)) (node (lf 34638576050203) (lf 8486529189186280128556) (lf 34638576050203) (lf 34638576050203)) (node (lf 105784551419033653416149022) (lf 1053965466160939104) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3178789))) (node (node (node (lf 221195) (lf 3539301) (lf 221195) (lf 221195)) (node (lf 96218610196643) (lf 8855392002071987912728) (lf 96218610196643) (lf 96218610196643)) (node (lf 127008023044291) (lf 12214796342) (lf 127008023044291) (lf 127008023044291)) (node (lf 65427854647335) (lf 8559955859918876213260) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1220755) (lf 981870490002604060) (lf 1220755) (lf 1220755)) (node (lf 8633913990596238000266) (lf 954848890963263516) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12396716465226540220432) (lf 125358553464916) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 17114652879) (lf 7010483408616565243930) (lf 17114652879) (lf 17114652879))) (node (node (lf 14563942553) (lf 13690830859) (lf 14563942553) (lf 14563942553)) (node (lf 3959840803) (lf 8634040089182418419752) (lf 3959840803) (lf 3959840803)) (node (lf 16577650887) (lf 1008922872817385556) (lf 16577650887) (lf 16577650887)) (node (lf 210015244697694) (lf 8560262118987189125158) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 6509830169) (lf 9371648634557661675544) (lf 6509830169) (lf 6509830169)) (node (lf 1417373) (lf 8633895980591412068404) (lf 1417373) (lf 1417373)) (node (lf 140202699579599) (lf 855760902866583564) (lf 140202699579599) (lf 140202699579599)) (lf 3457325)))) (node (node (node (node (lf 1204363) (lf 3211591) (lf 1204363) (lf 1204363)) (node (lf 6644097059) (lf 774702706844860440) (lf 6644097059) (lf 6644097059)) (node (lf 516129) (lf 8043735278220454035508) (lf 516129) (lf 516129)) (node (lf 123709622460577) (lf 5903624711100845686792) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 7527046280383705464964) (lf 3539315) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 2751782921) (lf 9371972893730832941080) (lf 2751782921) (lf 2751782921)) (node (lf 129207314768067) (lf 1080963974181027894) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129454243941) (lf 7010528436916257636364) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 83417800140907063963435012) (lf 92368305848360) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 792728653582860428) (lf 7895981175048344272936) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14430150867) (lf 139652607492186) (lf 14430150867) (lf 14430150867)) (node (lf 958563) (lf 8560262112390119358490) (lf 958563) (lf 958563))) (node (node (lf 120409073868947) (lf 1035940073810214988) (lf 120409073868947) (lf 120409073868947)) (node (lf 3691405351) (lf 819749698234925100) (lf 3691405351) (lf 3691405351)) (node (lf 1008925627905638552) (lf 8486529212276024311894) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3260681) (lf 8191327243009885143088) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630814725) (lf 3391829) (lf 4630814725) (lf 4630814725)) (node (lf 88253503491431971867082756) (lf 819738703118647320) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14161633475) (lf 8634058110177997701172) (lf 14161633475) (lf 14161633475)) (node (lf 15772475619) (lf 6494001586253917896712) (lf 15772475619) (lf 15772475619))) (node (node (lf 1695903) (lf 3539325) (lf 1695903) (lf 1695903)) (node (lf 128104447402149) (lf 774704905868115996) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912724082829) (lf 8486457139288823463994) (lf 114912724082829) (lf 114912724082829)) (node (lf 131957033582820) (lf 7453178241490100633620) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 7822230218758660702340) (lf 12080734260) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1433767) (lf 102265856147496) (lf 1433767) (lf 1433767)) (node (lf 12544308436063486509076) (lf 131957099724906) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 991349) (lf 7969876233336327274528) (lf 991349) (lf 991349))) (node (node (lf 10805813403) (lf 117657073287254) (lf 10805813403) (lf 10805813403)) (node (lf 434217) (lf 954857687056285740) (lf 434217) (lf 434217)) (node (lf 122060489244826) (lf 8634103167064992415834) (lf 122060489244826) (lf 122060489244826)) (lf 3227925))) (node (node (node (lf 9739988966106397196292) (lf 3277151) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 6641602578041397330052) (lf 128653061865496) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1026937276964839618) (lf 8412553067204515938358) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 125909316706469) (lf 5903624713299868942348) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 11879456909) (lf 1026904287253135384) (lf 11879456909) (lf 11879456909)) (node (lf 90067113590792198824411146) (lf 117658213859356) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027448519) (lf 116561923440716) (lf 14027448519) (lf 14027448519)) (node (lf 16175161551) (lf 7969876226739257507860) (lf 16175161551) (lf 16175161551))) (node (node (lf 117659959279762) (lf 100064887242806) (lf 117659959279762) (lf 117659959279762)) (node (lf 132503030833297) (lf 7896125290236420390952) (lf 132503030833297) (lf 132503030833297)) (node (lf 12618104419557713788998) (lf 1144026463994839116) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 17114783959) (lf 8191147092427720228900) (lf 17114783959) (lf 17114783959))) (node (node (lf 1302683) (lf 1080992562758418538) (lf 1302683) (lf 1302683)) (node (lf 1414164371814563866) (lf 1053936878858616876) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 123710025195727) (lf 1035953266674679908) (lf 123710025195727) (lf 123710025195727)) (lf 3162407))) (node (node (node (lf 1269899) (lf 3457383) (lf 1269899) (lf 1269899)) (node (lf 127005875314855) (lf 8486466127796380549144) (lf 127005875314855) (lf 127005875314855)) (node (lf 126458200178887) (lf 954863184614424630) (lf 126458200178887) (lf 126458200178887)) (node (lf 15638257891) (lf 7010456379322219577356) (lf 15638257891) (lf 15638257891))) (node (node (lf 1269907) (lf 1053928084040663068) (lf 1269907) (lf 1269907)) (node (lf 26941055131661) (lf 8855401011470265925660) (lf 26941055131661) (lf 26941055131661)) (node (lf 132506252353743) (lf 14228062292) (lf 132506252353743) (lf 132506252353743)) (node (lf 1080992568866095278) (lf 7969732114849716273178) (lf 1080992568866095278) (lf 1080992568866095278))) (node (node (lf 119307280490633) (lf 14630871130) (lf 119307280490633) (lf 119307280490633)) (node (lf 12148170899) (lf 981877085797302312) (lf 12148170899) (lf 12148170899)) (node (lf 66526426882133) (lf 1026937271326900308) (lf 66526426882133) (lf 66526426882133)) (node (lf 17114783967) (lf 8560081977201117233194) (lf 17114783967) (lf 17114783967))) (node (node (lf 123705863954585) (lf 7527028270378879615000) (lf 123705863954585) (lf 123705863954585)) (node (lf 8523341883) (lf 7822257255745224917044) (lf 8523341883) (lf 8523341883)) (node (lf 9371954918371161194654) (lf 972870985852846122) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3424565))))) (node (node (node (node (node (lf 286725) (lf 3473723) (lf 286725) (lf 286725)) (node (lf 725166411895472272) (lf 8412471985918548705304) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 140200551866551) (lf 117659824472116) (lf 140200551866551) (lf 140200551866551)) (node (lf 53332690018385) (lf 5460866824533992112136) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 80999653353768227677749252) (lf 3457387) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1035923583082487970) (lf 8412697165899917639704) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 99740291179273090748661770) (lf 8855419040162426601526) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638257831) (lf 6272613637970259607564) (lf 15638257831) (lf 15638257831))) (node (node (lf 1220629) (lf 810740301231980584) (lf 1220629) (lf 1220629)) (node (lf 1351104630041640972) (lf 8855464061865049227292) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1080987069898670284) (lf 126458199326806) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 62129454063665) (lf 7969786158045244817434) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 32437539397651) (lf 15436177510) (lf 32437539397651) (lf 32437539397651)) (node (lf 6863008549520194945170) (lf 8855464068462118993960) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 66526963769429) (lf 1053958869091172436) (lf 66526963769429) (lf 66526963769429)) (node (lf 3187075) (lf 8560172049193664806954) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597603) (lf 3162443) (lf 1597603) (lf 1597603)) (node (lf 11476983971) (lf 7822230218754297856024) (lf 11476983971) (lf 11476983971)) (node (lf 4765294659) (lf 954862085102796852) (lf 4765294659) (lf 4765294659)) (node (lf 123709555343520) (lf 5903651732698609958920) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 647199) (lf 3449251) (lf 647199) (lf 647199)) (node (lf 57727649128485) (lf 1143997876692516888) (lf 57727649128485) (lf 57727649128485)) (node (lf 8634058124478159274122) (lf 119859250413626) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 66527500754985) (lf 7969786150348663422988) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 117110136283283) (lf 954857688331354156) (lf 117110136283283) (lf 117110136283283)) (node (lf 3154468903) (lf 6715425583125804515368) (lf 3154468903) (lf 3154468903)) (node (lf 14430134467) (lf 15033368672) (lf 14430134467) (lf 14430134467)) (node (lf 811091) (lf 8560036935707285307424) (lf 811091) (lf 811091))) (node (node (lf 8043618172539877081226) (lf 963886877818667092) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12282388647) (lf 116559775957036) (lf 12282388647) (lf 12282388647)) (node (lf 52232909840411) (lf 1035945570093285462) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244301) (lf 8191291221909447508030) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10000375941) (lf 3408215) (lf 10000375941) (lf 10000375941)) (node (lf 125905424130211) (lf 8412553050711841521688) (lf 125905424130211) (lf 125905424130211)) (node (lf 55531042021443) (lf 9371954894725486215220) (lf 55531042021443) (lf 55531042021443)) (node (lf 8634112179769926238370) (lf 8560054936911655288840) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 2214731789) (lf 3473791) (lf 2214731789) (lf 2214731789)) (node (lf 128104984289445) (lf 8264952078723155656732) (lf 128104984289445) (lf 128104984289445)) (node (lf 114362968260748) (lf 8486484160886587736122) (lf 114362968260748) (lf 114362968260748)) (node (lf 1925227) (lf 7010483405318030360596) (lf 1925227) (lf 1925227))) (node (node (lf 14429659283) (lf 1035926879670681652) (lf 14429659283) (lf 14429659283)) (node (lf 3288703017) (lf 112161460944936) (lf 3288703017) (lf 3288703017)) (node (lf 118761551708308) (lf 17046683768) (lf 118761551708308) (lf 118761551708308)) (node (lf 8523817079) (lf 8191327234213792120864) (lf 8523817079) (lf 8523817079))) (node (node (lf 720662262378037388) (lf 119856096542810) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 335897) (lf 9371909854331165917228) (lf 335897) (lf 335897)) (node (lf 53332690034775) (lf 9371981937213971415130) (lf 53332690034775) (lf 53332690034775)) (lf 3375389))) (node (node (node (lf 92919001391241) (lf 3490145) (lf 92919001391241) (lf 92919001391241)) (node (lf 8412526040113757855876) (lf 918817894920978456) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1026937276964839556) (lf 117659958689846) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 125909249589412) (lf 7010429357724455305228) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 11879587985) (lf 810733704162213916) (lf 11879587985) (lf 11879587985)) (node (lf 129204227498147) (lf 10469965852) (lf 129204227498147) (lf 129204227498147)) (node (lf 1695947) (lf 126457528238156) (lf 1695947) (lf 1695947)) (node (lf 17114734799) (lf 8191291198819703324692) (lf 17114734799) (lf 17114734799))) (node (node (lf 2214797321) (lf 1026922978950807610) (lf 2214797321) (lf 2214797321)) (node (lf 1080961229026328720) (lf 8634031081983163662376) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14967054551) (lf 963886876543598676) (lf 14967054551) (lf 14967054551)) (node (lf 1144050110474928310) (lf 8560172045895129923620) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 14966841503) (lf 6198808653873847435288) (lf 14966841503) (lf 14966841503)) (node (lf 105015911211163) (lf 7527091336166825705524) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025162911) (lf 1053968764695822438) (lf 123710025162911) (lf 123710025162911)) (lf 3408169)))) (node (node (node (node (lf 286739) (lf 3350935) (lf 286739) (lf 286739)) (node (lf 1008894837687255184) (lf 756688308335345688) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 860289795624386718) (lf 126455917625396) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1585320401457315920) (lf 6124949611188743929864) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 112710479126669) (lf 3441009) (lf 112710479126669) (lf 112710479126669)) (node (lf 26940786663461) (lf 8412724187497681911832) (lf 26940786663461) (lf 26940786663461)) (node (lf 129206509478091) (lf 1026920778652483638) (lf 129206509478091) (lf 129206509478091)) (node (lf 15504007335) (lf 7969714092754625363980) (lf 15504007335) (lf 15504007335))) (node (node (lf 46732801122323) (lf 963862688562855976) (lf 46732801122323) (lf 46732801122323)) (node (lf 97318390292621) (lf 1053928082765594652) (lf 97318390292621) (lf 97318390292621)) (node (lf 1080987069898653840) (lf 139652339056726) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1657386792259289136) (lf 7969849208440028119066) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 85232590957989897410068490) (lf 983051) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 3557072917) (lf 1035920281325846568) (lf 3557072917) (lf 3557072917)) (node (lf 12691792317210438565912) (lf 8855419057754612645974) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3318163) (lf 8191210149419573297200) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409359877) (lf 3457357) (lf 1409359877) (lf 1409359877)) (node (lf 15235113123) (lf 8486313005409049673752) (lf 15235113123) (lf 15235113123)) (node (lf 13356277955) (lf 8486466143189543338036) (lf 13356277955) (lf 13356277955)) (node (lf 7181492323) (lf 8560009900915381501960) (lf 7181492323) (lf 7181492323))) (node (node (lf 1302673) (lf 3219847) (lf 1302673) (lf 1302673)) (node (lf 3288670217) (lf 7895963154052764991516) (lf 3288670217) (lf 3288670217)) (node (lf 42336231399437) (lf 128655343566906) (lf 42336231399437) (lf 42336231399437)) (node (lf 66528037642281) (lf 8560145011103226118156) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 117110136316053) (lf 1026915282369413164) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702695) (lf 8412526037910170271784) (lf 11879702695) (lf 11879702695)) (node (lf 8043744303020015894674) (lf 131956697071716) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023651) (lf 7969786161343779700768) (lf 2023651) (lf 2023651))) (node (node (lf 15944730714125) (lf 1035944471856726100) (lf 15944730714125) (lf 15944730714125)) (node (lf 16577388711) (lf 126455380754476) (lf 16577388711) (lf 16577388711)) (node (lf 1558297154224209946) (lf 1080981566367072342) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211535) (lf 8560199085085080240196) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221666949) (lf 3359067) (lf 13221666949) (lf 13221666949)) (node (lf 125905692598437) (lf 112160387203096) (lf 125905692598437) (lf 125905692598437)) (node (lf 117111747289283) (lf 1035926878395613236) (lf 117111747289283) (lf 117111747289283)) (node (lf 13134604255219359170628) (lf 7231979435594699227144) (lf 13134604255219359170628) (lf 13134604255219359170628))) (node (node (lf 3288473609) (lf 774702708119928856) (lf 3288473609) (lf 3288473609)) (node (lf 1044931881915957412) (lf 9371756723147742019612) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 5436465227) (lf 1026922977675739194) (lf 5436465227) (lf 5436465227)) (node (lf 1630361895557480490) (lf 8191093040436098662420) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 14429708435) (lf 837769595577647158) (lf 14429708435) (lf 14429708435)) (node (lf 7583703081) (lf 123156577386536) (lf 7583703081) (lf 7583703081)) (node (lf 1761367) (lf 981896877006602316) (lf 1761367) (lf 1761367)) (node (lf 8523800679) (lf 8560036937906308562980) (lf 8523800679) (lf 8523800679))) (node (node (lf 4228112411) (lf 123154631426144) (lf 4228112411) (lf 4228112411)) (node (lf 1531963) (lf 981879284820557868) (lf 1531963) (lf 1531963)) (node (lf 69825364451407) (lf 8486529217773582450784) (lf 69825364451407) (lf 69825364451407)) (lf 3490077))) (node (node (node (lf 92369178402948) (lf 3424613) (lf 92369178402948) (lf 92369178402948)) (node (lf 88859811120682653817520134) (lf 8412670144302153367576) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12027736550504384708614) (lf 126456051843126) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 65427989127239) (lf 7674512144379207122956) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 1204243) (lf 918820095219302428) (lf 1204243) (lf 1204243)) (node (lf 6862972516324592599178) (lf 8043735265026314502172) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1712209) (lf 117661971955796) (lf 1712209) (lf 1712209)) (node (lf 15772475567) (lf 6125039693076896153626) (lf 15772475567) (lf 15772475567))) (node (node (lf 10268876937) (lf 102263910498362) (lf 10268876937) (lf 10268876937)) (node (lf 3691421747) (lf 8265105207707556298792) (lf 3691421747) (lf 3691421747)) (node (lf 14430134471) (lf 8412724220483030745172) (lf 14430134471) (lf 14430134471)) (node (lf 13872496543863466164312) (lf 8560289139485441769508) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 2214830105) (lf 8412417942723020161048) (lf 2214830105) (lf 2214830105)) (node (lf 1532061) (lf 8264961099116549947444) (lf 1532061) (lf 1532061)) (node (lf 140202699612375) (lf 666609718516678668) (lf 140202699612375) (lf 140202699612375)) (lf 3260715)))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 1204357) (lf 1204357)) (node (lf 3422855203) (lf 7822194189957278826520) (lf 3422855203) (lf 3422855203)) (node (lf 1144019320927797406) (lf 139650057355316) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 123710025179345) (lf 7674476113383164837896) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 112711552966797) (lf 3424627) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288670247) (lf 9371954879332323426328) (lf 3288670247) (lf 3288670247)) (node (lf 120410416439491) (lf 9371981917422762115126) (lf 120410416439491) (lf 120410416439491)) (node (lf 15503777959) (lf 6494001588452941152268) (lf 15503777959) (lf 15503777959))) (node (node (lf 46731190509573) (lf 1080956278874701864) (lf 46731190509573) (lf 46731190509573)) (node (lf 97318390243469) (lf 6862963506918730334248) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107619411) (lf 128657491050586) (lf 6107619411) (lf 6107619411)) (node (lf 132506789224625) (lf 8560199061995336056858) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 120409073885339) (lf 963882479772155980) (lf 120409073885339) (lf 120409073885339)) (node (lf 12148056213) (lf 98967589650476) (lf 12148056213) (lf 12148056213)) (node (lf 123709622509721) (lf 8486511197877514797142) (lf 123709622509721) (lf 123709622509721)) (node (lf 3178761) (lf 7969903263730184568880) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483134469) (lf 3244369) (lf 2483134469) (lf 2483134469)) (node (lf 55528357437477) (lf 6863008534118911098904) (lf 55528357437477) (lf 55528357437477)) (node (lf 13624729795) (lf 8265123228703135580212) (lf 13624729795) (lf 13624729795)) (node (lf 15772459235) (lf 7969732104954111623176) (lf 15772459235) (lf 15772459235))) (node (node (lf 1433739) (lf 3441021) (lf 1433739) (lf 1433739)) (node (lf 89464347790445215167578120) (lf 756690507358601244) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 1495237412451287052) (lf 918836586618650682) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 128108608659625) (lf 6125012668180596998164) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 6641530511650192507012) (lf 94567329103916) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819226795) (lf 100066832859176) (lf 12819226795) (lf 12819226795)) (node (lf 12544308436063486623812) (lf 131956831289446) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1859763) (lf 7969849211738563002400) (lf 1859763) (lf 1859763))) (node (node (lf 1279038238836817932) (lf 1026938372113596502) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 450601) (lf 918828890037256236) (lf 450601) (lf 450601)) (node (lf 122610245001371) (lf 8634085152666482901082) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326223) (lf 8191327260602071187536) (lf 3326223) (lf 3326223)))) (node (node (node (lf 319495) (lf 3490139) (lf 319495) (lf 319495)) (node (lf 125906229502117) (lf 123155503644696) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747289221) (lf 102266795671606) (lf 117111747289221) (lf 117111747289221)) (node (lf 13134604255219358924836) (lf 8191327221019652587528) (lf 13134604255219358924836) (lf 13134604255219358924836))) (node (node (lf 5436219409) (lf 918817896196046872) (lf 5436219409) (lf 5436219409)) (node (lf 1044931881915941000) (lf 7822257242551085383708) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 6375989323) (lf 1053944575440011322) (lf 6375989323) (lf 6375989323)) (node (lf 129207784521898) (lf 7969786154746709934100) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 117658348617874) (lf 1026920779927552054) (lf 117658348617874) (lf 117658348617874)) (node (lf 132503030849705) (lf 131952670539816) (lf 132503030849705) (lf 132503030849705)) (node (lf 65427317907527) (lf 1035940072535146572) (lf 65427317907527) (lf 65427317907527)) (node (lf 7986798647) (lf 8560054952304818077732) (lf 7986798647) (lf 7986798647))) (node (node (lf 1319071) (lf 1053968765970890854) (lf 1319071) (lf 1319071)) (node (lf 32439015923739) (lf 1026915281094344748) (lf 32439015923739) (lf 32439015923739)) (node (lf 105785658228184424395685918) (lf 1080987063925211232) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3195173))) (node (node (node (lf 352267) (lf 3359079) (lf 352267) (lf 352267)) (node (lf 100616656707747) (lf 954846691940007960) (lf 100616656707747) (lf 100616656707747)) (node (lf 117661570228418) (lf 139650191573046) (lf 117661570228418) (lf 117661570228418)) (node (lf 13208400238713586335814) (lf 5903651734897633214476) (lf 13208400238713586335814) (lf 13208400238713586335814))) (node (node (lf 10403094675) (lf 1008892087766876188) (lf 10403094675) (lf 10403094675)) (node (lf 8633913991695749628042) (lf 8043744272225569259548) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12396716473473078771728) (lf 126458065109076) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 17114652847) (lf 7453205266386399789082) (lf 17114652847) (lf 17114652847))) (node (node (lf 14563877001) (lf 13691347020) (lf 14563877001) (lf 14563877001)) (node (lf 3959840787) (lf 963862687287787560) (lf 3959840787) (lf 3959840787)) (node (lf 9076798002144061571270) (lf 9371954912317672259668) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 210015244697662) (lf 7010555475006696325162) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 87046200935750735069642768) (lf 6346436649659320827928) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 102266662387868) (lf 819754096281436212) (lf 102266662387868) (lf 102266662387868)) (node (lf 140202699579551) (lf 855768599447978010) (lf 140202699579551) (lf 140202699579551)) (lf 3522861)))) (node (node (node (node (lf 1335435) (lf 3227975) (lf 1335435) (lf 1335435)) (node (lf 11208532131) (lf 6715425574329711493144) (lf 11208532131) (lf 11208532131)) (node (lf 4228259873) (lf 8265096207105371308084) (lf 4228259873) (lf 4228259873)) (node (lf 123709958062288) (lf 6124985639985762959368) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 7527046286980976582794) (lf 3252619) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7046766631) (lf 1035911485232824344) (lf 7046766631) (lf 7046766631)) (node (lf 8043708269824413548682) (lf 1144014369366933558) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 66527500755045) (lf 7453250294686092181516) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 86321931657363) (lf 1144006673658003496) (lf 86321931657363) (lf 86321931657363)) (node (lf 1433647) (lf 8412490009113151242280) (lf 1433647) (lf 1433647)) (node (lf 14698586323) (lf 125359358771296) (lf 14698586323) (lf 14698586323)) (node (lf 958515) (lf 6272631663363885400096) (lf 958515) (lf 958515))) (node (node (lf 6862900449933387776138) (lf 1053954472319729740) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4228309031) (lf 102266124582956) (lf 4228309031) (lf 4228309031)) (node (lf 119311374647448) (lf 8855464093750886432854) (lf 119311374647448) (lf 119311374647448)) (node (lf 3293449) (lf 8560262124484747264048) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9463472261) (lf 3424597) (lf 9463472261) (lf 9463472261)) (node (lf 88255274378863047984037892) (lf 9371765728147973521432) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15235375299) (lf 981883682867068980) (lf 15235375299) (lf 15235375299)) (node (lf 15504007363) (lf 7969741112153366380552) (lf 15504007363) (lf 15504007363))) (node (node (lf 1695919) (lf 3359103) (lf 1695919) (lf 1695919)) (node (lf 97318121824393) (lf 6715425576528734748700) (lf 97318121824393) (lf 97318121824393)) (node (lf 112713566560397) (lf 954865383637680186) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080992019110461608) (lf 7969687075554907602964) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 7822230220957683957892) (lf 918833289358835764) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564847) (lf 7822257249148155150376) (lf 1564847) (lf 1564847)) (node (lf 119311307530437) (lf 15704457322) (lf 119311307530437) (lf 119311307530437)) (node (lf 958565) (lf 8560172043696106668064) (lf 958565) (lf 958565))) (node (node (lf 10537361557) (lf 1144031962425442390) (lf 10537361557) (lf 10537361557)) (node (lf 434201) (lf 9371900847131911159852) (lf 434201) (lf 434201)) (node (lf 122060489179290) (lf 1026940569861783642) (lf 122060489179290) (lf 122060489179290)) (lf 3162395))) (node (node (node (lf 9740061023700435124228) (lf 3318163) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8412526040113757855906) (lf 131951596797976) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 954875284410613892) (lf 8486340043499488362550) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 128108474179749) (lf 6051198665889813790732) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 14026940557) (lf 1053925885017407512) (lf 14026940557) (lf 14026940557)) (node (lf 90068884478223274941366282) (lf 123155772080156) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966989007) (lf 117661435084876) (lf 14966989007) (lf 14966989007)) (node (lf 16175161519) (lf 7969885233938512265236) (lf 16175161519) (lf 16175161519))) (node (node (lf 1253401) (lf 12483387450) (lf 1253401) (lf 1253401)) (node (lf 132503030800529) (lf 918826691014000680) (lf 132503030800529) (lf 132503030800529)) (node (lf 122610110882003) (lf 8412679184486756958292) (lf 122610110882003) (lf 122610110882003)) (node (lf 17114783927) (lf 8560081973902582349860) (lf 17114783927) (lf 17114783927))) (node (node (lf 12819095707) (lf 128652189565034) (lf 12819095707) (lf 12819095707)) (node (lf 1414162721943142426) (lf 1080958476622889004) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 140202833862875) (lf 9371981942711529554020) (lf 140202833862875) (lf 140202833862875)) (lf 3211559))) (node (node (node (lf 1400971) (lf 3309929) (lf 1400971) (lf 1400971)) (node (lf 100617059360931) (lf 8634040080386325397528) (lf 100617059360931) (lf 100617059360931)) (node (lf 1035945575865442498) (lf 8486466144289054965814) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 128108608643271) (lf 7453178237092054122508) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1466515) (lf 1080949681804935196) (lf 1466515) (lf 1466515)) (node (lf 24741897609229) (lf 963856090218020892) (lf 24741897609229) (lf 24741897609229)) (node (lf 132506252353741) (lf 139652204838996) (lf 132506252353741) (lf 132506252353741)) (node (lf 1144046262452601006) (lf 6494019610548032061466) (lf 1144046262452601006) (lf 1144046262452601006))) (node (node (lf 119307817394313) (lf 15033524320) (lf 119307817394313) (lf 119307817394313)) (node (lf 12550856883) (lf 8412724196293774934056) (lf 12550856883) (lf 12550856883)) (node (lf 48934106603545) (lf 9371972926716181774420) (lf 48934106603545) (lf 48934106603545)) (node (lf 17114783935) (lf 7231979454286396899370) (lf 17114783935) (lf 17114783935))) (node (node (lf 88521223381137) (lf 7822176175558769311768) (lf 88521223381137) (lf 88521223381137)) (node (lf 8523341879) (lf 837768494790950964) (lf 8523341879) (lf 8523341879)) (node (lf 9371954918371161129118) (lf 999892583617118250) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3473717))))) (node (node (node (node (node (lf 548869) (lf 3506491) (lf 548869) (lf 548869)) (node (lf 1008894837821505688) (lf 8486258962213521129496) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 140200551866527) (lf 119858847760436) (lf 140200551866527) (lf 140200551866527)) (node (lf 53332690018337) (lf 5682227753418909384712) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 81000833945388945089052676) (lf 3285391) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1035927981531660455) (lf 8855419023669752184856) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 99740291233317385788735498) (lf 981884782378696758) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 135805324288199) (lf 6493974566855176880140) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 15944596496403) (lf 837761898996252712) (lf 15944596496403) (lf 15944596496403)) (node (lf 1351106279510409228) (lf 1026906485001322524) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1008921229322190992) (lf 128657222615126) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 202317723664464) (lf 8191147086930162090010) (lf 202317723664464) (lf 202317723664464))) (node (node (lf 50031738724379) (lf 15704612970) (lf 50031738724379) (lf 50031738724379)) (node (lf 1482805) (lf 1026913082071089192) (lf 1482805) (lf 1482805)) (node (lf 53332287332377) (lf 1080980466855444564) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195139) (lf 8191327239711350259754) (lf 3195139) (lf 3195139)))) (node (node (node (lf 873787397950750852) (lf 3195211) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 12013854883) (lf 8043591147639215128600) (lf 12013854883) (lf 12013854883)) (node (lf 5033730115) (lf 9371900851529957670964) (lf 5033730115) (lf 5033730115)) (node (lf 1859683) (lf 6125039683181291503624) (lf 1859683) (lf 1859683))) (node (node (lf 647215) (lf 3473785) (lf 647215) (lf 647215)) (node (lf 2751766537) (lf 6346436651858344083484) (lf 2751766537) (lf 2751766537)) (node (lf 1679437) (lf 123157785346106) (lf 1679437) (lf 1679437)) (node (lf 66528037642341) (lf 8560081960708442816524) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 117108525703317) (lf 963864887586111532) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228243499) (lf 98967321215016) (lf 4228243499) (lf 4228243499)) (node (lf 14430134419) (lf 139653010145376) (lf 14430134419) (lf 14430134419)) (node (lf 811059) (lf 7453250305681208459296) (lf 811059) (lf 811059))) (node (node (lf 1286173) (lf 981901276328181844) (lf 1286173) (lf 1286173)) (node (lf 12819292327) (lf 117659287601196) (lf 12819292327) (lf 12819292327)) (node (lf 50033349713947) (lf 9371981935014948159574) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260685) (lf 8191327250706466537534) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11074117765) (lf 3424599) (lf 11074117765) (lf 11074117765)) (node (lf 125905692565667) (lf 8486340027006813945880) (lf 125905692565667) (lf 125905692565667)) (node (lf 55531042086981) (lf 8486529193584326639668) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876069) (lf 7969786148149640167432) (lf 1876069) (lf 1876069))) (node (node (lf 3288473613) (lf 3506559) (lf 3288473613) (lf 3288473613)) (node (lf 128104447385737) (lf 8412526031313100505116) (lf 128104447385737) (lf 128104447385737)) (node (lf 112713499443340) (lf 981886981401952314) (lf 112713499443340) (lf 112713499443340)) (node (lf 58830516477995) (lf 7453205263087864905748) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 12282224793) (lf 1053941278180196404) (lf 12282224793) (lf 12282224793)) (node (lf 62125695672361) (lf 116559507521576) (lf 62125695672361) (lf 62125695672361)) (node (lf 972894631594852500) (lf 954875279242330188) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8121147495) (lf 8560262115688654241824) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214846491) (lf 1026943869671735392) (lf 2214846491) (lf 2214846491)) (node (lf 991273) (lf 8265123224305089069100) (lf 991273) (lf 991273)) (node (lf 69825498701915) (lf 1053962167626055770) (lf 69825498701915) (lf 69825498701915)) (lf 3391773))) (node (node (node (lf 756688309946753156) (lf 3514795) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 1368103) (lf 9371864807339775852568) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 119858981978166) (lf 1630279) (lf 1630279)) (node (lf 127558718357668) (lf 7231790286609372577804) (lf 127558718357668) (lf 127558718357668))) (node (node (lf 14027071633) (lf 819740903416971292) (lf 14027071633) (lf 14027071633)) (node (lf 129205167038635) (lf 139648446742556) (lf 129205167038635) (lf 129205167038635)) (node (lf 14966972615) (lf 128656551526476) (lf 14966972615) (lf 14966972615)) (node (lf 17114734767) (lf 8191327227616722354196) (lf 17114734767) (lf 17114734767))) (node (node (lf 48930482233353) (lf 1035930178205564986) (lf 48930482233353) (lf 48930482233353)) (node (lf 1080961229026295952) (lf 954855488033030184) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14564384967) (lf 9371909876321398472788) (lf 14564384967) (lf 14564384967)) (node (lf 66528440295513) (lf 8191246171619522560036) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1318945) (lf 6641530511643681980440) (lf 1318945) (lf 1318945)) (node (lf 855786745484361882) (lf 7822239241346715402292) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 140202833862863) (lf 1144040757646000230) (lf 140202833862863) (lf 140202833862863)) (lf 3162411)))) (node (node (node (node (lf 548899) (lf 3408193) (lf 548899) (lf 548899)) (node (lf 1335331) (lf 9371702677753190219800) (lf 1335331) (lf 1335331)) (node (lf 1144019321196298414) (lf 128654940913716) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1585320401457315872) (lf 6272523563778688778248) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 112711552868493) (lf 3457393) (lf 112711552868493) (lf 112711552868493)) (node (lf 2751782949) (lf 8486511163792654336024) (lf 2751782949) (lf 2751782949)) (node (lf 120410282221763) (lf 9371972910223507357750) (lf 120410282221763) (lf 120410282221763)) (node (lf 127008828350631) (lf 7010501415318493364236) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 29139004497941) (lf 1026913083346157608) (lf 29139004497941) (lf 29139004497941)) (node (lf 11611234469) (lf 1080949680529866780) (lf 11611234469) (lf 11611234469)) (node (lf 1728595) (lf 123159932829786) (lf 1728595) (lf 1728595)) (node (lf 16175145169) (lf 8560172040397571784730) (lf 16175145169) (lf 16175145169))) (node (node (lf 87421711769747) (lf 1138808) (lf 87421711769747) (lf 87421711769747)) (node (lf 11363716796102272647188) (lf 1053934679835361320) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12691900407449987498008) (lf 981902374564741206) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3326211) (lf 8560145030894435418160) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483101701) (lf 3490125) (lf 2483101701) (lf 2483101701)) (node (lf 8338730055520019054755) (lf 8633886957998994522136) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624713411) (lf 8855401024664405458996) (lf 13624713411) (lf 13624713411)) (node (lf 6913024067) (lf 6125057697579801018376) (lf 6913024067) (lf 6913024067))) (node (node (lf 1433745) (lf 3375485) (lf 1433745) (lf 1433745)) (node (lf 7046832169) (lf 8264898035527627112476) (lf 7046832169) (lf 7046832169)) (node (lf 44535388872717) (lf 131953878499386) (lf 44535388872717) (lf 44535388872717)) (node (lf 13282160193960349040680) (lf 8560172032700990390284) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 117108525670533) (lf 1035922481624170540) (lf 117108525670533) (lf 117108525670533)) (node (lf 12819243183) (lf 8633886966795087544360) (lf 12819243183) (lf 12819243183)) (node (lf 1744981) (lf 15301804132) (lf 1744981) (lf 1744981)) (node (lf 2023635) (lf 8560081971703559094304) (lf 2023635) (lf 2023635))) (node (node (lf 18143888187405) (lf 116557561659476) (lf 18143888187405) (lf 18143888187405)) (node (lf 1107989974220161190) (lf 128654404042796) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1558295504352788506) (lf 9372026971011221946454) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244303) (lf 8560262135479863541828) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221798021) (lf 3391835) (lf 13221798021) (lf 13221798021)) (node (lf 99517145063557) (lf 116558433779736) (lf 99517145063557) (lf 99517145063557)) (node (lf 125907840311491) (lf 1053941276905127988) (lf 125907840311491) (lf 125907840311491)) (node (lf 13134604255219359170596) (lf 7969849198544423469064) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 5435957257) (lf 810731505138958360) (lf 5435957257) (lf 5435957257)) (node (lf 8560081976655523119240) (lf 100066027552796) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 5436465223) (lf 9371972912422530613306) (lf 5436465223) (lf 5436465223)) (node (lf 15772442827) (lf 6494001592850987663380) (lf 15772442827) (lf 15772442827))) (node (node (lf 14429905043) (lf 12214951990) (lf 14429905043) (lf 14429905043)) (node (lf 91882494582086001678942224) (lf 125355600674856) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 48934106587207) (lf 1008918474770874444) (lf 48934106587207) (lf 48934106587207)) (node (lf 8523800663) (lf 7010528450110397169700) (lf 8523800663) (lf 8523800663))) (node (node (lf 6375596059) (lf 1053967666459263076) (lf 6375596059) (lf 6375596059)) (node (lf 34638576115755) (lf 8634085127377715462188) (lf 34638576115755) (lf 34638576115755)) (node (lf 69825364418639) (lf 1026943868396666976) (lf 69825364418639) (lf 69825364418639)) (lf 3522845))) (node (node (node (lf 92369178460297) (lf 3457381) (lf 92369178460297) (lf 92369178460297)) (node (lf 88859811120685952419553286) (lf 8486457120597125791768) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12027736550504854511622) (lf 128655075131446) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 57731273252903) (lf 7969660049559096819724) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1812111379) (lf 954848892238331932) (lf 1812111379) (lf 1812111379)) (node (lf 8633859947400709554314) (lf 8412670146501176623132) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 62128917192781) (lf 119860995244116) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114685647) (lf 6272613645666841002010) (lf 17114685647) (lf 17114685647))) (node (node (lf 14563877013) (lf 1144016569262653498) (lf 14563877013) (lf 14563877013)) (node (lf 3959857203) (lf 8412679160297501147176) (lf 3959857203) (lf 3959857203)) (node (lf 14967038151) (lf 8486511196778003169364) (lf 14967038151) (lf 14967038151)) (node (lf 3113076) (lf 7969786164642314584102) (lf 3113076) (lf 3113076))) (node (node (lf 53328528777241) (lf 8486204919017992585240) (lf 53328528777241) (lf 53328528777241)) (node (lf 1482925) (lf 8412535051706494795828) (lf 1482925) (lf 1482925)) (node (lf 122610245099679) (lf 720652914045222924) (lf 122610245099679) (lf 122610245099679)) (lf 3309867)))) (node (node (node (node (lf 1335429) (lf 3195205) (lf 1335429) (lf 1335429)) (node (lf 2886000675) (lf 7895981166252251250712) (lf 2886000675) (lf 2886000675)) (node (lf 9371806279240076607646) (lf 8486421107193269551156) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 123710025179297) (lf 8559919828922833928200) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 6346382602072256233604) (lf 3473779) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26940786663433) (lf 8486529178191163850776) (lf 26940786663433) (lf 26940786663433)) (node (lf 129206509461699) (lf 8855491097756464660534) (lf 129206509461699) (lf 129206509461699)) (node (lf 9076843046387410583718) (lf 8560036924712169029644) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 46732801187861) (lf 92367030124551) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879686285) (lf 94569274638376) (lf 11879686285) (lf 11879686285)) (node (lf 5839151171) (lf 131956025983066) (lf 5839151171) (lf 5839151171)) (node (lf 132506722107568) (lf 8560226083593100328986) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 120407194820755) (lf 981896878281670732) (lf 120407194820755) (lf 120407194820755)) (node (lf 99517749035156) (lf 810742498980167724) (lf 99517749035156) (lf 99517749035156)) (node (lf 123709622493337) (lf 1008923972329013334) (lf 123709622493337) (lf 123709622493337)) (node (lf 3211529) (lf 8191264192615101841456) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630618117) (lf 3342673) (lf 4630618117) (lf 4630618117)) (node (lf 55528894341157) (lf 100065759117336) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161600707) (lf 8412697181293080428596) (lf 14161600707) (lf 14161600707)) (node (lf 15369789635) (lf 8191093033839028895752) (lf 15369789635) (lf 15369789635))) (node (node (lf 1695883) (lf 3473789) (lf 1695883) (lf 1695883)) (node (lf 97318121824421) (lf 8264916049926136627228) (lf 97318121824421) (lf 97318121824421)) (node (lf 1495239061920055308) (lf 7896161328929044070458) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 132506789404841) (lf 6272586620770541846548) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7822122132367603810436) (lf 1144008872681259052) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1433771) (lf 8412535045109425029160) (lf 1433771) (lf 1433771)) (node (lf 12544308436063486623764) (lf 15436021862) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1728691) (lf 8191210140623480274976) (lf 1728691) (lf 1728691))) (node (node (lf 1279039888305586188) (lf 1035945571368353878) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 450585) (lf 7896161321232462676012) (lf 450585) (lf 450585)) (node (lf 120410684874907) (lf 8855446081551400173658) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522835) (lf 8560289163674697580624) (lf 3522835) (lf 3522835)))) (node (node (node (lf 581639) (lf 3539291) (lf 581639) (lf 581639)) (node (lf 125905692565637) (lf 125354526933016) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907840311429) (lf 7822257256844736544822) (lf 125907840311429) (lf 125907840311429)) (node (lf 128108474425541) (lf 8560262102494514708488) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 9731940489) (lf 954846693215076376) (lf 9731940489) (lf 9731940489)) (node (lf 1400875) (lf 837755300651417628) (lf 1400875) (lf 1400875)) (node (lf 6375989319) (lf 1080966173204283450) (lf 6375989319) (lf 6375989319)) (node (lf 16175161575) (lf 8560081965106489327636) (lf 16175161575) (lf 16175161575))) (node (node (lf 117659959230610) (lf 1053942377691824182) (lf 117659959230610) (lf 117659959230610)) (node (lf 97318390276241) (lf 11275272232) (lf 97318390276241) (lf 97318390276241)) (node (lf 103367511432038939215151174) (lf 1053954471044661324) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986667575) (lf 7010555471708161441828) (lf 7986667575) (lf 7986667575))) (node (node (lf 12819112095) (lf 126453166309478) (lf 12819112095) (lf 12819112095)) (node (lf 1414164371814629418) (lf 8855473077860397006892) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 105785658223678075989245982) (lf 1144037459111116896) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3227941))) (node (node (node (lf 614411) (lf 3408231) (lf 614411) (lf 614411)) (node (lf 127004935774371) (lf 9371900836136794882072) (lf 127004935774371) (lf 127004935774371)) (node (lf 126457663250626) (lf 8855355989767643299894) (lf 126457663250626) (lf 126457663250626)) (node (lf 13208400238713586335782) (lf 6125012663782550487052) (lf 13208400238713586335782) (lf 13208400238713586335782))) (node (node (lf 12013707411) (lf 1026906486276390940) (lf 12013707411) (lf 12013707411)) (node (lf 1417261) (lf 8265105201110486532124) (lf 1417261) (lf 1417261)) (node (lf 123709085573325) (lf 128657088397396) (lf 123709085573325) (lf 123709085573325)) (node (lf 1144046262452797646) (lf 7969714100451206758426) (lf 1144046262452797646) (lf 1144046262452797646))) (node (node (lf 88520954912905) (lf 14228217940) (lf 88520954912905) (lf 88520954912905)) (node (lf 12282405043) (lf 9371909852132142661672) (lf 12282405043) (lf 12282405043)) (node (lf 1777753) (lf 8486529211176512684116) (lf 1777753) (lf 1777753)) (node (lf 1720444884563509310) (lf 7969786166841337839658) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 88521357631641) (lf 6862945483724127797272) (lf 88521357631641) (lf 88521357631641)) (node (lf 1564735) (lf 9371765743541136310324) (lf 1564735) (lf 1564735)) (node (lf 9371954918371161194702) (lf 855771897982861344) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3178801)))) (node (node (node (node (lf 1597579) (lf 3260743) (lf 1597579) (lf 1597579)) (node (lf 11476967587) (lf 6862999526919656341528) (lf 11476967587) (lf 11476967587)) (node (lf 401441) (lf 8412670159695316156468) (lf 401441) (lf 401441)) (node (lf 123709958062240) (lf 6493920521460625080328) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 7527046286980775231620) (lf 3375481) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 57727112241161) (lf 9371981900930087698456) (lf 57727112241161) (lf 57727112241161)) (node (lf 8634004080183119200394) (lf 112162668904506) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 57731273498665) (lf 7969759128750899150860) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 99516071190675) (lf 810742500255236140) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288719403) (lf 8486276985408123666472) (lf 3288719403) (lf 3288719403)) (node (lf 14295916739) (lf 126458870415456) (lf 14295916739) (lf 14295916739)) (node (lf 974947) (lf 7969732118148251156512) (lf 974947) (lf 974947))) (node (node (lf 8043492070650799079562) (lf 1080976070084001868) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 34638307680295) (lf 8412553061706957799468) (lf 34638307680295) (lf 34638307680295)) (node (lf 123159866687640) (lf 1026938370838528086) (lf 123159866687640) (lf 123159866687640)) (node (lf 3326217) (lf 8560172060188781084734) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10000343173) (lf 3490133) (lf 10000343173) (lf 10000343173)) (node (lf 88255274414891845003001860) (lf 102264782405656) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8338874188302428700867) (lf 9371927873127721943092) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007331) (lf 8191102041038283653128) (lf 15504007331) (lf 15504007331))) (node (node (lf 927837191354318986) (lf 3383707) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 128104984289447) (lf 98966515908636) (lf 128104984289447) (lf 128104984289447)) (node (lf 114912724033677) (lf 8265105217603160948794) (lf 114912724033677) (lf 114912724033677)) (node (lf 128108541542568) (lf 6125039689778361270292) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 7822230220957885309060) (lf 954862086377865268) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1450033) (lf 7896044225443127574568) (lf 1450033) (lf 1450033)) (node (lf 117112149942421) (lf 139653681234026) (lf 117112149942421) (lf 117112149942421)) (node (lf 958549) (lf 7969885240535582031904) (lf 958549) (lf 958549))) (node (node (lf 10537361549) (lf 1008926172627337306) (lf 10537361549) (lf 10537361549)) (node (lf 991285) (lf 8486466138791496826924) (lf 991285) (lf 991285)) (node (lf 120410617757850) (lf 8634112174264247173210) (lf 120410617757850) (lf 120410617757850)) (lf 3195163))) (node (node (node (lf 9740061028098481635332) (lf 3375457) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8412490009117514285188) (lf 10201530392) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026932878448541828) (lf 837769594302578742) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 127558718603460) (lf 6124985642184786214924) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 10805715081) (lf 83572212826136) (lf 10805715081) (lf 10805715081)) (node (lf 90068884532267569981440010) (lf 125354795368476) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1712335) (lf 119860458373196) (lf 1712335) (lf 1712335)) (node (lf 17114734823) (lf 7674755343157132083220) (lf 17114734823) (lf 17114734823))) (node (node (lf 18143619751945) (lf 918836587893719098) (lf 18143619751945) (lf 18143619751945)) (node (lf 797232803100295312) (lf 7896161319033439420456) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14564384979) (lf 8486466160781729382484) (lf 14564384979) (lf 14564384979)) (node (lf 16577781975) (lf 7231979450987862016036) (lf 16577781975) (lf 16577781975))) (node (node (lf 14966579355) (lf 1144042957541720170) (lf 14966579355) (lf 14966579355)) (node (lf 12819325099) (lf 1144008871808794668) (lf 12819325099) (lf 12819325099)) (node (lf 123710025195679) (lf 1053967665184194660) (lf 123710025195679) (lf 123710025195679)) (lf 3227943))) (node (node (node (lf 1663115) (lf 3359083) (lf 1663115) (lf 1663115)) (node (lf 127005875298467) (lf 8855401009271242670104) (lf 127005875298467) (lf 127005875298467)) (node (lf 1663051) (lf 8855401025763917086774) (lf 1663051) (lf 1663051)) (node (lf 128108608643239) (lf 7969687071156861091852) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1728659) (lf 85771236081692) (lf 1728659) (lf 1728659)) (node (lf 26941055082509) (lf 1008892086491807772) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085556881) (lf 119861129461846) (lf 123709085556881) (lf 123709085556881)) (node (lf 1144046262184165550) (lf 7010528444612839030810) (lf 1144046262184165550) (lf 1144046262184165550))) (node (node (lf 972865490711117960) (lf 15301640199) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12282388643) (lf 8634085125178692206632) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769431) (lf 8855473099850629562452) (lf 66526963769431) (lf 66526963769431)) (node (lf 17114587327) (lf 7453340383171314171946) (lf 17114587327) (lf 17114587327))) (node (node (lf 123705863938201) (lf 7895963151853741735960) (lf 123705863938201) (lf 123705863938201)) (node (lf 69823216705591) (lf 9371783757939645825076) (lf 69823216705591) (lf 69823216705591)) (node (lf 9371954918370892693662) (lf 936845487368699952) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3522869))))))
set_option maxRecDepth 524288 in
private def p40648 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbb603e82ec85df01f417742f180fa0bc27ebc07d1fad0bce03e82f2813301e404c409780f2025a04ec0790139067e03d819e833b01ec0ce41a380f6068a804c435201144160718ff4a207010c42c5101867a426a87fc7551fb541d60ea816b20e943f632080268fe722443f950fb81b2081287cc1d502e2054a763cec7035606a47354ec79d1606b476347c180ea07341e987c1031543de0b887b0a1eb076430047c18f820b7a85dc5fd0bfe1fb629185be8f831fb43e047e1a1761f82415c80d1055405e02090168f7b22ac3de478b80221e2c3f050f380f6077c87250f181ea009a7fbc0411fed43be0ea80bea1db087412f47e98fd20b7a7ecc07d1fb143ae0218fe8a1d30cdc38045a78b4e3f6a3d8c0df00d102a63d880a8a1cf03a426d80bea1cb03a43d0c4dd017d02263d08088a1c70b2403550e18aaa437e2a98fdaa1bb20643ca5061864a418286dc0e921b1209e4568826a1b301f419580be894301fc25047ab80a602a43d588ab0f2a01740029064903b0d6c05f47af81521eac3d788ab113a1e5440e805b000e11a2252c07f0949435e19680bea1ab137430050d3899a014c214846aa1a343440544831906213ca835d06b015143463d7879900b91ed63da80a8a19f1e6441a50cd8f5602a2832d06504d5432e0298291005e0162864c0530062016a863c60909e9431638183669017221c40547ad8e2a0d8a3c3c01101521eb43c347ef90ba1fba861c1e1075d43061988700a17f078c2b281549047203441150bd8e220d9a85dc85d0f851e863d080a8a0ef0f4c054907703151ee60168053019606a402d87b9023542de02980c3216d42e6056835ea16f021402d90b58f321e9216dc3d305b542ce28a85c50b5542c61978412a15f01d416d50859182200e45988028fdb221c3f647a98fde21743d4431580f2036c18a90848f1721743c550ad865a0a0a855c76f114222cc4585083815a420a3c9c793107d416e196905aa1532304427c8b3109d228e45288a28f671ecc05448499092219c463483b916620ea853c279075d429613d83aea1471d3c2e48776882f077420b50a186e20ffc1ec505d81b2417245ec8bf117a411a3dcc7b9115a1e5a84fc17100d942765e685cb1785426e26f80bea13313ac2fe5097807e01b23c6c0d70f191fa605487ad0fd11f9e45587e68fbf22743ef4799913a1e62400c8bf10011e8e45687a28fef1fdc1a74fdb8e561dbc7ed8892a12b42443bb50938e76411c848c76f1fb622f2847cfc910d141c6395907110d142160238096a0ff22b43f447db80aa42123d0c7ab11561e823c6c079007a025a3c2c7db0fc21e143c68795104241fa846c7af015141fe83f805ca117227440e50898fc22174410508789c61802842c21704d51a1e01f86869feb01047fa5083807e019a840c07f09b202fa3fcc78d0ff141fe003846aa0bb01e40e0905ca0bf0164054905f0f2941f644387c0a0e741cc3ed507b91561f6a3dfc8ad0f7d20664558818a0f302a483bc7bf0f5b22b43d6506ba0d61eca0d0c07b034141d60798152a0e722ac3ca5071917e224a831c07d20c541be0d588e2a00f01fc803506d871a00e411d506b84d241a63c687e0a0cf2304440c8b3110141963f080a90f1a1eca831c33505e109961e48b2084bb097400b8264834b01ec0d25061842e09a20d2c0fb03491fde05487f720bf22ac3d5505d808a025a82dc21d0505416619c9057843a0a1282ac8c5111f1c243c8c791111d3f2e3a287751f961db2829c019004a096a7f5c0431fd5414627684c0a09f01ec0d2441189ce1872207c4110172103a826c71709be1c02113c22704521ce23c9c7931151412e04684c8a093061c0d850478e8a1dda822c4930989410e0f28413017a17fa81dc76f0c2240ec45850418442009a431c60f0e7e1444431883d0a6d40fe3a88776a07b183441d903b9166218281cc51b0b2640de0938544912b225439547c98f9220f6452883c909b213445f87c4a06b21544338806a06722fc4265031909a22fc44f502f81ca0d7a421c8bf108540b681587388ff722943fd502b8042008c3225029845a0cdc1775027866a0bb2812c33305dd408e22984c0a043124c260501f8ee61c1c286c8bd117e2222282c5050162143280ec0150046117280dc07d043e0cd41775019843e0c3c176501781c20b0c033501580fe138421a84a4a02705ac808c0f302691a1e06f817700d119f623b867d0d0e1ce2807c0b7004d403639e865520171dbc43688a51169088611082230e7140262708474a00f138c252500581be07540b88204a0071c5c198900189d602fa7ffc0f90a593ff62e3861090b3037c0be8068841b22ac42c4207841a02b41034ffb8c3213742854ff9817208227fbc0e1058601aa7fac2c700d53fce07283649fe3206445588309fdf09443334fe780fe10bc7f34fed89b617ee21684768bef17ec05d85f69fd7038c0354fe981c601a27f3c4b909b212727f2c4db08e93f8e12c8249004d3f862408fdf8b523f763b7884d1fb722fc4574fd9866e0bc27ebc22505d93f56450886b916621aa7e9c3011fa31dbc3f98891116d3f3e24085ae9f9b1a547e04fcb913e3f2645f88bc9f8f147c29080269f8b0d2c3864fc386e20fe41eb4fc1844a0ccc1444fbf8b8a14542d44fbd98ca15fc6344fbb86960c023b6c73b0ed9) (ReplayFast.packedGroup 6 0x489e314864ea44b14442bc8536a44719dc41b88689187144446152218b92487e851921d8c1e486e43288c6918715e48518537107a230a90cc5230b7504fe07a819c827304fc00a81388f8f1f1c43052178ede20241ed52158a3a150a909c3372031484621a847688cb1934436888288b7116c00c8464a41f22643c8870ca41b037404d520b809212f4904c42f08b9481e3968660a40b1cd433252038a3a1512900c83b10d619343928534a3ff14742a451fd87f60f6a8fdc73b10cd47e628e84530a9147de1288396a3eb146c2a351f39fa20c128f8c89910fa1b328f7c7330cc2197c027843108b947b628d8544a3d70ddc1cb51e990ea1fc28f3c4930b7d47962298664a3c713f431251e18b8616ea8efc5770c39477629b91db907e22c28ecc4930b71475e3e688b0a3ab06542dd51d38c72009a8e8c7cf03692146428883d0a6d473e19a84129067205c419412f825e15228e6c6390c6e009a8e5c4ed0c19207628e85b886a70d4c40e51c9840218828e3c6e70dca02fc10091c58a0618828e1c6e7017d080610081f9017d47060f38620a37f0d2c18151bd867a1bea8ddc117036946e622084c0a36f21f444c51b590021f128d9c6b9236318d433051af91360dbc40083dca35b42ac3b651ab9146220a8d4c1f10365469e26e8503017d469627286fa882f0cd41f28416a3470154410908b20d24234004826aa34301e406c80bea33f005412d519d8cee21ec3db519b80920262200c3d30801466625084a5085e13228a7c0e7229d465e214919588d6437686e805ca327076407387a0a32300c406682b100b9463e018846b231b437402d518b807a02628c4c3310e26137c37d518781f643e28c2c5eb2307148c2dc518183b603ec0ce47ad858a1eb23d1c35f06ca1c4416841f5810a1e8c0fa517f81c2010c871517d8a4617642dc517b82a6056c2b2817ea2f303d40e981b9033945de0ce81a1020616e2835c07300aa0ca40e6906aa1fb190c87e46918d161a4439c51758c8a1ce28b9c32f06c945c62f1861c887303941024437887210dc39c516f904611a283bc075064e41da8b6c3f1026d1fa603a832707a61fa28b5c8b908b945a628d8542a2cf400c30e50cb8422432c8398268a2cb13a423b47bb8f7609b28b1d12b07b142de19290b6a2c3078405f515fa0f645428aec75b0bc61e02043c02b095e016c85a8086a2b7078c0a95159802601aa8abc6350cbd45561f9835ea2a70cc41af5151873a41828a7c619041140060f29000a29b1bfc37e914b8c761b528a4c0e100d1451e2128468a28b1b6c05f5101809e11723e8c1e122011e8e3d187d0a287010403551418f2a017289fc8b908c144f600a8068a27744ac1eb513984d6003c235512189d6448289bc42d08e944d61d5913387461ce2800c33d200144c62739130a11318d436a47bba11211ba08dc08502361eec3d251318ade11ea890c77f224144be1b783d6a25b12bc043512b9002226a894c42d08b9449e012845ea24720943da87951046448a892c22104bd448e02e800708d120c64128830a2430cf437f511f8732103288ec6d50c6a190c13150b7842e42da88dc3d51fb542de83d87e704d242dc16f5119a0d21e7403051178442098a88ac4e90bf5444e19e840ca22320443b7510f867a443627480bea2171f7c41a51098386025a883c77f067a1052866d00b0ca5431e06b806aa16f0e64832c3cd081922fe216845e91771e6402e48b9886610c439c47d78072084c1c682dd04761f5c3f548b7a1221dca3e0c1ad0f8122d645888650c1922ce0738506915f20bc45848ad808201a2455c15d00c122960aa8763075d1f0607787c0811301c4044489d80aa419244ac03f00d11e1602b87848f830c9c3e042db80ea0b6a448c4d1218d1ee607787b8910f01c485b405d80a6017202cc05300b1017e029805e80b7014c02d406180a60182328c73d0ca1194e39e8652831701cc0c5426980aa09a216ec07505b90636039818c88db015c236446b80ae11aa042c0710109121603b848488d3015c234447180ae11c2237c05708dd09b602a826c84e30154138426b80aa09aa137c05504dd120e03b8482810f01c4043488589de12c21c7c741071d14ee39f853a8a731cfc29c45378e7e14da16fc07505bd121e03b84868a6b1cfc29a46558e7a1952326c73d0c99193e39e864e90ff229444a4879914a21e2423c8a5108d21b6452886c90cf22cc45747c791661f1a3c4c89d0f111f5e44e87d68f7722743dd4825915643323c1c8ab0f05204e455882481e3204c078481190262042404c81310111ffe40987fe8feb204c3fa47cf90261f3a432c86710c921564338854907f219c41f482f90ce20ba3e6c8670f9921f6448888490f7224443d482d912220b2437c89110dd1e3e45f878e90eb22fc43f4837917e21d2406c80d106d217642e887c8fb321743ec485b910e216a425c8871095205e45688168fab22b43ea476f91761dba458c8b90edd22be458876e913722bc3b74899916e1dba44bc8b50edd1cae44d872a9127226439547b7912e1caa3c7c8930e5503c63db80f080231e3c00847898f1200423c1c7830021418602a9060a05301f4814502580fa4092813c07d204d406603e90189ff7039c7fd449d80fe127204fc079013d026e03c809a893f01fc24f44a380fe128a17ac07d05e9)) (q (ReplayFast.packedGroup 6 0x11da3d3cf2f052e3c922d9c9f1077e279a16dc0bb016205cc105418b885e1272042c5b3209d0036113828280070f4c17d80850316000c00687a8810b1f0c83e87ef0f4e0b6c002808497af16940c647a9863e1ea257dc52515df10f439c4a8782d60552138c32504e1298e026845e9473122c8c249b9878a0ef45984959837a04fa04ac095195e26e439d874b0e8e45742f18405067a25642038c910de602fc5318c7709fe18841018a3894c7325c38f8afb113621d457740958e8e34d404a86e91a7502561e689b922ba0cf42f1874b012a10340eb861f0b2a28e61e48a38812b26e48ae840b0e461cec1fb913b1982178c3a38a630162137c37984e50c4218745eb8dc10b2a2bec1028d53012a1312531c9890e8626e48ae85e3067a3304362840b0df635246d18a8714c61872543c9b922ba0cf405f85e301ce187c531c73b137216541e48a8715f6298a6d1cda309fe02fa6d1c6211b1b46842624d49894a18f42929132998326e48ae83f70bc61c8c39d92190302458a64bcc910dd2325a63fc4e50d9e10f424f468b8bc645742c892b1235a187483a83a30a3615d42a18fed0d161ce24dcc7470e921d2c3a18c7f1b4626e46c685dd0f020fdc20286e9198235246d452f18e461c7c2dd85b9030211fc1ec88050d91352639d87230e3e1dbc44d880910ea0f643648bc1830211fc2de49b98e8e1d246d1874b18fe1c8c38f873b1782102420584051372330257dc71f25e126e64dc86f30dd202fc6d48afb1a924bc624092d391324a6e43e86c8985f201c42a85aa97831d2438f87210e861c8c3a38da313721cec3c085c30bd2179c37a86e9017e2f0466083e9077e30ba429c87d10a52f066d48fe11a922bee27f8da90b462bec94d8bc1011e32168cc84c495f713fc2d1818715f602348cc92d295df324464286e922fa325c23f86c893db4bc497989ed02262bba979c10f022e29b2978ca2b158e044460f52ef82aa006c05f52ed850a007405f484d8b5621340d952eb81064b42974c7470ed94b9e28d92e58ec61ce2971c62b0c994b860eb9236a5bf1d143b645338e4a14cc32952dda4264222904c493098d20b6330865f009e482225bc083113220b425b52db8ec615d296cc62b08cb119436452d7804e3f1c2a2812302420812457c5c70b5122164578884a5ab18b436452d389fe023426252d1836e1f2429c52cf8b2e480a966c049013d452e03f807d22952236436888ca597210c2ac52c98c5a3f6a963c73f06e20ffc89d52c58c521cf47ed52c380fe01ec2de52c188521e1a95fc4ef11694af62e185bca57748e430752b99f921dd2449c893256f20fc29a52b58b86424a959c07f00fa1b544e78913128e094433052b18b2247b28e8cead05fa3d8a7abd1d10edd3a8e17e82f91d453a3e74782fb1ead08ce9588233046e243a958c905046a250a957c07f00f213f426252ad8c56193a955c2d91d6d4aa603f807b0bba16f275bc07d1d6e4aa40d581ad1d814aa675b807900fa39840d48e84a54f1a6433052a5890216a293dc5130a6d24fe03f807b24f5235e952893f119e045c46b493f8222043c49f52a59196239408988ee8d9b18ac16c84810d994a863ff8840a4f714742df4ef38a36164c2a24df58b861e0249cd2a11de624e493d801b0166056c05a840d1bea256a951c67b0e7137d647f837100fe01ec6fa880907b2061c3f689c49beb232495189c5030e37d2951c07f00f6148c94485c113c6170c81f4df580f637d43b752a19de649ec1fc895aa53f13b494ec8990f221c1a94dc2d907ba1b2c402c87d10094a664478898a52f226494ac86f0c993ade03c807d00f639e477781af1d6d4a4e43e86caa32f134c8cb52918c661ce2947c62d05b24a368db86caa51742443ba470b91321e44385528980fe01ec29185ed0b813a2603c807b1cf73a2473d527f9db206b47554e89a4fe3b140d68e889de70ee44a74e7b9cf63bca943c50b098926fe03f807b0fd924e649c9286934f269c2c289be92730fc41dc83bf12714a1e1f8895b0762252a3c9c7930a6d4a1603f807909894a0e28991dca503476c29a51ad8bc6187a75cc73b235939ee75c81af1cf549fe0d481ab1cc949f60d68e8ca4f725b41dc894ca4f30ccc1128284a4ef0cb410e82b7050949d643388c124bd44ee16c913a845b08ac1168738a4e7213c430860ea4e301d418f87b2a4df087415d8284a4db48341f98098a4d7185c2ff4f3180aa08443c14f0b9e6206ac7855269a4321292933c07709aa2092932c32903a24232931c291042208ea930c6050ba9497e3a68774a4bb039492dc1d7017d4966072925783b202fa92ac4e908f5494e38a84db0a1149461958309249f087c176524d804648cc7e38136a4934924725829b1ee1492e06f804100cd49261578295055a3902923c6a71a694916350869d1a5922f645e889ea3ab148c8ea52438c56194a920c4ab0952399a8c6d18d08d142a685485aaa47f039c06c8e6ca1bb133c86e846e8f530bec04287a9215d48f62408e7ca4771a5414450cfa19e13ca85ad0b5010948e643288b0a46f01f419a80bea46b013c01352338c7a48c63b0873885bb0c7c10982f905b948be05e80b1050a005c035522d83b603ec0ad45618ac2139c23d521189c248421b4c1dd07ca0cd4206436186d202bc1b0522b8a121882914cfc90ee5) (q (ReplayFast.packedGroup 6 0x1d346ed54318c5650be805864ea5a718ac969542d99aa2c340c38dc6a8571d6c39c542982ea0b2aa13c4d90c394f9635d82cca3574b548d593e4a84b1a9c608542390da490aa10c74f0b964252a0fc4a509b21322a0ec1ef0c254dbe03f8027026a4dbaa0dc3bd153150661df93aaa82f1c843bb50f180fe150c2a2842f21e150561df8ddea8271a9c69e412f88aa04baa08c73b0e7a3122a07d1790c3d40d61dc8c6a87bb40d41ee540d8a021322a05c1dd082550261de8aa4a80f0ef455054058a4a009aa01c53b0a6a0e3429954018cbe199412686c0a7ff1d441fe8774a7fb0ee45f353fb87722faa9fcc1f7017d4fde21e84a4a7eb0f2451753f389da1c1a9f8c83f10e14fb6272833727d94fbe3b083aea7db0bd401284a4a7d716542ba53e98b0a349a9f3c5851a414f9635092e8a7c7161469153e18e661cb42ba53df83b603ec0cf53dd81ce142a9edc3b917d94f663538708a7af37ac7ee8dc6a7ab4efc289858510a14f4e57d84a4a7a3475c0db53cf8c521a6c94b53cda3b614e27eecfdd277d4f2e44093c991161c1a9e3c62d23e14f163a68772a787045c08989f2a78315fc67653bf8a2622ba818c513115e161481892dea77b3ffc39c53bb8a4e1ce26cac5cb1b294ee60278460a76f0eec1df8b8e90bf40cc42f53b58b0a14ea9d9d11108414ec61df8d7aa75f0fec66653ada5be1db43a48c32a43f17242bc83fb03e2487a454c83f11524b7a9d5c3b119194ea61df83b11931231643e88c50ee94e9e62483b917dd4e9622b93a384ae19929d0c87f11054e7e39d873f18494e760e980bea737115c2645399877e374a9cbc46109914e560f88612a7270efc6c2539190ce228496f538f95ca4e363538ae2a7171614697538991421db29c3c73d26f14e160f881b0a7070efc53a538195960ee455e4ec5844a0ccc17a4ec39d861064762537f8b0a15e4685537d989e2fce1dc8bf2a6f71acc3804a1d94620ee450e53798c5647c2935c3bf16193d5e39f81171ead488e19b86fc97ef0ee45fb4b2f878e2cba8bdc585182507d65f183b91825000e1918002818b03140fa507783c645ea791c1cd20ed1fa60e687e89d471a6c911479b819e1e6a3d3cf230f4d3a3e7518e8ea4cb0154932526189a2498286ec0cf21b910061938400912b038c44a455b8e92156a648c32d19212f5e0e78bd693730f244dc5263805e498a923c69d248d44b6064912ca4a703a4929525d865e4972448c1d924d51eb607487ac810f032404347b981a622420afc15f0f71221e0158886a66b013c99a4483899a120a991c17d26454c360ef930ca62b036c98a4a8783aa2a1a345c75b0d154dde34d9226a4770cec91d503f87fa40fa883c1e5220d49b606e926ca29f07648a750e381c2438a042c1df01094c6e33f931aa6170cd498550c7807a431a814c6d120513f5e1998fd6a6eb011c13153738d6e11da9b8c4a1093e14749b7c42f0a914db622f8542832b06542de536b89d64da619b80bea6cf13bc30653658e8222629b1c19526614d861be83aea6bf13b4312518d865a0a1a3d7c7af0002002c8c6510981b244228cad19504d94d7639a8696a6b703343c2535984de41cc02c505b856e416a04ec0dd01394d5e27283370da61bea3c2d1950f094d56108828f04d109c610b8270a6a717b490c5351809604f29a7c3c9077e287a93fc4472485156e2bd85110ab549f693f8f0c9cff39fc93e8ef6a69b1d4c3a4874f1bcd4d2e07480e50c451a8e35186a10d5a2d42351cb570d4634da9a4ca5f0d4229629a3c3bf079228829a2cd2f0d5a2d3a9a1c44716894d066c084471aa94cfe34d86a71a6d4cf669792451a5142d601590b4a67719544468708810b040c042533984220ca4134518b81ae462a99bc03f01e605b409b5335858a0c2432e9333843e097a998c51d0b754cbe0ef813ea65b1ce445c932b8c7e009a994c5851d71120e21384a909054c9e3419164a64b07fc10085e102a940961129024a16b030c85a8058a647037c037532182ca032c02c531f8076192c225515581ca4554102402d805a033402c531d83c2105237cc21d05111bde37b80bd0df1488e3149223244d4c6e3968733057e089c98cc32d05094c5e3ea87dca62b0c34989c049012d4c462be85810b0635ca64bc0e1192d4c3e1b68fdaa473144c29a4613a472184a986c5b5033d4c2e1ef9018a4e342bc3f79270a61314b439c4e7f835e06a473f53078b2e0812982c65f26071ccc2a453018a36152297fc2d91f85432e1f6819e9ca7085c44e47db864a1f6a70ac2912195086e72984ad1c29086610d82190f1d4bf631986609c5338a472052fb8d861b0497cc6330cc94bde314864c9c4b00ac82f4e1b801611c270cc7450ee538261fd90469c0f381c70d8e0503563862703ce071c1206b47124e07835e06a47035195801e00148ca52f58062016c22588170f2d4bce2888534a31f10948c75163851a0a447235133826e0fc409d503d90222322714c28d1c95389e71382991c513c8e14f82b11e45387e76b8e1f053e3b3a6d4d03d0a69368e319869684c309846a4c3ef04bd3306108881b10421f54834885d047e09b41d986b0992f0b240374c91857a019c00b82828f371e6c40f8469000e016a63bc32111391e163c2826a91771ccc39b822e85df0bd41f582ee8f8722ec41a47a9a01e) (ReplayFast.packedGroup 6 0x36d411b87450b0a2f3c4588899293620fc437838b280614cc3248fdaa937371c6da8745265152662239280986f0db461b9489a3be0faca4451df89b2477aa44c62109ca31062528c41233152061e48a32986f0db461b947987d6518aa0cc51325014f5e13d9478986f27b41b6847f27ae506461b546b87163f6aa0cc47f0e7e0efc9699498986f30dc7ee83ed158930de39f92d3186d4f5e9eb83bf07da2c429ebc3ed15994f562c28d0e9fbb1cfc7ee4b33878e2cca4f6c36d07d6518c4f64bcf8e7e2f3c11b88970ff621b441e838f0e4e1ca4a44864ea3bf13f425049ed93da0db41f58c0f022e1cfc23f83bf17b6377c6e394190a26225c9eb8d57107a374c8ef8536979f2f2c9ea8bce9857111c9e649ed87d60db4a31948128d60fac4f681170e7e0db423f8c2b293613f430e8577293a225c43691e91765527639f92831b79526e39f847f113640cc69293bf1a31526639f8dcf1fba36f2615d4811856378aa42c0d9012d52061df89eca8d70db4a32c4e50941517e0888a3298974304a204c41803244224f6c9ed185711fca4049ed8e7e0db423f945f07d6225c44d883d2066518c0d38c371896144c9df85a91882172c27e8c2b0c3a15dc2ca89ed0a6d518ea3884e50949517e25183eb28e2302a648c0e119214ea642e8820a523045ca31924297e3517c4384be78b921dca1b6c36d17e250fc5f34c7d8e5e1e025f3cbf117ce0db25f8c36d17e24a44a27937c97e32fc41f6944f18fa51aa9bdc3bf15a131f69bd944f0dbe11fc08b873f112e226441e887d07621b24392862d0a6e31f42bd8c9297e31b7ca27847f0e7e226443e86c90c5a2fc41dc8c4ca6f71d6c9a983e10f014a46a2793a8a3d308dc8f44bef86ba1c5a5f6c73f10ce228460983b917da2fbc5f8858528cd474e333866108ae474a1b6c36d18060efc67d50c186621c5a7abc6b90e2d2fa68608716896707cc309436d89660fb41b68a2b877e2b92259ca2b06db12cc5f484fd0c4218741b681a709163d5c94881730b394a4690c8595033208127abc0af01ca4dec38b4be9a8ca2fa41b68d25022e0ec47ab857726fe31cc1be92909eaf07c439f876f11621f3c41f81b11eae14daa32c4b317d20db46298c4322f607c40cd8c4f0e7e123c03f847f11324aec43e85c925aa30c462685230c661acca29875f0cbe088422b802697d30efc1b68c15181212cc2478c0f0e7e11fc44c94850e7e225c451819b00fe16140f883b925be4aec34c83c70b9251945f48b2517e2148c3af94530442525e1298026a8cb0df4a4a94652523148c96d876325224842a32d009185a2ca4319876128c952562d0949382921662a2ac0b904094a0639f928086db51541b683ed15c951561df836d145547a631592430c9e110434c84c90e2e020419f86c923d20c1a515c3ed157d0db62598a2b06da4e9e1df8d3c86db0fac2598a2b022e1cfc9d394552926225c3fd8bb3046e0e3c1b68c72a92751549d5549189fa1882a2ac47f2902045c39f848b00fe11fc44b876f113220f43e7887d07764b545c38ddb28aa1adc13d876109fa1c5c9b0925d0c4151566e79225270a51546cf53a789660efc51551df89fa477a515cc0f08fe28ac9d3548f89fa18729d3d481274d52361ae8355017d28ae1be848b08fe5204624847f18961cfc44c887d25aa311c3b0807f145613f430e86210aee4e4434c83c70e2e2cb492e90a4a8e707c48d482fb084128ae39f8c4b189231042c281f125760f242e48a2b029230aaa1fd44f287d2f9ea278be707723092a0cc08328e52b1ea27847f29025062259c4b318460faca4384b3158d49ae023809e958f2ae4612874108fe4b4c6bd4ab9877e300a259c3ed07d612cc563926b07d6521c1f583ed09662b1c1df8ab908fe2bac25a8b0695731cfc23f92d315712b1ea438ac908fe520456344b5888e1cfc458889726f220bc43684b505fa49fa259c3eb290e0fac2598c0f077e11fc5ed8d57010634aca39c73f088e51ca577c43b15dd12ce1f594870965522e44c948590fa4b52259d48507d612ca7abc50f030216ea259c3bf29161cfc458883f105e1dbc3e7811708fe523404194811eae12cc0db818109da079c2dd86210a1e14dc3058dcea91b1cfc23f92d31aa1522e23f948117a9364e2bd85851b2552263b58536a90b0faca429487a8fe51c6012801928e1521623f94811815520e074835ea9031cfc969547f89ca127aa3ec86d24fd51ee2768716a8f31d849b054778ede020c3e781b6a8eb020ca39c8b1105e12d2a38c43d085e199432f86b904b551be22e8664a87b51b4a1e8c24a8db0efc9fe546390e221cc3ff883f28c60e3a9c0d38128d70efca1c54698762322aa33c69d25d1519613d8696a8770efca1d54638e5214e2a30c0dd0131517e41f853aa8af1d84a2b8574a8bb10f4322539389da1872611d39318452fce1df8bf2a8b70ec463c5459a5b6515e0a485a0a8ab060490c54538c661acc330419b8a56066c2dd545184624032a27c4050eba1e02431c5c910c551362bd8d06a3b7476c29d544b888e4bcaa24c37d2465511e2e492baa88b10d4270849ea88731249c38c4ea8831394380543f87620efc63d543d876231eaa1dc3bb170150e61d88ad0a86f0ec46434b3196620ed45fa45ad830216b2a1acc1b17ce30746128c270b8e0ff484954338e8a)))) (q (q (ReplayFast.packedGroup 6 0xedc53a52b9888e33a293fd3f124fd222695c8888a9c711043138652a9c31d3c28a85cb21521ddaa6fc86d26ed487690e8776a0cf53548338778a9bb13bc30954db8882194a81ed03d084153663a788b6a9af0ef454548c5918a535631586caa527226431592928be317c424585bca9a7139457784a4a9a3214c36454cf804a14b2a66c53927e24b8aa3ed47d112d1d5e3ab8fdaa99710dc23e54c98e7a50c2a63c65f009e096aa62c0b10bfd530e05d8506a98314947f144b38e7e161c259542b8a4a50aa828c47f20a11c2e1a5870a8943138c25054bf8a4a1ce2a5ec4d9094152ee23f91b8a9731d1495d94b788364252a5ac34b253152ce81985aa90bb17249e246b190ba1ac2a58c48125a952be3a68d04a95b0d2c38454ab8b0a4aeaa54c86711821de2a53c4e3093d52962919306902b226c7e48e1888971e0c40a844a8cc718cc33154a38a2616aaa50c017004a1172a4fc043059d52763909280a46318cc918549b99ea1a945a354898d72094c33351d58bda4752a2bd45714bd51e62c2858914a92c961dc83c71649519631c82450cc94e6e048939aa8af161c6925443868e0c028bdcc0922f6300aa1fd34718260ef452f4b3987622ce2a1ac3bb141928769df8a1ca83f138c2ff528780f201fc05580b7250d4f062889280a6ff507c9bf93c119f54c46a0f937f27ea29d49888d64a83f33c4692857b1a0132563a2874b0e8e3252a0dc57f1809505631686caa80728c41db8bf4a02b150c80a85489867500c61f85c51865500e2e485c718514ff62cf8542a7eb162c2bf8a509f4b146ca154f3794aa160c6804f339e663e943058f369e67181c3028f329f473cd47d186091f4d4efe1df83b1077a28ea59cc3bb16714ec6a0f84c6a757226c8198fcea74f10bc24f537d870618e439c53798e8a1a8480f536f8aee152a4f6c48113d942963b090a4a6c70efca34530f84fe4c1e34b92b789d211d2431c57910c54a6e11b900ca45310bc25151e98e9a172491451b79a761a9c6954c49808a025a61dc1f10c1d06660cc93a7181d2b1e1aa82ca94c708dc53148afa0164b8a1b6c5c91b3506661b68199158e22ba5e7c7fb0e4e0e3a457cc3b033211fc45783eb28c650449698c48915f066461d88af07d6518c23f944f179e4eaa457c3ed115d4056093859e986f1d8431f8738915f30dc4574fd5808a036c04b48af87d622ba7dfc5cb0b8e365a457c7411876066480a847f28c636f46f18dcf160e171c0f8886711364aec46090330aee40fc4578fbf191a143c96d8d9e9b771d7c2cf4c3b877e1cec0cc847f07d6518c61d4b29878e2ca2690c3b917c531067ea876c958f0fb45634c23824e4c125f9c5771d712b1e1f591df0c42310405d8c2294c7225c3e5c7fb10da0e3c5f9865283671474531419983322b1c0d9819906da14742dd818126c611fc229854908ca04146dd8acb189a0fac3168d2118864e1494d87ca9b770db40d9819907d61d04229846526c611fc6dd948b161136ee229851d0a9234843a081050b76060423f8dbb21e3475c9c24dbb8e8211948db8dba9fbb1ae43334dbba5aa37426dac639048a19820d9c19903660efc1b684530a3a152408293630b761cec0c083eb1a4222c43e68c09270a2afa690c4fd0c42417426444658c661acc32f41b3958e06620cdc1f313e106661b6851d26c6066c2dd819908ca0fac69081b3186f11fc5e7c74125a511961b6936307d614740cd85bb033234840d9874108fe2f542328bcf09fa18742cb941a979f4d8c58387410a3a16ec0c08dcf1162226c0f887cd10ea4e14082810f0a8a2f3c2bb92bb0b92378c36f92d51bb511965838181186e35446da8dce8367060423f9411172e31246dd81b30c5613f431084650c3906ce5658c492822310c44b88b1288607c443687cd036206cc08282fd0a9211049214dbb9596060461b8c19188636d604188b10f9a46a269fc75f0e7111962cb820501ca036438b84c90d3211042324d21877e3482531c543240610bc5314d218e7611fc61dd2d3181530de611849f004a00649b7859721e1308e05884d9183f1884983861c97e711040828548979f2a642c98d9e91071d849964879910621e433b438b8a3a013c025854886db0e2c1b68c228b5b4b54833925e86db16b41b6838b287d0db61b69479179e0db45f991df0b5a307ca328741071611fc44c83eb10de47a45dd4c1f877e16b25f9c38b0b5a0db43a0901508fe0efc6b58d891ae6171c4f688b11136360442a8fc91f7e22bc81f8d650a1e515c63d4bed86fa0f9a5e7c38b276216b61b69489071630942d6944f27f916b61b69479071630741b68c1b184e171c6128745273e11fc60f909526f250d445883f705ae0df442a85ad07cd27b696a906727890e2e1b6947906da0e2c36f944f13da4df439f9415179e379464c8dc70c521d54289930e979f0e2c4f6944f17e527b61b6948913d921c695b88709797144c564c5111b1d27b64f6836d28f12b1e1f5948693db27b4563838a93db0e2ca2786df17d9231e2238ce6871727b461b838b06da477c46385130e7e2b246278b0d0c4207fc458861d154220fc2bb81130a6d2b268ef83bf159218840ff93f4918f30ec1df8dc6871730dc1b683eb28c611fc69f838b118e3f746e948c79a421d149df85c710aa231c3b9438b8e7e2f2c61d8dbb1b8e) (q (ReplayFast.packedGroup 6 0x3aaaffc06505a557f628e8521209d553631c82470cc130ce1df8c32aa8f1cd43969546a8af02ecaa695428277013409d4fbf9f7e515c6dc55fbab4a009aafcc4eb0e0152fe3b194be96634d345985239983a48e461a55f7824e07fc2cb861f038a02142a255f5a27636aaaf9c377246547f616c91fc837b01340de845d086216faaf8c2d9060157be2ec95eb0376187aaf6c6a51a0957ae2ec9218abd3454cae945ad890216b2af3c4510a3e1522a38d471094557963918776a7771d7c9dd55b98b7e01ec0135487ab5656e27a7c665009a521a747ce8f1eea3a6c17f8f4eab9301fcae455c38a2233faa43d5c328dd518ea319471294e3d4e8f794870b713a467488f771d4a0bf47ac4e919d220be417f8e9e9d233a4417d8f52abc70fec1ec55e1aae24b92aefc7ed0b7a577626e85feabb702ac05a835ea94b1cbca524b3983262ce2aecc32b05e14b9629192e4abaf51c424f512d817a44b2aeac32b05d9530e05694c2aba755e4ab955d183b60552ae7d49b0b0a347c3528b4ca17302e485c55cdab160cbc1af5153aaf2454a896c0b106bd00de01b912cab97087c17955c5ab8a56aaa74cd2529d233ea8cfc021233d572621780269db310bc272849c910f3b647b08eab1c9e3e040b182fd110d571e65385851941570e2178664ab7318d4abe8017004a51ba663d39f1766554cae18c3d198e56e46e355c58db651c424e55c39766171c65890950e461d3489d8de4ab0356045cb55c188761272adfc5492562152c39787370a423f1c2cb821d2b7b0ebc0f08154ab771ccc33255b986de44eaadbd4c12b5156d61fe8c72a98355fca605513815a544aad9d5b321294e7e3a0939eaa4f4d34a9355b387f632c2906c4fd241956c61f8959eab5f0ce414249b9aaca26e2a0fd41f0b7d56b619e8700993b33641fc8c9cab5718d436a821f2af956a61bb92e4941f0f1c1e48a0eab4b14ac0c995a52b4f529c2df4ac9aa1e2b22ad2c5b90b76127c0c9900eab47543c5648d6aab4306442dd559faaca2d5c1dd8c12ab3b318c634858518e5566e3528bacaae755cc38b559999f6506468c55978ec255c439c5595966a0ee45ab559387f63152aaec3fb2ab9564669c86a516b14fd643a86ca9e4703bc7914f37a7ea3cda29ac5350a222ca2ac3d5871b11563e1fd8cbcab1b03fc39c558b815e02b4209558987f649d2ac3d3c11b61561667d81052b071cfc8ed558197fa0b646274b95972a0efc5d9557f8ec64eeaabec6d50dba0bb2abdc37906f6009aab8c37f2ae115a62b4855f0e7155e605780b10e0155de2f28620aaeb3584a1d557389be141aab8c381004d51e619d828499e351e4527858b19e155be6198c08aadb3e247d483d31e3555ae2fb85bf032213ac2ff55698ee61de43a683fb19a1551619d828896530efc5944b3396660ebaa2bc5c91b1d50eea2b8cfaa10b0fec3bb908507b52cce19a9544965750ec59541f796660efc1dd8b92831f063c08e81f70389559e3b1852707021ce2091cfc7004e048c2a25565878e558e1df8b26a7d335149f48cfcaac30ec462f52dba5b61d8caafc737075d5026a049481877e5202aaecca50b96328a8d7c741235d556e8bd9559877e55461d88c7298af161462b53ff83fe188a649d3ff2aa21d346495551a7fe55443ba4c95992a1db2aabcc3d0b9630c2aaac41908363cb2a92c3f914951ebe02b87aea86b013422e813b06ee22e24dcd525137250d2a72d4e518f5554e1fe955187f6317aaa7c1910b7d492692482b3055e0a7471d40f781ee03e439c554d816202ec105554b87020eba9fcc1fd27f155260eb841296672ccc6295547875e55160f08412aa87413c0e255418d462d5469a86a51a812cae62183c7165554fe10b87e89b4f0fec92f4b398a5616ea598c7471b4d2c965928b3916612c961df8b24aa7b170c30e553b98f636241fe8d6b1b1253846b255398a52127a53ec3bf172929c6538857b0b1229f2a9bc58314e554d667d8a5f0afa342aa99cd87154615f46d64489898a466424490069ac32e942c48a12976f33dc2c48a5a942f2edc2bd8589142d2ede5db8583142929c66b0858314e154c65d2857b174d5136a268cf6aa5f33bc2bd8cfeaa5b144ca59552b97762f0c2be8a1aa2b7456c2ba4daf8e8a1d246d74a1d87922872a94c4fb0c01549e3a68da4aa4b26e45185523815e02b420a53b7a76e313aa04d40918a5548631586c8915b0b4c45682ccaa3f1aac3538b54aa3b1d144608774aa370efc5f155198e923ae2a8bc44719d554562ca81ff23591d5e3158756a96752cc44d4c818e9e1d4464050a98e9e172c28a90a90ee5544e0588600aa23111c66f550f8a2614546b2550d8d3650c27e7c4ff09ee02fa429c8531f9d542e3a48da0aa1315fc6ae4a638e7a298aa83c7330a3e4c1aa82c3bd1525540e3af8739265718f49954d998af63662a80cc37004d53fe2268548a9fb146c2a494fb809e117c012825ea9f321242ac54f78ebe4cb2a7ac7290b5553c608294f0a8071a7491352cba596227a9dfd3bf280553ce2e192baa9e311042a554ef8486093c01354ed877e30525fbc3bf17ed53ae62983b1193953a64618d0aa9cf14949195469a8d2310a9fdc3bf27f5516ea2d8c18a86f50dc61e54318e7a219c44d9431111621d438482f929a949c618f9270a8fb1cf4a3e54e58772) (ReplayFast.packedGroup 6 0x115cad5920b0972123436e812380fe57240c780bf27f20d74b0040c987e656c435c8db5019258b416d813b037e24fc01381231672177c30a871706ba400a0dfd5b102761ae46da80c92c5a0b6c1f6894b143a502444381bf0c662b220dfc3ed0d7206fc5118a2d2aae30f46268c4f13da3062516c741077a2924ac48a9c94470f249a783bf07f628bc5168a270b5a288a4a5d5f70b2e01e40914887827656c435c8db5019258b416d90390b22224409141bf8c6a5714330413bab621ae406482db2c5a36d409d81bf127e57ea0dfd5b10d72032409d8db52c5a0b6c0df8633110e287456492e72ae2224644888df077a252a448c3c9077e233a443c3ed05e640e456488870aee24e409148878bee2244a758c81110d22465fb8cc71866224420d909295931d8413d9306910f3efcaa98887212922466638c330e764aea06bc0d7013506fead886b9019204ec6da83ed05e606fcae983552a8e589c38048878e8256046fe42db8c6e114432f41bf819256c435c8a1d2072049caf3813b2c5a36d4ae9835d06aa026c3809629016e02ec16d92d6837b05d4168413bab620324b1686b91b6a18d432f866108a204ec49f81bd07da56acae484992bc22ce40a585fe837b0324ad8813b127e1ae431a865f08a21984b168db5143a048c1f68027024e40e4ad58b390326126444885ff038a02b404d413b8d7218d433083ed2b890326ad886b91b6a47bc064846528a618cc8948441203a094c416845d003e04ec1f68385143a07fc99694f7110e16fc0de81bf2c51221e50e81ff110e1c5c37086e30d26140c90680bf05a62b242bb81e30c3d2b2650e81ff081e324c879817b038a0604564953a992751b41df83b928322faa443ca1d06ba0d54161809b209e05bcb0b413b88ba007c80e844107da0e14a7b813b2ad616e209dc5992ab628741f6840f02761b8437193f921e506ee7df8d448277556c50e835d06aa026c37093f92c520414acc93bf17ed0326ad886b923de032444383ed290e324c09d85770376518c7a995ef0b7e170c0c08fb319623514a9390852ad2230440195e306de56027d9d39f077e205460a41bb8d720fb4a438fb307da1ae41ae83550136551c80e961322cd04eead886b9110e0fb46499487019204ec8ed81bb0e2e55e427d9607115906ee1f686b923de36d41aa8fb52a8e06ec80e95c90b7d476e443813b2b621ae41f68c93290e03240ff8fb50e2e3d4c27d86152b5a43ca8c2c36f274143ceaaa8f8b083e3cd27dac3ed0d7236d41ae83550136551cb05901d2b9206f209dcc932b621ae444383ed290e032409d8fb3ac3a1c5cabc84fb0e0202e413c82d3115a050c0b8816d2a8504eead886b90192221c1f68c93067e0d741aa809b2a8e407422e8fb31f6a04ecad886b9110e0fb464980c906ba0d54aa3845d003e407404d961302de583a7dac01f02a202fc0a484fb0bc2502431081e7273e3ed27d9c0c92b621ae444383ed19260d54aa3901d06ba026c7d99185027704ec2ce90f2a30b56c435c888707da324c064835d06aa551c220845d003e407404d960f020a46127d9c3ed273e05247d99408a30b4e7c1df91db1805324e1f6939f2c12546c43388c11925413e49c960c910f56c435c904f110e574a001c0c70005331e9b193da910f221cad886b9198e0d5482783ed23de551c80e8db50192572422e842d230a4e7ca3885b90b865574ab75471a73e51c47df956faa4e56caa38c3bf2ade55728c2d5f928b1331ead886b901920d541ae904f07da47bc6da8cc7230a197c31b94712b4a56e28c2d01d08ba57241c2801f117246143b254e98cce198431b845ca77f546cada94e8943b28749df555d9d62424aa38d5d728e256948074cc7ac12546c6638d24aa370ee4a8d504fab621ae41f69486819356c435c8db50026005412994890092010c026866105a20b5431a832d05120cfc1ae80c907da5844879859d209e525627d945782a202fa827d409273e1c04275862103ce3ecc7daccb110ce0fec40784209f674d3c1fd8f2390ce5472064d5b10d7236d4129948900860b54168832d0512198431a9025088201340248019002a004c8f783ed292a515c0bf93f90e260fb4a4a81a718fe13ac2dc80c89d630efc1fd8bf8910f30541df8d448193459438094590176132c9bf95990826413ca7688872aba3ac47c38fb51f663b9c78c80c900ae3c8ab16c459291158ae4be858b11a558a691681c4aa8f199c32f82b72a8d589e22c84512b6202dcab8962508a2116405b900f0246050c0a7859eac4b18e4122962384ea08bab10c58312f1587e03482d0ac3b55e404d561b875e58660a38412ac2f07fc0e2817f0b2a48b2b0ac6930e714c962e1861ea5b705ec1695167827643ceb09835506ba1ae487981f908264b6c33087350e5a45ac009916704014b6e0fc901d04a60adc22e801f085a055499292daac270d541ae901d2c22117400f960cac17071403d960b0389583e0ff960eac2307fc009804d2c1f07140a3960b209d459e27d9166a1e7189430f90f3038958360ff86250c3e078c8d34a3587f628d2b05c191017e13ec2ed8620ac132fdc6a24ac995924a02b03c2790e01521e31a882d290d44a635c94530c6609ecb018253225158160f28412a8af1c0463f95f90b72515a8c2c5b90b7e46140ef80beac071d8434b560180ca))) (q (ReplayFast.packedGroup 6 0x276c16c896a9c1f383c71882ff1c85170629185c0a9b7143c39294db0a914c0e229930323c959c601185292b6316fcad885b8acdf3104971566d80fa01fc84453a388b24e8ab35c639048e4792b34c73b0d424a62b33c44725c55996108829104d9598e2c48a20a0e341c4326519b897e466ab30c2890595597e3149296acbb0fec849565b83f6179430f5659822e2b92b2bc3bf1809592e281964aacab35bc2c58a6e951f16142c48a8eaca72bcc0898aca952316142c48a90aca3054c0108288ac9f0d5413c82d2ac9b162453c564b840618921ffc75107fe4a2ab24c40b02a9591e21d85b1094959161d781e12b1a4b9c0aa5643880a4f5ab20c51d0a8a4e262df932fa65e16e2900d2012711449e00b9126ac7f011404f563d849a1982b1dc4530a8504ee09d802697ef13ac5fb45f58eb617d43c05639aae2220a7b8c5232b8138a67b88e291c713dc67b8829705223d727b8cf4d05463dc2b1bc053019a0c7c05454f98e9e53e43bb40d78b2e152a01ec03d01ad58d695885912c6701342a152a58a2a4a92afcc4eb2bf158c63889356ac5f13f4260562980fa0cdc7584e77835e06a473b5627a11e2a92b0fcda5153a15f46c0555f8e5e557ab0ec76b16b9585e37b86fb09d61e02b09c33705e9584626d847aac1f583c15782a9053a3d22b07d60f051e0a847b8560f9eba0a547a6560d84f60b32b05c61d01ce187ab00c73f10cd54c635388ae9bb3376472f4ebfaa6224d275ace6f1d7a06ac7644dd99d6a06ac75f43b3982231c41d98d40971758046ec8b8b170a1a845c14b8b8d3a1a9c5c54dd98d4a1aac3568dd8ac031a8c6a04e97852e3a5a02cc02f00b157ee1588060abf30cf437e55ef803e117aaefc22d05d9575e0ee83e522ed574e271818aaba31a14142405985460162ae2c74b0e923192adcc0ad017614229d3c4d9274d5366a6c8d44ab6b06747d1c0151f4556ce1b883d8ab63077c0ce55a583c60562accc65b2a853e8e011845e870b0094011838511713cce7998fa2ab0f43e400a909eab0303ecae8557f807e4042abbc0df041555be270843508f933063378cc108d52c068d1846b152b002c007889c93e727cc58081ed152927ce0f981f113e54c6e98d92770cc955ae21794a6a8db18cca36555d8bba16eaaadc0f302ad509e0f081588bb7176ca1385b897cb0ee41df8be4aaaf17143075547899a13caaa1c04f04c554ee13f825aaa57094497e55278c7a11cc34b48a98a2215ec4548536a9ef1a9c5dcc73d1d721c7ca174a1984a236d47f78661072e10cc026811f004d285e3a38772887b1ccc2dd85bf087a529a50aca171432161450a4a178b1616245dc488d942e54aa383c707111a1932a75c88d27b152e61fb8267075d51c623f84c0a8db1ad43305463893616e2847d25f211e4ddaa20c86710ed504640083d8a7974f2c36453ed809e57228c1c5ed23054a4e39e9292a6b70c849ad53db83a60672868c05321a14c7e03e80790636240a3d0c4a9263d079607181e50f410cce03e8333017d4efe269842908d1488e36992228977037426c84bb0132006424e4df587ee37d29d0c0cd00b942ce0c390b2a6c70dbc1ec532d822e14ea8a0c36f0f1d3cc60178f3122811e4e3c9876ca5af4c0c33251dfa3be466292cc22d05dd1e2e108878b26713a8e3a68ea28f37133c3cd4401839a1002926c6d327d948363a09410950f03cc543520b804a4932660c2a919811e8e19887a2a3b70e7499c51c3808241028b3c73d10cd42162f18620a09f013480e81369f7f07b43e44fb5849a4bf27d9c04d08b93d0e2548f429ea7019405f4eb181ce426a6fec2031865324e35c86609903165c2a24c4f86961082619c6e52385308e3508eb88f93144c08885370f9241225fbc33124b122f62ee8620840322f496f41c3809201340e24123815e02c437e40c987e20fcc06495b10d72048c10084530385080627e90c108ca197c26086352881070ead886b90192048c27e92af0e2e0d74100818f1b6a113c0138bf7038616725fbc6b90e2e0d740ff86210282400a100c61d0c4a07e480141c389fa1c5c1ae90c1255e08042f084e50c42070c2624201840255dc05f4b3980f201fc2634a2f80f601fc2df49ed93da02bc1aa806905a927b6144961f06ba0b3209dd5712afd048ea1f80c92b621ae409184531845048ead880c9031e1ae46da81230cbe1ccc31b813b145e252e013900f110f01ec03f80b321764b0a09dd5b10d72048c32f863707da36d409d80c9031e4ec403c8027110e050c0a296090bee1664207894b198e30cc7588fa6824756c4064818f0d7236d422781230e6627b451795c92b7128be59c81930b7e05140a0848b0bfd27b60918633027627b4516c0b5016e1c024f6c1230cb60324227844107da56c435c89ed23a5221e0a2937e8247032422783ed2b621ae409d812300f601e403f80b3098a577c443937f14470524aad4887816e02d4443814915921c02443c88717ee278a443c88713ba25b44ad89af258e24d2091d5b10d72032422783ed1b6a063c0138123088227b60a2859926fe050c2fb840f13da2fdcac349ed910e252e7df95531f4d221e9cf8cc727f6171ca5c41238a56064c2df920b0972122c860812282770324ad886b90c6a04ec0dfc4530cbd063e22b9488827756c406483ed0d7236d431a865f0cc2) (q (ReplayFast.packedGroup 6 0x264c4ce895f1dde57c47e1823112a247ac08287ed12d22652308c3e9131e1cec43388c111a222643f9807f00f60c0c30892a912de16f42e18e188c231cec44c87f3060e08c418188b10f9a225c41e83e900fe01ec30891eb020a1fb42df81b7123e143c0f88537135118461dc895705b225322e0c98f1d6a23b41f488fd07e20c1419f873b132e23cc0418867113223043f988d113860c0a182ceb507d2263c03f807b0b82244c18288f311d24aa43088900922701fc03d892912424aa449b86118b7a0fec95a430591fa17044768eb507d2263c39d80b5016601fc03d869910ce230446883052552104c2de85c31226020c3088e1912dd184603c807d1d363a6420e86109227257cb2e89a28c2301e403e8e85229e1c5a182c98f0e763ad41f488b10f9a22643f9889b100223b44b08997010618440db810513863f0c1828953046247aa468d66d11a1184675a83e911fa01e403e89131386107c74c45c191d623f44768eb507d202cc055820900f201f449185c11332271c4b1808305b23a6420f8e848b8323f44c7869903e251ec39d886710c201fc03d86110c26170c48f85c1134d244eb36968c91fb23b475a88fd1279242e1f4895c91fb02ac05a83ef06ca59b41f48131131e01e403e869907e2242c4cf88fd12d624cc0418e990ed60f1c20f8e9f122a3a14128817d05a9242e1f8898f00f201f434c86ad0d42244c497834b12ce0b644858e99010623aa485c90b2a56266a4b3c3e912ce54ac483492f87de24bca958902922759b4489952b13a925a639d85110af64772476c8ed12f64a1c03d807f00fa16fc39986d512d123b6476897a93670944a364969816e02d495486fc92930efc49d4947acfe260a4a2c93f12f5250605980ab041124c61df8942923f247c2bd85851365247e4d2857f135123b603d807f0b7a170c2df85230a1e24fc957937f12ee36a44be48e58106045c0db48d59c621ccc51748cf8a2215ec29b4131931e01e403d86992d065a1446789692cda04c447688d5128225244a3967d0d5a1a840e28905128a23943198eb72c7a0b6448f48d582622354b3e897a91ab25a41f788ed079a59b446796852d06263c34c88d491db23b44484131912223b4448968302620f344b4966d119e5a144c7869907de235646c86ad0d4224c446a49c180f201ec0e288e112064aac4e449318c660fbc03c807b038a191c97e92b304a22384955890291ab01e403d81c511f22754955892e82632354b42801b002644cc49d813111d523560828969131e1cec00d8013034e061c09a813707de5a1c45887cd036a24c446a8083119924c6498898e92d3233c49ec98f13061a9c4c449318e7607b445887cd0361237628981110a6d236603c807b038a23f44b58eb691a3263c36c86d72d121d147638774919f233c1f88890919f5a144c788d10792233a468c8d111b223b4498807f00fa01ec1f785bf119a1ccc16c86d511b924c61e4898e91db263c1f4968091b3263cb4188d12cfa3adc1e488ca91a35a0c73f8ebb127a5a341f4898f0e7601fc03d83ef11da226443e88d1174624c4a0e892891a3236446889c091b301f403d899712be23547778e9c91a301e403d808311b2234446e896903da061c73a48d980f201f473e88d891a3020c03f80790d9a120474588d091db23cc47488f711da23ec471862b09023bd616c91f0938301fc03d89c112ca236c77a89ce9cf30b6473c568d87d2263c39d86d90dae5a243a2928b1d8f263c763869d2d170fec4b24ec787f6259a49ecebb1cfe5a14b41898f0036004c09a8943127a1a7436b89449d7739fcb4296830036004cb368ebb026a24f275dd66d1cfe5a0c1f78ebb11d60fa4b41807f00f63b1c5d18931283b23344908ef58902061c0f68ef49d8f0fa4b41807f00f23b1c7778083283a23444b484811d1707b4745541dad0601e403d818705b239d40f688dc9ddf257c16c899c9d8f0fa403e807b1cf2257c46a8e9d830e07b47774e7980fe01e403e807b01063a7473c8481030e25a275dc3e900f201f446c88f3132e24a40418e7d938607b4742493d9282239449e8947090239f275ad685127539fe03f8079098a263c957897d2c5613b439d88d3283a23aa4e5ce7f1d692726489966d121d271e4c789cb2cda1b5c4e3869d139139f603f807900f63b1c75d8ef5035e39f2b44c98f13b21a744e94ebb80fe01e403d8ec71d7526ae46d858913555a1e2298b38ad075a0c4485685877e263ab41c0b301560fc4102568187922342b3fc98f0d3a2612b3ec93f0036004c899567b91be273449f89af0b0e02cc055801b0026082c0f9913300f201ec0e28ec9022223faa68c48129a216a2b3cc7330da9221e05b88869b5301fc03c84c5167213b42208da89d9f0a7c1588eceacef0c4ca2952d38e7a4b4a9fac3fb25153c9e03f807d00f63c9c1e98ef4a58301e403e807b1cea0f4c74247f1abe20b649fa87f09de309ec1694e879d0e06b477849df853e0ac41558f488f0f134c9604185830606143c3496f92de0b644ef49c392c20b644e14e83816e01f403d8bed1c8656b2707c1ad1d05382e70796771c160be4708567785f60bf47194e8f80f201f47475675816a02cc206535d8e624d72b39ce5d0c96399a8acc0ab22b1390e03e807b080a2fb2718c07f00fa1b524edc27b0d2e1cd41d7496b9266) (ReplayFast.packedGroup 6 0xa3614682110642035427584e51ce239ac4b38077099e015c3d08821211641a48468269039e0e648c38e589253015c73180d5054600bc02e8795103241ec4948e5f06420844134839909d613947388e6b24ce4efc0e7854d245a3962494ce6301aa0a8c017805d0f2a206426589a70cd213ac2728e711cd601dc9df854d0aa239bc0b996512b020e9c72c8e65039a24a24d3d0d309ca39aa4d1c06b1337037c070883392d2396a40dc21d05720a120f2c4d703ca39c240bc33b0d0a0b041428017213d1eee36282dd1cc11e8626993bf02b315343d081d501be05c40aa958102b24bbc00a8e5907320cc419e833706763fa40338e631cca398472f8e6d0516035410b906a8f43153405d84eb1ce21544737817d02aa005442c46af884a133c098858f0c96398c06a87050d5e19bc72f833b0f761394735891310661e823ddc0df21dd1ac6067805c8d5f1abc235458f801639bc8818e67084a05f434c80df099e405c72e967300760aa46608e5f057a324403391eb002e51e4334866308d62cb4502882107861ac2005c0df0016399c212899b0f76398c0208e5d1cce109409884cf06622fdc738855108d2206c40b87a11cd61394877400b8262037c02187bb0016003c2148e6b0b1e13944d1866f1cbe0cec87749a381be133c237854d0aa239c40ea8171213e56049778bf720020a2c72c833b1cc639940e68e5f01aa31da4cec21d04c11eee06f84cf0b1e11ac234866f0a9a154472f8e71067607540b884eb25dd163e09880df099e20848459069106a163c3dd8e63133a267a3ddc0df066243ba2c7d08b106a2084834881f10b6212c06f84cf017a13ac73885510c0a267c731876b0b1e057480b80671cba0a2c15e8e5f0cde476c10887bb04d639941cc80a3263a1dc4930499f81aa1c1427a499b8e0a03544cd84eb09ca39c4735855112263fc49df499b8e0a04c406f80d5099e266c410908b20d220d427a899d8c0a39c40ec80bf063a0cdc19d8e611cbe085c337829904d5266e21280df099e451c235854d0cde07540b892ef0676397a4ccce6f2206399a357d3a90d5d227602a87b5113a20ac0078486932f01d47294995904a22743ca80052641264e25c93a683cb134c2678e6b1cda01fc0f24991873210523d5d30b1cc1139e33481d909ce1a543418e5f1ce60c8414c813112de464c05f8e6d01be38143d589851cd51eae03b84cd0f5526162b7900892df0cf44b5c4191cc925a620f8e6292cf107c72d496587be0fcc81346818d024a8a4b1cfeb25f525862a29037027d257e1ae871701c60b524abccf1287525562c4858b1ad9254e16c929292a30dc489d494d96d20fec59e4947991e0fe4667494587fa0fec62d493d87fa0fec62e4931aa4a24da143c931050d24de51a8a3c9267554c64e48fbaaa60fec47d83fd18ad24c637c82d491ef23dc53b492f8ae61ce2495c92b1dbe12b4736492b895e12a47354929864643423e1c0cf0f86244a490d3411bb52476022813c922b013409e49138952551a485c04300d524262178460920b24147a682b31c5d241615382a91c8124060fd861e91fb23f44808e1105323832480c29f05623a5247ecea71d2e385a3d3c7a71c4e38b247bd3c328be2b32479c8f711e5214628988510b5123ee1fd83fd18b123de0f981ed155d23ce50181f113c9221e2fe8887017d23c670f88f11c460a5c768410182020672478cecf05323872149ce290526277c4788e290526277c71942a587fa564a01ac03503560312149ce29054a0aac1498e3a91e30a6471748d1830e42a22e0c74f295d0c167cf841b1e7904c64c7813111e60c141e38910860b23c42e088d102620bdc182898f00260074a29825b07d20f1c4834305826223c44c785c111a223cc18283c7079a191c05a80b300fe01f403d89c912220b6436f891d08260fec7bf8eff0b4a424a478c98f026223dc478890291ef0f1c4c748f3931e1a94098890891e30fbc476c3bf120923a60f890488263170409888d12cda0c144c7873b0d32261c44d887511d21b7c4be89850c5a23b44bb968712ea120436448ed8a26161494083bf08823fbc49d48e9860a17044c7873b113621d4468966d130e4abc4ba84810dbe4b544c2413191a217044c780c92cda0c14098873b016e004c34c8eb504a23fbca2986610882264439a8be9072e13b4082812d29d2219c45892af10c220fc4be8ffd276a07c447748e38a3634fa468ceb507d2263c47188d10b821cec4a3892312ba1b5c4c3889b05b2239e43a94d491c75a141f7893a91a3263c498898f11a20f1c48748d18b8204c4182898f0e76239c46883e912ca0fbc496837707e223dc0c388e30db21d744e783af05b20fdc90b48e7931e234413d894691c725944e9814907f653844da48d1877225522e0c5c1127918463b594188b8359b44c38989131e170449186a10e761a641a58eb51132242c3f995f104624bf44c245c1931e1a644c486ad0d4224247da8984860b251475a83ef1d6a0fa4476898f0e7602cc05583f1060a0cfc2e0892517462484471891310ce0824495880f0b0a07c49ca8421258212ac79345c19d6a23b447e83f1060a0cfc2e083e9131e1cec433889b1132230440087f311a223cc47380830c21239e1f4807f00f623bc47488fb077257c4473823123d604143f6896911e123ce1f4807f00f6))))) (q (q (q (ReplayFast.packedGroup 6 0x19bc8ca466d9cb617ee1d38482890b03948774215817600bc358879f101a1e543de8819065a13942758e6b1ce2434c9df85510aa619a4336866b0a9a39bc10a87b91cb605cc2424215816200bc35887970faa0cb46f687030d360d947ed82f7042a08f2242cded02aa5944ac080ed074e39645eb8e6507a23f6a0acc28b06760b0415f82bb0d0a38147318e5d005e056473486b10f2a1f9c24280bb1252259a242ce6306761bec36282dd1cc23f040f2c3a712d505f61d28739117203fc7e3852c82b300bc34284ed09d217ec0ac8e670d8a1ac43ca87e710260b7473093571cd624ac26684270909056619d84e90df5037e0378e63057a51e400b89a280df259c005c06f02fa056473980df264639bc3b581e51cd2002c7368feb00de163cb39909f002e2e1c33194788b1f010484f41e583ca037e14581591ce6037c15491431cb9079603781591ce604c406f81d502e21e8473381e51cc60af419690d72646439c2708e6f098624acb0e41e580de1abc4b5417d8d5e399415e8c9c80df0794737806f1cd2216400c8567256d01be0f28e6f02fa39c48818e6700de0a2c72f81591ce604c406f866f084a135c2358821211641a441a87db1cc20cdc0ea90ef1d6213947368e6b0b1e398c06a8705122507960ac8e730f6239b426f813101be242c19881e51cc5242e26f90ee8f630564739813101be002c73484e921de0cf41988c9d1cc91e8602187b083cb0564739813101be38344b780be82b3037c3d08e6903ca39940ac8e630592205e19890bc8f43333c7328da900df037c0b8806e82b336a40ac84d7099e39c4736870f1ff5056606f890b1cce205c72f87a102b2451c41090691c2107963578e5f03ca0b1c1648e5d1cc6249c26f828d1cd9079619e81e502b21abc72f80df1216399c8a3882120d2266473183211c23561c0b8839924964d5472e4999867a42f2357c0df1c2e01ac19c81d701be0a2c15c82c11cba39cc0988e11017e39a426f8e6d0d5e002c4cc4e178672075c0098041008639747338e1705160b047398e111cd21abc7588e6c9c2f005c19c82851c2e1a147394e178672005c14280430082397434c96730552198c5a74e1181be075c0988339221938360eb896a9b530b2464ec4191cc5249e06f8ff51cba08440eb92e11cc20c946d4828b0592398c18d8c9d05f209a43ee907f215e0f346678e69067a079405f8159002659d4493814900d136a606f92e11cc23fd472e806b002649741478e6306360be458b4ccf81be075c19e932709d2007c05f4cc1826219bc8878e68993b0e6406f90f902e244f264bc3d3031932461d38e64991f0e9c0ad8c7781fa563262ec213064a0a44135498581d239b426684cf09a239ac73489851ce1316e839805c98b305740a94c57863e0be483290ae967b15340ad4b2d839e072c72c8e5b230e24a47024af79f9a3f047348a358cd211ba4eac56f1ce1273e36282f490970a2c7fa806b1cba0064425828f1cbd212e344922f08ed1e6e8ca858d8cd219bc37f87111ce5139e07080be8907106c73242199ce2120c2a88e6f02e6396c0e585530aaa41ec050839902ba014c060841b1cca0e9c72f829b00c21e7c4068219104a00241344219816202b46f68321147a39b43dc88671136222c10c87090cde09b2241ce710142120c738820d1032180c1018e5b0396174c2d18469277e10947358e671fce1882241c149014220642418e5b09ce39b4074896889cf1824680448382ba079c91f81fd040605cc73786050aa22bdc3cd914708d2212c21592d10b190e8e0748e6d01ca396c06080b1015a399c92090c90f2a1e7c409880d090613c42d186030c1217e473840a787d6584a050c14702ba0e6426583a31c0a029c4ea80a11cd2134c4e78e6b1cbe01fc19d80be81430524265847b02920e8c053817f09ce39b470280a1028e05741cc86692c521a547308e5f04e20a6c88c44e78142029426784cd09a239a47358e7100fe55bc5fb84e71cc5029e1d18e050142029c265814902ba0e6451a8e6d099e13347348e6b226e55bc73386690d2a432472f8795053641ec1374a358746381405080a7099605240a3815d08ea39a451a84d709a639c47358615165a01fc2ff85f91cbe1d742d883a506761ce405f8c7f0d9e1a34280961688eb0e6489b961108ea399c3348761086e00c41d28e5f05364d62596c4ed028e05741cc8a351cca272491f89ce947b0c841928e6321b6398251ac149028e132c26984d71cd639c403f877f200217fc30a89d4874705240b88a351cda272473283a3075628f4734833d03c928f621b8fe4946b052451a49d5829227540bf80e31cda28d626784cd1cd2277e8048e6a93ab0284052923f01ca133c26684d11cc639a47358e7109ce55ba4e7c0a1014e132c2698e6b00fe02fc19b83311cc2398c10b8297223209a24e4c41b1cb5271e45c9234938705740b490bf1cdd05f60be861703b255da4d3c9a712d126d67378175217d269e07089a71ce226d40e481c71cca396403d9000936b45fc73380e10592034c2148057099a01dc4da846b211620d48468913063a43124dac4ed08fe45fc261924101c20b243348ff500d62d1472e8017051e4c6472f49a983c605524d3d17f2482034c266860909e220d484593bf0aa239bc0ba8c968f430c7418f83211cc2397c11282c12ba1) (q (ReplayFast.packedGroup 6 0x39ac1e6867d18fe1ce436884151cc20e640a7821720c21f743ef907f104e423416f818908f919f648582ef113a39921e6c90b01fa03fc1778e6504de175c73586690d220f3473445d78d9e227439c426f81520e8400d890b073e02fc06082ef1cca1a3c72f80ff01fa03ec3d080232b5a1bf433486910e0639a41e68e6b1cfa127c2538501220e39b41cc84cf09e6442c13743cd8742006c485839f017e03043478e5f01f639643d084d31602071c72d800b0f0a3812054c3a10036242c1cf80bf01820bbc732868f1cbe015407d8e5900e603fc07e87a101da008c01087710efa1dfc39c8e71039e273c73584d50b4a02a43d987b520fa216c834882b17ae175c1e6854d08fa0bd4730911f20c111f6362863b090e11f42148e688743006c1cf868f1cbe03fc07e8023080239cc1d0867d1cd10e8600d868f1cbe0e7c2008e7305de399407f80fd0d020e8473087bd0dfe1c04388870f0da6398c7368e6b052e381400589a71cb51ef607e80ff0042388c3de43a1804603ec07e80ff073e006c48580bf0d1e397c2008e730d0231fc06082ef1cca015472c80730f4203b444e873913921dfc73881cf01521ed483e885b10560e8473589cf8d9e39f24e4c6ff0e220a54731489d8efa0eac20a43a1839e37b421485a517ae121c1ea86c50d8e56b43b890e10bad0e7e3478e5f00aa03ec72c80730f4203b46f684cb13920e7c73084e91cd213ac2728e711cd6073c21480a9211a41f48458bd707424efc1ea86710ce6437a405c4e91cd10e7e07d8e59073e073c2758e70873f132c3478e5f00aa03ec72c80730f4202a43da907d10560e7a3dec3df05e90e86265846a873f132c076802109d213ac2728e691ce239ac2d28bd70852273a177c68f1cbe015407d8e5900e61e840768021039a27243de907d05de132c27484eb09ca1ed47348e711cd620ac2d28bd708520f4c714848685df1ef483e89c901f639640e6868f1cbe01cc07f80fd0f42006c010890b073e19a434886811cd239cc20085a71cc20bbc1d086c50da639c473584d70b4a22722d3c1cd0f4203b4011821707a6265c3ed818d09a61f742d18e6b20fe129436282de8803242c14c829f1cc6139c70243a185de1b4436987390b7e3a2a1cfc01b121602fc3de907d139203ec72c81cd0d1e397c07f80fd01da008c0108c7f1cfe0e7c7358e7505de401c73085a3192d0e7e0118e7f1ca639a44e480fb1cb201cc3d081cd0d1e397c02a80fd01fe006c48580bf18fe1ed441587bd101641f407680211bda10a470e82ef0e0239843b8877b07a6100439c818d07420e7c31385a69c3b015448586c5090e168c74587390da23872745c77b0ae2180273fc9c901f6396403987a1039a1a3c72f8055004603f407f801b121602fc63f87b510561ef483e80ed004239c473f8e6b0b4a2f5c1e98e6105de1b443628739090e10a4734857308f939fe72c8e751cfb16ec2524e7580aa1b143698e1daa7e398263fcc7f1ce2135c26a8e691cd624be23e8e1d125d31fe4858e531cd2133c7368c7f09a639aa63fce750a02140ca538c7f0db21ce42b885fe9ca715bc23e47bd939203ec72c81cd0d1e397c02a807301fe03f43d080230152394c73887bd099e13347348e6b0ade1a44ab747bd804603f407f80fb1cb2073403987a10d1e397c02a89c90152006c48584cb017e394c7388e6d247e43943de4e758df61bfc367877b0e71394e26b8e690d2245924e4c01b12162722714c6c505de3982347c90b1c52050c1d38e650d1e09ec20c841b1cc6455472d468f8036242c34789c98182033c05f84df1cd91a3e010828505161a3c73480fb1cb238a41d38e65039a01cc3d089c91cda133c20c8e6324ee0af472e8e05005e43424e4ce29074e399400d890b1d622722347ce2901fa03fc1d68739029e008c347847c9c5303fc07e80211c820a224e7c487079a273a3d0c021063a38a43d0828901fa394a3d0ce2907021e84729c0ff1c811e86714831d00420a143d08e63064632423d0c90b24ee0af415f8e5d1c0a39cc24187a11cd90f961f28e589c831a34b0a4e299cbe0ca41928e651cc20f7c72f890b063a0ca473283251cc2008417a840d239e0e0407f8e229c4f242c26f8a3c9c471df436887389c3b13943679268890700bc14580cf12160afc73981311c3a017486b879501ca083472d84830676242c1d391072a4639c43b8877d09a2072c30485d50a9a323c114868d0511387e20d80e51cb5387627482151cd1270e10b8075019e0a6c1ce906b20c239643ef92651ce203ec4e1806086130cac1844e17852e4e82495c0cf09da39ac49584cd09e13846274890b0662139c009813121c639ca706c1311ce5258e16491050e2a258a6d4c3312135016e065816700b5333e3f1907b10461e54235800700bd1fa648586690fd2397c19682bf09d64bb23f4c669099e033c02b890b09d60cc437d91210d8a399486c80bf1cc201ec10b87e91cb1249e19884e68fef02bc27186d32af2591c3bd925881a701d417c87f6819f033c0698926993b0cfc16649a389ae39a426a87ad9cd610d4993430986121eb24ccc0d1019a249e72d800b1c09244e00588329217075472d81e1090521660178e5c8f7b1ef472d441d883a39921b1c30906c51ef620e8e628f6344dc733447d89d211f23d0c13101d2137c86b46af853e) (ReplayFast.packedGroup 6 0x1e8c73682f7019e133c3f482110d6239c43ca8797103241ec40987d523b6498c7328389069e1394735807708524efc7988553167a1edc395839910fa03c483082dc869f0cc4334890b0df61b1485b830b1cc10c9e02e8e730cd20c9c73692531fda4844263432789d2002c702805d1ce60a441628e5d005e01bc72f828b0cd2242c358879520f6476c732832f04290b76a6a85a5090d0a4602e823d902e39ca108c291042200bc358823d05571f643ce4215817e007c23b406f80ba39cc15f832d217901760058e05121604c402e866900de0aac72f861b24ee397416e8e69031a085216ec32d00160f3470242ab80ba04c4485866f1cd20cc4886429facca00bc62d4215842a39b202ec13100163814485818d066239b405f80cf099613a427284eb1cd239ac73890d300ee2084845906900ba01bc8cb802f1cba49dc72f92650fb61eac732406f8016381414f82ab1cbe49dc72e405d921604c40c68e6d001638142728e6b09d239a486988230f3e2084834908b00ee13ac73884cb019e0cc4379806f1cbe1a4c16e85d700b90b760058e0500aa00c401782999cce397482d826d843a0e944e3406f8016381448592650d5e2644732400b92160c9c73981310016266c0378e63066209b437080be81bf323c732400b869e39a41938e730262037c72f800b015e02c407080e30802398c73682dd079d002e1a78e69064e39cc06f8e5f0cde04c40058e5b12160d9c14c8e63031a0cc42388e6d017e39ac26784eb085239c42358ff10f710a6672f834f064e39cc098890b0532105c05f84df000a39b220bc00b083a396a1b3c3271ce604c40058e5b12161c0c1368e630e0a1554736426d84da0cc41b3434f9c22244a161c2f9069d09b60378e6312160c9c739813104da033c0c68e6c84db01bc73182c31cba0af472f821101c20a2c1938e730262002c72d80551216182c27384cb0cda028c7138329064a39b47328e611c2211c42758cc11cd239ac73884290c1211ac40f882110b641a41368399167a17542e987710b4a105c72c466d864e39cc098890b00de398c30584e709960af472f828b0016396c70884eb1cd239c433781cb1601182e03783311cc5155626f80bf083b0cf420e43cf8642133c337899f106a422c3ef9138864f002c72d83cf121601bc73182c922b211c40058e5b1cd6269c1938e6888e3139449343cf9cda107c4b18e62864f39ac276806f1cc60b248bf80e1098649044258b4485bb002c72d80550c12182c4da8e70851b067472c40059cd2397c002828d1cb900161908057019e132c0588055121613942758e6b1ce201dc21482dd16021ecc412908d0cde41a43ca908b1ce611a459e8399000a3fd470242dd80aa242c0e58e5b00160c9c70293bf1042208c834879f00c211c4002428d86420cfc2728e6b09d639c403b80cf099602f4485828d1c0a00bc49490d10396396a069c33f09ca39ac2758e71085201dc1078057019e132c02a890b1bda099c10e82251cba398418f82f90cda034c3d9908d24e21c143f7908b05ba11a423586c7167a15542a9919d079e3242336c0bd12162cb40e88c90879b13a4241890b0c360f34706461b9216120c86b45d785660a9c7398e5d0d0a49da241d2771cba03a473685a3090646322d3d0771ce1168e072866c89eb083c62b8e6089e7397405880af1cc613cc37d93570f7513ce7318e5d018202c438184f509e618142538e71093e1fdc3dd405b805e030402d805d1cb60a8c0728e6288fb0a5c190899900aa242c3cc87df00c202a4238c15d084b0e640a94415885a267c9938e72873f3fb473343098c6a1992065c0cb1ce613b4184923f10650c26731870f09be242c184896f017e01f473084151cbe1a141cf86fa882b0a54737896f13321c3c26f842520f61e5420f8e5b00161052212c7db20c219a41ce86fb1cca0e7c8b044159c0a0e860b4806086131c3c26f850b1cc6186c4b340cb9ce61c3c26f890b01d20e8433489630d0a1a0c7028e5f1cd2014c284850b05360c2473786150c3639c472d89a30396032c0b2918f1cce12e47358077147a2652184c29b02d2105473384b91cd6134c214846b199e208c3ed879f1cc2017c1848858882b00c4212890b02d20a6c02f87951032063407e846a879b0afc97643a19ce61c3c8c4890b031a0e7eb3686ba864f0154485854d0aa205540b98e6e85df05740aa426f80a63f0437c8e611cba01d4193802f20bd06360748da881fb015400e8013003e01fc0988e6b1ce6134c73486830f5103ee3348e1a81db468c54a8470800b001402e40a9852e385c002c00504d101563d080ed004603ec07e80ff1cb201cc054826f06620cf419b833b1cc639947308e5f13320f4c02a839f031a39a47298e71125e39ac5eb84d520f1063605483311cc60cec72f8295067a399419b8e6122a202a419d8e5f00aa03ec72c833d1cca0cdc73083d3042e0cc4731899904de02f403987a101da008c3ee87df20fe1efc84682df031a134c36282ee873f02a419d8e5f066e398410b83311cc6266419e8e65017a03ec72c80ff01fa1e8433486910d0239a473982990b4e1f8413542ef8b461294735426f815202bc07d8e590036073c0e68e7120023992054c3a10036242c1cf80bf01820bbc732868f1cbe015407d8e5900e603fc07e87a1004602a413786c50bae))) (q (ReplayFast.packedGroup 6 0x47388565019d0006190800b1c0a0a5c00284d70002072c72d923f0d6202a4003916f0fc5000600280c10016381402980ed01e239b489180010d6101667318059121601540f2815280b300c40a480591cd215b42b9822724750166018814902ba398c00280c1015e002c702805d0f2a016472e821d050601be145806080bb2064018814902ba398c2a6805d1ce2135c037831f15ee3982037c00b1c0a398c15687e7000a02bc485806f1cca0284334828724de3f0414484f51cb9028626b881908dd01be26b8819000a0304057800b1c0a014c0e8882501f609ba02ec0310a9a0014057800b00aa15ac2b89077044e48fc14484cf146900c602a890b02b60174731803103ca397a018c05d1cc600c473480551216056c0aa80a102ba0e6400280c10162002c702805304ce0a5c190806f01e203ac10181fd00c211f43ca907b043209a42ff80090efe1d748468e6526c20734146406f80ba398c190800b1c0a0a5c0188e6900aa242c0ad815501420014060878480bb00c473480551216056c0aa80a102ba0e6400280c10016381402e8e65074e397c14d80610f2a41ec10c9195000a02c4057877f0b19017670f800480630154485815b02aa02840ae80050162002c702803102b244dc02e80eb0746277a02ec055121605540ae815b000a0304058800b1c0a03a423a8e631fca584451e83230c7a1d8406f8e5e806301544858155000a002c018923f02fd00c602a890b02aa001400580310052398a018c00b1c0a39bc27680551216056c0aa80a102ba001406080b1067e03ac10182ad00c21e7c40680310c0a39c42ff877f12d500c64cf84151ce6399c341956f125500a6072817e800b001473484e9005201740378e5f0016381414b80551216056c1cc80310f2a41ec83080d2806300a40528e6d000a39a40058e0500ba01bc72f829700621ec2014c0051cd2002c702805d00de397c14b89991216032c73292371cc200a433487db20f61e542b380cf874239ba014c0a51cda00a40028e6900de397c02e8999001638142b3856f1cde39c4302921108fa39ac41a84f1082a4902065c0cb000a39a40e889d48197032c730807d12164da4002880a819702947368029000a39a402e806f1cbe0c840058e05052e26640298075132e4234334879900624454733403180621ac2052c029000a39a402e806f1cbe0c840058e05052e2664029890b09b6032c09880bf066e398403a80a5211a265c3cc866923220e7a052c0051cd2136c48580cb026202fc19e8e6509b6242c0e881c91ce2396c898856f1ff6186436f85fe80530014734800b1c0a01740378e5f052e015448580a502a605541cc856d0ade39c426884d51cda39ac06580fd086a420419b8e6120c241ec3ca8e17232200a4733957111063fb2052c0051cd2002c702805d00de397c14b899900aa242c0ae80a102b615bc73884d109aa39b473580cb01fa4204afd87d1066e1e54732915f1cc1001602a890b000a0294067854d02aa02840ad400580de397c0028e6d01e20174190800b1c0a0a5c4cc878482b305cc0aa40cf82b2134c0678e6a82b30014736805d00de397c190800b1c0a0a5c4cc80ed01e319bc06540cf800a39b44859081000a39b402e806f1cbe002c702829701960cdc3378e610fb61f8c83d88230f2a11b40038e16800b119c02e806f1cbe002c70282971216001406780d39cc201f49b440cf80de397c0058e0500ba0a5c19084cf13321e143348467000a085c0678e65067a034c8b0807b00fe396473581cf085239c43bf95ad08fa1b143f5882905be062424340d380de397c03a84cf0016381402e8321052e266402980551216034a067c06f1cbe085c06740d3904a448c3ca854d05de0182067c4cf0016381402e806f1cbe0c8414b899900aa242c06782690fc641ec3ca8e1700c2001c0ae81550a9a45ba067c06f073a397a037c06f0672399420c805c80df01bc73680cb121604c484d406f80ba002c702890b00de39cc09882b1017e033c2748e6901a6079414440cf9ce6033c34a8e68819f19a4265800b1c0a01743828999121613ac2728e711cd6434c8458823106a1e7c4cf87b92bf6180c72d815d041501be342806f1cd201740058e05121649bc72e82a3019e0a1406992ec819f01bc734805d24de39740058e05054600bc358879d0ff226640ac870301e2033c73040f1863e0b0a067c05d067e002c702890b066625a44948e5a80df1a2448584e9042901760058e051cc6017473980cf00de397c1968689079901be0058e050536398c485829f00de39ac03f8331017d01be1388e5d01e23984731806f0fb641ec3ca829f052208f473680cf00ba39cc0058e05121613344e18e65065e02fc3418910853f398c27480ce81e30a4411e8e6d1cc6033c02e8e730016381448590d901e24cd427087031cce39ac01887c284e308f47368e63019e01bc0058e05121609c2148c23d1cda398c067806f00ba39cc0058e0512160a2c16282bf1cba397c138c2710f2a41ec62e8e6109d24362138c00b1c0a00bc358423d9cc6017406542118fbe09c2078c32b06c5033e734805d00de08f4739828b058a0afc72e8e5f0016381401780551216032c73680cf21ba2cf41cc829e80df0174739800b1c0a01544858ded00de397c148828b058a397401783271cd219cc33880cb0e22) (q (ReplayFast.packedGroup 6 0x186e1a586a120aa4f120d8c117036101c69db83bf165d014e038805301863892305c6ef017d18260418fd1060d18163ae9649075d17ee39e873f19e5029e053831a8baf1ae4b1e45d589264e242958137009a011490445a79ace162454145a38daa0cdc37f458d8b1a160c2c48cec8b1b293c2bd8a508ae72fdc38b4567a0ea187a2aac26719390bae175822e8aa70dbc1c744f586720a22279c18703da0fe482491b52b6513c682487c72aad138624088530d9113661bb95b689af17b429191d8899715e491044878e3e1dd2241c0a50e66479a23ec579289511de1fd90a288eb07141f695fc864f43f436a42ff864e0bfa238c6a71a8911be95c8cf888db18a43a9872a88d7124c9c44469a08e2304401884f29ea0f6221ac19d0346077c2dc442b802e008409b4425815e515220ec021004a52848e98460882f302c6008447180510362068b4e882b013489f440da6862d1a200c049227d0f963ac8780879f444c3c043cd83c20ce420643a389b2127203bc0770f0d0e8616c941481f303e4a02439f825a15141cec7370a3e1484a77839687371b2c40283d686cf0ddcaf9950086c74cbc3f6435ba3ae41220cfc0f5033d0d3e022946083a703d40e9819e81330364022809886672d643558d30865f14ac2948fe28657331ca3443298b8e49cc2d54327853a2412190cc730762304a17fc90505360a3c71c42ef8bbe5682173c02505bf0cdc17642dd8042005412f42c3808201b2158c51b0a3e2b2214fc6dd22890a66223864c852311542a4428d86ee04a41cb426b8e42477210bc3e90825085610a821684d30ddc31995b728a508f61f4958a842f1d143a48d910e9632240a483c91515085610b823d0dbe0854134827106962f1c1f7826a84e31cec94c426f86360fac92684c484d70efc61a42698e96319c37a86f304d2178c8ae840b12f602fc1e48a530b2a582a134c74919fd08f63a38d12842f085c3a487470e961c8c39d8699026208f410a86df0dce1b946418db31b1636fc2f1915d289e0fdc2058cc5017e140c89d8bc906b61c5a11ec2170e8e344c68786ad0d4e1d2439d8269047a178c67f42698e96319a11ec7430f020fdc391944f1a2a32946888b4b00aa44ec5d442198222477210bc7470e761ba436c8dc110ce222c10b87690e11085e3a3834b17920fbc1df8c38842b02546db420d8222044c56241fd83fa2bb40878c1a83fb04440898ac283cb2f745e884ef176907265479654831301fc2719256801b00347538e9305f23a820b3cd8b0b9236ca0b2c5490b39056e96a862d10f1054e31d86350d7503f66f793d081f71a6c314870681e31b94b2580be81db1ae450c40df8a3658ea069c08323e5033e2bd944a8197167c2a240a985ce1b52052c4930da9028e0138fc729fd0286260806f898e018606e809680bb1cfca96405b8e6a1cb41d740598c5a1fc202ac24d28d900c619e925a801f24dc1fe8930801b00347bd82fd1eb9003617f82fb1ea9002e198871306c9002699e9247267e3502003c6f70dfe139436a4005843a271a000c0050016381400080e51cb6059402d800720f600140008031018202c4057800b1c0a00341cc8763001e397c02c828b06ae418402a8e6106fa00241948e652052101439c879b0ada39a2004c00f1cbe001c83d800d0732016414590611cc20014000805500621d8c02d80e51cb603040058e0500a609a4004882526c2071c1f24059801e397c0058e050536016202dc005130a000202cc00d00aa00c40a483e9137101560078e5f000e41ec006839920c2398410680050002039472d80e91cda00c42a680c1001638149288e5d1c2a4ce44c280a31cca562c3bf87711ce218242ea400f801a00142d18000801b00040188005001638140078e5f09061d7c006400f921601540a9800500020394018800b001e001c40c80050002039472d80e91cda00c42a680c10016381402a84cf277e11bc73586690cde39ccb188e61064a1ebc0e585a6801b242c02a8153000e2064002800100621534057800b1c0a120c82d86691cba00bc02c800d0ada39a44c2846e80b300140058e050002120c33480e91cda0394018854d05164374007c17f0ace39a2003c005000200c4060800b1c0a01544858795000e397c241875f001e39bc2af822700b242b462c806e80b3001400080e51cb6001c2fd8e5e801f00c4002800b1c0a00040038e5f09061d7c3ca80e51cb60304055805502ce016c8648298800f1e540058e050536001400080e51cb603040058e0502ca0182000c031000239a42b78e710ace39bc0058e051cc6016472f8005018211f441a80071cda134430284f1082a267c92087ad1ce5001e731800501ce259a000ce6300b2397c190800b1c0a0a5c018854d00021e5440c907b000e03c4135800f08d9001e0038e6f00621534000879510324efc7358e6300b2397c190800b1c0a001414b879f101a41ec3f380af00aa242c6f68e6d099e451c9ad84691cce19a433986710846003c215826909e64fb410f8e6107360e743db8e6510fa4b5485b400780021e5483d88191cc6016472f83210016381414b80310a9a001402a890b0aca39c426b80a108d203c400780eb04d205cc21240018016381473180591cbe0a5c00280c100aa242c00088ab02a500060058e051cc6016472f82970062153400280c10732) (ReplayFast.packedGroup 6 0x186410290052342104c77180c101ca388493e8001099e3b5401581cd064612ac04484cd1dc100e61f583f303420fbc09c8771021e07f40c38f11007210948d08113082649f201cc05707d60fbc1f9810f03fa061c46b81a1027218944e584bb06220c6418b80dd017e0c7477b8f131e0a3c0c77d80d10072084c08481e9020e01da084c057021228940f5810b00ed042602b810903d601da0fec1fd14d6045c513411387f6043e0878113143d133625384af03163b6a255c4ab0999043e087811117f517be29783f30fd6202c2eb852f03360fcc1f783eb0bca178c0d0880d0c4a207c40981ed1516061c4479169027217bc75e488f8f72272c02690109027207c297880d07d6066c1f985e50342178c40585d710263bda40fc3eb0bc6207c405480d83360fac2f183f30bca202c2eb852f040a0394406881f877a292a266c4cd011120362f285e3084a104c0d0880d1e1a204e0c394d6901b535c0c384191e09202e2eb852f03360fcc1f783eb0fda17942f181a1187e28cc5ff81ed0f92061c6138ef70f76404c95847ed8a5e0fcc3f5c61f03aa1d46b0582050c3d17ae0f393248a5f0fcc1f785b30a5e0fbc2c8819b07e60fac3a885ea8f3758044504777879230f23a8c3bd0ea20efc1d94751a7060efc5448a4924f60dbc0c388391002578a297c59103360fbc1f585d70bd61d4408b83bf0eee1d6c2f1878107ee0ef4544852f14911dde5528cd91f7e372a3a8c3bd270517ae2f58c250c630f2451245eba73e17ac0888a208bd718c42f583c92506289a318d34f17f917ae61e8fbf1461175e1f983ef0b6514be93d836f030e504441c419b87e60fac3f7819a87670eccb298111021e30921d9ca7513e2045c518432b8b221f8c958419b8bd614bc1f583f303361d8c396852307de0cac50e85931de6150c1b1812b085e11fc40f83b30e760c821d9c3ef1026110459288850766175c22f45eb83361d8c3af87430e5a0fac1f9882107de4e7cb0485eb287a2c9443388c10eea0fbc9cf83eb2c12219c450955311f624f499494670d3258f43f545eb87de066c3b1832a83370fac1f988210a460fbc48285bb0b86066c2f5939f0c622c446eb81f127d24aea318d39f10420efc6228acd184e07c4a5545ef821e23da2f5c19b07d60fcc41083ef28120fac1f783f3033620842c9879b2c11066e29189050b7617bc2f585c30fda0fac1f98821145e0fbc4898927033615dc9018543085e18c4447812110161e6c3ce82272aa624ac3a8877717e91d460f883eb081e170c1f78751212a2c946fb880d02ee0b2a495d4391595223e447892997fa0ef4524488f98260fec3bbc741295118c662183b10f36322a0cdc9270a4616ec2e187ed07d60fcc1f7888f07f618c43bb8543085e066c4339095101621843a8874d125230ec64587a31ba124a656887a316111dde29185bb0b860fec3188593033518c638c87410eee310c3188aca8337066ca828c428337219c43092bb1876066a493c5230b760fac1f785c319624e7c1fd94a892270efc29189050b76170c1f583ef2cba2fe2488c3fb1136425440087232bc5223e6648ad717fa07c4447490babca578a482c3f307d64602455d12b214122761fc95b291275094609481f87de50f450e881f1649223e3a092ba91070404816819c90f307c495d4859939616ce2d9885907922b2a42cc3bd0b65213e6e893c51bad212e3328309087920d627e8716906718c481f4825906620945f04833877e5582089c83315aa044c4f44833822e043c520482b877e317a3f7c5d90fdd20a62ec948e904f0ec4412c3b917f920868c09352903f28e41f983eb0faa148c51785931de6202c2a187e30fde090425e85ed0bde203418d822505c23d4c1654819857e3b1418d48179f4656c23cdd203029203cc3cd481397ca516a406c35106ae221a405c523145e1f6c77948059baa07c4587480393d607cc56e47f9849a3f723fbd2a1071d1fc631a8661105a4b722b2c5650fdf460490c47eb928a251a3f4cc0b077e34ba3f3d1b50fbd1f8eaf585d9281d1f860c091e08fbf0fec9b147dda71a2c123edc1210256009a34ac1432c71039e07386948fb31d3c5f347d5891e59c23e3c0752c6d1eb639987ac8007073400142158c0608521e6c3a70799002e074800a82b307540ac47c38efe57e23dfc16d2afd1ef6111959883a71d7ca9341c189ca488a04cc1c1013106e60dc81d28f77146cb1a41a583b606923dcc0dd23351ede00f920a8f6b0ddca6047b3a03a50d23d8ce192ad11ebe39f889287030e04ac647ad8a5252923d5c74516611ea62c695348f470dfc61b47a199fe346c2e48d0e8f3f4feca1b479d809641023cdc1350272013490a45b58b6a401a344c6290d3a15ec3444799888e16149004797825a3bca3cac69d1a651e1e30690510b511e163a38c2286870d0c3844631a43630ea225c6290c62112a3bec69d1d711a2634492f28e5709fc11747138e7e4772383c73f25051c16313864c8df31cec9c846d1a5961db2364c597206d1b1e0c394b28d63106444742198e7e08622b3c5970acd1abe90a899310391ab60ff86208d2b137c01845678292159c9584693a9221a460fd8dfc8d1f44a42324689a7e21932341c08f091119f6223851102224baa339cb7f078e374a338c51d07164492337d60b0a121872336c3950271)))) (q (q (ReplayFast.packedGroup 6 0x3f1c2a4413ba97e04ea403c1ab15691fb639c87eb8a5614a401347e78fce32341e38b368fcf0ee41da8b868fbf326c1fc8cd68fa710ecaf947c78af616145b647c597220d2c59047b982da03cc841815483b318940ec861c8f3f18d437685a28f0714fc7ff47778c5a5342073c7810c3e039c30e4619a6a2245433246078af61e122f7c24d28da18d4a0045eb80ca080c07545e5a502563a2f0caa3077a31422ebcd410ba70efc60845cd95c607c469145b384ea0b2a2b8c41b07ee10647438ec287cf432c1f3456f9fae418c1d745678af654da2a6c07d26d50f8e0ee83e3020114be2e385c51a1913d632086430fb50a0e34e87472cdd04760cc881c823701ac057828281df04740e240c7874e13d2019c033018e0bec07781ad023501d603a831f2119142e074850a89b7153479b8d250b02297a26ac4fd0e2e131406d84ba89a7111c5f88298899b3cdc68544bb898a4c4c26044b18a2a061c27044aba8a61acc189871688d30b94321962288531d742ee8780884f170c9c984b08823019416543fd85ca08ba1d9d63b0e6647921c2c75325890ca61f98ae4841b414494e41c7805608340e3955083d30d6412691b303d10c8e0f785870f910c660c3889c84271cf4457420d87de00ac60941e987e6093435c87f91eae5534053405d8a26061c02e91dd0c0e0d6a0cdc4ef0e1900ae1df802a80ef0a94659402b879207a4015819b07de01dc39d83eb041a287c5138a2903e20d6a106c3ef029234820f4c3ef07e62afa03bc02b07e60fbc1df81e922f62afc01583ef077e01dc0f88c0880ef066c1f783bf00ee08340c38c06841b066c1f783bf180e0f24109876303d20fbc01583bf03360fcc1f58319040e083451285130652520418e85c30f02102c0d085a11ded0c76a51885f18750c660a4821285ef0f1c59341d783ae17d2106cc1d041a28a2109c3ef2a3507f636f8c0c83d755c4013864325cd07a608283ef1de650fa084c0132bdd02261c694f680ef0fbc1f58057877e2fe201cc5c7011100ae0cd83f307de0fac015803900ae01dc08483b9020a4ac49cf857703a20ec46298c3d1596061c455410980ae01dc1f5802b0aee00e40e8819b07e60fbc0f483b118a630f456581872142201c40487cd119204242f5903e83d30ee402b41cd849a0d64333954d23623d5c053c7b9014d01de02b83eb07de209a02bc3ef00720fac1f9819b0056015c2bb81d12c120fec03b85c303d20efc5688c87030e07343ef41e997d62af40448bf480ef15dc30f81e703d204149588be300ee045ca1e41e983d22fac55e8bf50e760d6a0f4c79f00ee061c3f3904883a31d6c2f18781235a073e0eb83ce839b201c40488551192505c2d541c782920fbca1f418d867a104a0c2c4db082100e60a48038828b0efc55f41139d1223fa084cc3d20922b2a01cc02b0aee0fcc1f780390272178ca04403987de0fcc0cd810900720fec08983b3028a170c2d981fd08d2061c0fe414587e600ac2bb8138822704241f783f3033600ac01c85770226170c09cc1510ea1044e1fd8185022605142c481391581044e61e8acb146207b40894185877e0ef453a89f11512061c2898c2f0fbd05164f38089144d04e60f6877702270fec0c390490f8a3f24400890a821f008c00c813c82130fbc1f58149020f4d3c49440c5830e144c61795b28113061c2344053822e2142015c02b0292066c1f983ef07d61e7c0298825030e4e0203bd37b1579015e4158be080a700ac2ca819b07de014c3cf861d0b86189402e943d02d64ac2029c3eb03360fcc015805703420fbc02985950292444c8ae8f0d2c12554c1fd83fd077e2f8202bc5952cb5014e015859502ba066c1f983ef00ae582c30f8901011203148ae814902e201dc0838f9b1f163e5472381d109764204592879f2c123a9418e828b00a501de015859500ae0524044819b07de041c03b8f9a820f00ac2ca805702920fac49c890103190316015859500ae582c1f580c4811300ac2ca80572c160fac04480c5829224e43e840898056165402b861f0c06066c2a683f3011212ec18884191f4e3e847c081cf0b4a13542e9885b0f8e401472740898056165402b861f03020bdc20c8eab02ba052483a817124fa393c15690b480ef16943cf40738482092c01340538b9a014a001c1ad0005015e044802b0b2a17942f18619018a015c0398077083e3a9203bc3eb216201da039c02b0b2a18642f183eb062e052420790f280af066c1f983ef05ee3a3425d831106320c5c3dc8f411e523c7c7968f3b04260a8401d8427020e1efc0398ec90ade03bc8368f3f0fa6015c3c1410782fe051448e40c58c3217842f185e5011200ac2ca86030189034680e8914818b0fbc9cf819b07d6057417b8149081e24e4a1e8b250f3e144c06280d1035a4772068c28b05ee42d471580e3017e0d4487940c58a2606ac0e380c500664772044c02b0b2a0fcc1f783eb0a364ac42b39169024217943dc81490ae224e41c287db0f3a08b418d90e506a22c9203bc41b1d5500ae1f983ef005600e63dd9011256100ae2f787710bae14bc0cd83f307de0fac17b81390fda17942f081a10ade00e475e8edd00e6015c015862513963b2425d831106320c5c3dc81c71dc23b4c7658ed51db6134c214831f042600ec068818524e100ae02b83eb07e6068475e82f7084a) (q (ReplayFast.packedGroup 6 0x208c9df476786e21d2c43f44e1813a17ec2708d1119de3464a8886d91a2a22bc34e85a58dbe344a270c4e1013a23ec51e87670b4a33da3b3c6df0bf620bc3b385a51a791d9e3b38794905f111c417965f1a6528f636c809c91f7138404e85fb19e634bc28986d91a5612049d586df1a521d1c316911b278d138604e8ca9194a1b642d28cac865304148ee409d813a13846758ce919ce338c353943106522e8a344c3bf18010f563158fdb07aa4a4a270c09d09c233bc67b8cf30b4b120496944e1813a17ec27085a511f61a2468b8d3b1a821d9e31584810a26111c94088af27564e1c3b3911a8d1317ec04e84e10b4a23ec22386890bf6027427085a511f6144c22385fb11362264940887510de28f447b84812a4128f622392e31a7a51345db83b9029231ba47dcd111a56144c9d5889911363f840c3887d1002170c56f83e505b20fcc5d546078eb21bcc3c0833d27e647222d2ccad195232946578cb10902111c35392d889c300242d284e1088e181c68b8d3b105f120496c46899a3254c468a4607888e247469995311a6d13860048d111a5634bc6968d290a2612048d5862d0eee13849e58577271616242e1818709da347452b93ff15bd16966568ca9194a120422392d884570ee4631409d834a02720dac021299d0276374809d001206d46758cdb19ca1d1c4ba872f26523ae467085770af6039c2f18cdc836b1aec004809d0bf608ac2d28cef19f233cc67d8cf50e8e143c44c88b1258a21bc3e6837106de4ddc6318c03046247ac1f8810507de2b645d28187010606d22d2c09d00121aec115850f08b617ec30384471e1e1694b2f8d348b4b24749408d131a6e15ec2c48585030e341452c8d1f2a2a2b82115c45b1952328465284470d12169437795c0813b027423f85fb0456337c6758ce919b6338c353882f0e8e1ba4672482f8a264ca47ef8eb919c2170c2bb86ef0cdd08ae374809d11f600242fd822b19f21e1667d842790ce222c1e8c3d1295a2e92115c6d30d76002422d85fb0a2608ac6578d411a6a34b423787470c523c3c7c283d520e108ae289847f0bf6181c2238885123a347c45894191fbe20bc2bb8426813b027437485fb0456337c6758c9f19b6338c67285130c521d1c7ed877d06e215ec2c48c6119ba0524526422b84561ba422d88fb00121aec303878519f22e9451bd16714491e162238f850b4a3c3c34483d30efe3e7a344c447196232ac3a387990d12329c2f18ca28c0f00244c18cf31a5e34b469487470c0e1e149948d030aee3474519c75b1463178c073422b8dd208ac6758329877e28c2115c8fb0d76002422d85fb04560ca43c9ccfb07a30efc1f78c028653111c7c285a51e1e1dfc7cf83d3146508ae69781c707de0efc4b2409d84561ba4004809d19d6336c6718ce50e8e1df4994857b19c2457466e409d84560ca437488fb0dd21aec004845b0bf60f443c981a7146e32845d2818701063c3c78a8e810952027478b4a37888e3c3c0c38a3287a3116c2fd80090d761e4c1e88cf915b233d45d2889910de4ddc11b83f118050f4628984471f3e3c3c51b8caf1a8234d41e887470c5241c251bc91d201a2eb45708237146b0fc46064a33acbe32aa3c9c00919e634bc6968d290e8e181c9948d0322ba3472194c2d706521e4c66f8c9f030e46bc518c3ef18011e4e19486e911f61ba416b81c707de1e4a482c3ef181523ee6888cef1a2e344ca88891c86531ba419481c707e62b6c56c8ae30c0e2b82115c8fb05ae241419a822a920b17ec1fb8a31038e0fbc37487931a2233bc68b8d13088e24723c9c5fb12ca1e4c4828ca08f27144c08b8c2b001234bc69487470f2528c666f8c9f030e485a2d2cfb11f5a169478747939a0634bc2bd879292cb304c6018c0d082e302c3448c0491f70cd447d822b85da08ac71148fb87ee0b5c2fd82e507de259456988fb157d28a606d8364944f0ee463a4a25911652b2510c493014a575c2de4a1f99f6545c6974a1d8fd6518c01349e98bba1ccc36785b893cf0fa4a1f49df877e302a4eac3bf1811273e87e873893930efc60746af8a3a17742cb960b0bb6150c40e861d0d5e12e436c85089387177495480e6936b596467d49a7840622f24d1c24329de19043f644dbaab20fa40fa44cd89b613324cfc6df1955266e2ee861e933331541dc8cb0932f0fbc5ce499590c230ea4c8d5a1079d0f961f283f707ae1c9c3654985889a150a4b7c96b14be0edc639496b87720f2451b496981e605524b3cc7702a9258e2888712928f310432a494584a21aea49ec513043124de3d381af11f924c639b8548925f49b40e2492b8d7a0a4a494c629252918be14a8e32889718bc22542a3854638f2493c6290d36193248ec73d279d1a7e5ab8d370d3e34ba48ac6d5066e577a489c4532609242e31c821d0cc117d620585f4920b061c8d748fba25644ba47bd1b71bbe504c6f448d780f64e72464c7f52be1216e42d951f268a34b242dcd41268a1aa45ab481b8286009a15cd2fd08c1046e020821d057201ac055811b015e206c346885b06ee04ec3b087ed0d0a05f4455c65f04c1223e28a86c68fef4cb408b87f690bf15c473d485b8572567a428d6571a1520ae1d28149104f1fb40be48258b62138cae0481f80f6076c3f6819e902702cc10b41ab9e5e3a9c0d58f08901b0d141a68bdc9017) (ReplayFast.packedGroup 6 0x21b4a7b8eb904621c7c390829923ba07e4630432983a200442fd832919d2350444b883d019e34243ad89c30b2a23ea194c01103a217ec1f28329112e21b435383d5077e1d7460089c3053215dc38f8eb887cb00442fd8ceb143e247444b8d37107a1d6437489c31a7a15dc969944b08fe45f4685432987aa1a9c3ae8377138615dca7b8eb904621c84194839687ab1a9c1dc88990f22225c41e92a90bba318422380cf123a319463686071041074669781d113bd08ee3ae89c30f0210242058fcf0d5a472451c859c83a3015c2fd8d2d1a5e226c44c880110ea1e440e8885b00121ba41dc83e518d50746a5683ef1755015e65480110bf6015c658823b193e2664298875d0dca177427e81d129221e0422086e708164684264423b9942111c11d875d03a2329cae382830d3a267a141c4470f321c7c39088710c9907464e186df0db215dc65582831959015e65881d100ad0dd611881f9820a47aa0e8ccb1060617ec4cb94b5195d051695784fd0bd21b643418c32802307440088ca119e605145d286d912a633da0a2c0110f25017644b88a328ce1b7c67a401183a200442fd84e103f205141ea85a509e201749ea8d1880bb0dd46928ae500ba26d460986d90ecd0dd636c83748b4b17ec4398d111a32219c45085a490e717ec439851312e634945728187272a506444d84ed088240cca3885ae92e7225c45194670db225c636f8bad12a634ca457c6df1a3d21ce5d586df1a521b649478d2a87ab0fc4224801103a20fc4270814503f217ec1ea937f0fbb288c4ab44f1a71634721eac31d0a260fc42788c13176634941b79419113622c4aac8441206621943ae87870b861e0436c83f707a913c644b88a328ce0efc1f881fc863b0fc43f4414583f213841f783f3089205140e3937e828b071c0a28c131a4a26d45728d0b03e213c20a2c145030e27541df831d0b8a30122d2d4670b491d9e9bf895707e20dd457281871136200444e85ab829231ca1bad37f12ae144c9f3862b112e1d9c10ac1492b3907e627081d1002217ec2d5821507ea112427e81f90aee18948b881ff0f5107e628992af09fa4a0422084c1209611fc7ef85c30c4207e461942158db20fc41ba80d90aee1f7468c82150efa169206cc4fd291e189424480d9221212ec00c90068fbb0fc443981870fb921ce57291671142519c420c6df15c10dd627e8d111a5e2b7c0c387dd0aee15ec1ba47dd8a26226c9409033088216bc23f962e8b5700440e884fd09c20fbc3ee83f3108216ac224c4491a31210695784fd0aee076431291711bfa1ea22d5c51310e628ac0c3811724f620e442090330f9e16ac82485c3238121ce609960111421ffea3381fc8fbb0fbc3f444e183a217ec6548cb109c214c6ae3853089c332a400881d109fa13842bb857b22e2328a270d16711421382298c89711461386a33899e87ab44ec69e430399521a9c657420d86e20e6a0e8c1d1041a33e2137c3f1157108366798cfb0d4e17ec3c241d1802217ec0e883d5041a344468b8d191a2a1a9c1df8899115e301c3f9879108820fbc5d4834b05b23f14181938709da020423f84c2841b0f540e885fb09c2083447b862b113221f4137853117661f0e16c86ca8a631dbc3ff88b1107e144c1f788930f86192c29885388f8714c42a9426f8ede2024004875910b61a9c1dc8c7104f60efc449837707de0ebc5d883f705b20f6c0c383f10fb908362fd801103a20f54270820d1a8234f4a64823104dd14c61f989b4841b17ec0e883d509c2083469d929305b221ca106c3d50bf600440e884e1041a0efc44c887d296a4a742768531181e22bca5d95208a634a74276875d06ee534c29891b9115d14c61f78bae841b0ee4637820d115d13866978d2d11321dbc43e880909c2216c00483b918d6277c1f2c27b0eb234ac1bb83ef17560ebc16c87c307c9138669794b5088a2eaa1eac1d1002217ec6548caf196232b43539531041b110444c887d041a548211dc3b918a907462fd83d509c2074468b8d1904761ba4689423b84761d1c353891d0a623ae211dc3b9047511261df8c0684771d1c31486a711322474b3492c510de21ec224834d06de0dcc9bb823b0ced24161dc8c7091f70f2452e487397620efc1f78c1083a307443748008904731c43538c7283a317ec00883d503a2208c2fd86e91a6a52d45d683ef06870efc60641d189c2074444c886f244e08c41a18d4104df22c43e688990f2252d494e8709176613b419f83f304de2b9404083ef030e46ec6094343913221bc97b8449244e18a443388a128ce144c3a38fdb06e60dbc1b58342905f255c3cac14926fd0d0e1e385770e8e226443d875d073219dc13383af0efe08ec4c480e727c508ee44c8791068652d49aa9317047507460e887950772208e3748d368f2b1ba463641d18a2618a40e8837121fd0746639874726523ae463485770af6074463244e1995e32c435384e10dd232aa270c95d0e8e0ee462a875d1d7215dcae3857b1462328a1eac3d50dd234a21eacd2d1a5e4914697874707a911161df890487ab4ca475c929d1a3a15dc2bd84ed06eb45c4681409d919221ca01dc3f115bd004604e85fb09c2336c66f8c9f0dbe33ac2898ce312e625c467286290d3a1d1c36c8ce7299222bc458889b258a0f5475c803b088a215441b837506e615ec00885af0cea))) (q (ReplayFast.packedGroup 6 0x2ae21b4c8b10f9a06dc040883f2576560c8ee927b0b861104287944f0986319c249848b091e39f2177c641285506c604483d905de00442fd83691a4a06c44ab83e907a906c657288b10f9a225c41e81f107d2304c4da81b124f606049a98d1886d30bbc00883bf07d20da21edc3bf07d2302a1ecc01105de178ca27875b07b6263c63980e70b2a0f621edc011289e17ec81a89050d4e52d41dc83eb17310f661db8a5e87ab45ec1d885aa86d307d40a49346863b40d469742ef802217ec10a83e910a20fa41f582ef112e35046098bb310da0eec11b83b116ae4ddc63996431a6d0c062ee91d885df1d242bd83bf11263ae2137c3e90021085600883e90fd102261f6801080bb07740ce852b1105015e2ee955d2a7216f2008c05719e60044044821504de33ec2fd830100ba08ee410937e80af004411d88210022022410a823b0db20c0402b85fb26fe0c741778d0b1a4a34f45728511272a4a048ee84ed088226d42608c1308fe0fbc9c382d917650bbe177889711460f52177c3ef05dd0c760088089042a08ec180937f0bf634bc68e8adf1a061fa42888749272a4a048ee9329077213b422081050d3231ac2648717062a47aa180c5dd2552523ca4888210d22167211dc01100ae085404485fb07e60fc411d86d90fd20da418e8bb31a7a304c16c836f26ca08dc89d87f308320c021b4c5230eb617b48c195a10dbe484420b431da6fe0bbe44b889b1146519c4e4862b2cae14443a4878f06de07f211dc5dd25520bbca4786930b39085604480110bf608ec6798cfb10ce228418e821500b90c7636f8cf50772519c631857705071d744e1426f84de33ea11dc08900ae00442fd823b05060c74410836887ab519c4b84369912e20f4451937f07aa519c36f836887ab33ac685847d1a490da66728d1f08fa341218ecd2f19c62b7c278831d1042340a18ec3bf181614442228bab0772477436c8c6b020a34ac1bb839705b208c406942838476022402b80110bf61b6436f882106d20fbc18e828286d308ec00880890dbe20843f486d900ae17ec4b2889711360dbc41e880110ea0f6c1b4875d2ab10da62ee878107ee54845e083d8863b177436c92a907aa1d7437289c30f021b9c2ce840b017e140c4d342839a5634a49478baa847700441b483e5063a0fcc1f8823b0a461d6c213423b8bf64dfc11d8282884f17b48c195a1288a105ea2c83ce87cb0da40448057002217ec2ee92a9063a0fcc17783d50eba1e0420591c685df4aa42ee852305de471a1eac3d5112e226c41e880107b60b647e18c7318c2033c63243db99ce34f40678d0687ab2ecc1dc8b9887a30fc44ef43698db20222141cb95112e4a04ac1886d0a2214cc11b8c048477287c1df8416845751cc1ed41d1a2ee16f2044c057002217ec0e882830112350467d822b1a4a219c44b876f10c220f43fa823b0b8617b49bf8d0b0c1a30ec97984ed15ca1104264902107e6020469e8bb305b246fa11dcd2511362004433880f047631cc3ae878107ee0da460983ef1766313c0f883f115c90da6897936305ae060424185bd063f0f5469e423b913620041b8889d1f86060416b93530b76120c685850f0eae34f2115ccfb0bba08ec5729167113608ac40788010e861c8c4e1878107ee0f6418f857704d50c7e08b8c1307de06a46278bb2847717744c7823b18e60fe41f98bb306d20c7c69e43698bba124c4f491d90b7a029439783690f010c7e315820d85b20832115c5dd131e219c44b889b101e20041158c730eba1e041fb833d08163f3c45e81e7063e313c1f78bb2863f0fdc4c78c1326c650fc0c082030be200c2115c371113a3f0c0c082d72aba120c2878d3d0c5621fa044c08919f200442fd822b0b86177469193e3077e4aec60883f10b9908ae04480110506074411587491a12148c26b85b907aa34ea115c08900ae074400883b918e208ac34c885b001209ec37487ad1a7616e423f83bf270e304416c83ef176108ae0448cf900220a0c11593e31d7108ae11585770af6270c3ad8d08845702544c483b918e21d743c0833d08163f3c45e822b00121bcc05f820311f508ae3cd876c811308ac0e886a7002217ec10a831f0bda0224a8c8cec811317b435394f71d7208c4390874b0e9247746328105011247ac60242158772085218fc22b002217ec02b81d1063e4dfc4ab85230eb620840a48990863f1a9c3c2831f0e421d0c391874b0e921e041fb83d1113653dc8ee88010462041404483d923d606049a98c0487a31e041e78c6503ba4d4a18fc6a71d7108ae00881d10d4e015c18f83e507a215dc4e1875d04550f962ee87430e8e1d243c08cf519da0fdc374852325e233da1e8c76d114e1e441e8431f80220c7c2bb857b13861d743ad83b918c90c7e008805703a217ec18f43d7879227aa18fc5dd0d4e226c44c94f71d7220043c887210e861c8c8ee878107ee4f641ec83d7063e0a840c082f90fae16f41eac47f25a50ca62ee83d4850707442fd8283065233e21eac9c30cde1cbc2ed432999f61a9c213428383a217ec19483d519d235042378d2327c60a0cac19281112e0414392886d0772194c1df8c71046247ac44943d5802217ec44b883d07aa33ac50f8d25110a11f423f91831a150f562fd889710da1a9c1dc83bf042a3ae41ea871f082e193210ad37f042a255a1eac6a7112e) (q (ReplayFast.packedGroup 6 0x1cdc29086d901b2449c08485a9938e0e5a2d2c6a51a51135e02e809d14ae28fc50986d912a6296a115c38700220f1c11580850b2e1692115c05d019f0fc44f5405d82ba279c0ae943f0b52033c1e48d2503da34bc39e81a702ba081c04e83ef1766459c1e2880f16ae017441086e50ede1f3c44d88011962263c0d38d19030e0d6c44e91a9020a31cc04085f5034252342b8822a80bb16a40d380cf079234bc692916710c207b439e815d013a00442668d0b2576555c1db85c31a3231cc36f93310db21d7402e40cf82ba50fc0ae83ef13ce16a40d380cf00221a2c0ae809d07922ecc6588d0b03da135c4b7875d0db21ab428e955d0bba1c8a356cd3d0dca069c68c85150d0633ac27e8c8501021ab42e1884c8e471b7c02ec05d0f011ab63ae87812922102c87d468390a61b322d4c15d287e0fc41e48ae489af06040c384d71a310f5e4738868813b1ab42eb87230d5a4834341809d07ae004444b886d0642051c0a481430f0a1a9c3a585a88f0b304c1dd8b572c8634dc9bb83eb07c916a619083690b511d2e202837d0eba270c3c083e70a9a4a74101935e8e471fa4356c3e901391a0e4f3809c8c0f04cc09285338a36540a04ec09d07ae0044356873d0a66181c6588d4115ca1a0c69288b11136215440085ab06421c8c68c90b30292342a391c51d24064854090812b088256c448e95c90f4634da2d5c12d240634640c390b3113a16ac6854683931e32c434585cd1a16346428a81870d8e226c2e18801113a1a0a303c53307ae00441dc83c70c0e26242eb8c710e962d52303c011013a0f5c29983b9078e0efc3b386ad0e461a9c3c283210292004404e83d70d5a14cc39183bf082e181a3c2c785025a480c39e88b110aa1e6c6348c67216647b4632479b825a47ac11887998a961e4e220900c8f0b04b44ae8b3b18aa1aae35591ea8ecf23ac5548acf157e1d2e1bb812d0d560e5a391c3bf078e1734391874b1312175c1cf8b548e970f1c1df85a50d161cf4353874b0eaf0c84603893b180a1d740c385152966170c073474b825a15142a58737088251441cb472392ba2fe41cf8b3a8b4b23ac554839f157d14ce00883d70d5a1cf404e81b112de50fc3ae83770a6632c452f8ae503da0f145ab83ef17660d2c2d2820727660fdc1d791811fae09ec00486bb1e560f4c77c45a599621a2c2e68d0b1a3214542d286c68d5b260c69784e70fd20c741e3812d23d62d3c355c24f04861a4e7e385448d0731cc3ae80e68b9b1474901955d0bba503a2d4c6a7077e1a0a278cae5077e0fa455f43d780220f5c2c984f1013a15dc2d4873d0b9a181c6a08d251a1607c4a6e92bb19d6170c2e28d190a3a476418f881c8c0f00442d483b9077e181c34186990262216c004889305ee04b4af991eb0d23050ca7746838d0654646844683a9ee3ae41188749180a183609691ea8c0f57144118eb88b9b2b9456d938f2a3116a604e8d2f1a5a2b7c68e831d0fd21cec0f8875d07de2eac1a592bb0b4b37d49d943d789e2167c1eb943f0022146c3ad896f036256a41bb84e70a66297c0f6916707de203c4458bb3189e0fdca5683af0d1a0022299c73d0d4e0f241f794b5142514c61fb805a87af02741eb44f18aee00442cb84e709e225bca1f83770eba1cf400881b10a62216c00486a707de09ec52f8bb3075e07b41a583f7276514c639e868b0a620fbc22245318792546452844f1813a00442cb83d787ae2b92273cd2f09c30f2452b44d78a3a5572261c291004d06ae1a581aa897f0d441ab80be895f1884adc83ce890702bc7fc4321aa360c8223ec0b101760812237cf3b1e863d0210dc21b095212bc70944278bd21e0204ec3ed01390da61df8416856334bc52b85831a0502761f8836906061fa4449801110b60024a1f83bf0d32027439982b1064102766a08011024e00242a483f308821ba41f28bb311ee0d2c04e9242825f04bc051436987e20044a1f9039241a0da42eb842707e60efc222d4b51765109e6098c052a32105ea0d8c08880f06cc40e43e5842a304a1ecc2d122920b321ead5f11a790c0e1818cb086d3004404283f1287d0bde39982b084df0b3427382d0842b08dc5d941b191f63502042d5f70d92049c2cb81ff0a96189430f8049097e021449740cf879234ba044c6ab0d3a2d42029c0831d1900460088cfb04de2ae2008c053011209bc3ee826f0112014c00885fb019e349460981b107da2b944da81f1272a43c4276818107620da20d8c011143e560ca0c89b523aa3462067c26f0362014c00885fb13be0fb444b8867114621841dc9467019e170c4578c3b1081051634e8840819f1b7ca278c6c8113014c00885fb042a09bc428937f07da0bdc6928ae5182626d491284071076170c4ca40538362004410a83d9011209bc067898f15ca304c4da83d51a1614441f284070b86177468c8145176608dc029844125221b6469e405389fa58bc264847f010216a402988570aee1f3c31281e7036d101ea27955087cb00446758a1f0a2214e441c9033076231cca2786d90b86177469e92a51a31033e1ec81b10bf6004410a826f019e13f420382f790ce22841df8c0507ca0bda203c59522e10f962bd946703ea590c60640cf912e20f41df8c01019e30140a481f487b309bca1f43d58bc645742ca84071866140c1018622836300440d88cfb07d2) (ReplayFast.packedGroup 6 0x3f1c39c484d815a5312424c51d0e71210e7e39596902b172439d889b108614442ac47b7aa1235b22ffcb5f0afe2d82295c2dd0a5914a61be83af0667100c8b043038a5214ac24f93db0b79085e00c87b680730c0c3b081b10e762134428887f0072212409683ef23d619c436f833310d2205201cc87f109a06c436f86e10072078c2ff40398606213443f885106ee06c436f86e30dc2212410b8e4107e21b5c09883e9078e220c199852916762d345548b4b07f600e2441c27f0ec20fc41bb8143028e4604013852d017e0a342de8005008e503424f421786ee1d841d781e1042d21fe43f81b10606170c36f83331c3247ec460487f90a20ddc3b081b1026221fc424812d0b2e32048f5854b0892148489389c68f9704cc3e5487f909a21fc2ce81b10dc61b840988857828e05cc42b487f836204c4b0586e10dc602fc480884890e721c42a28543089a1f6a438c51f1f8e1f6c22a854a8c7b18fc399863d0fb61512434c5190665215e8e280be8803130420084c490ab340c2bd8cf290a72d242bd8b4690930c0c42448518606559221cc83508725242426c303029221261e38841879227e23eec7bb0fb9208e3468151074a4b9484c480fac661512224c1310d32203a181c1b106060524a1f81490dbe1122407c4fd291e15cc8f147dd88be45a23b3c7330ada580a353c79d0a91119e027949e860706c436f8303287e112613d87610d32203a181c3bf03621b7c4118303180a11242bb857b0fba300a224c69903621b7c1df8303182a301413d84671046112437186e10ece1a6413d86d702621eb442085df0d4e4002420c5b90b760664a0547dd84f6050c09886990fb9169e2d3857b0b0629da411c27b0ec21a64411880f287d208e1df81b10ece0c0c1fb8c15180a30242e49092825f049c09747698a3a1da2407c37707d20ebcac581e1216222b23b3c76102621a644ed84e9028e1b8c05f86a7a91a0194778430384f61d840a181310d321d9a0d8c80f06061a9c0a481b0901f002442d880f06061a9c47d480f877e0c0c13d8761028604c434c88930ecf0ddc34187668cd703d40d144678a2a1d8433585cb0e6a119a3ffc5cb1c111f7617b8c810a8604ac9958ac9085a580a2abc0951b5d119e3a2960308ce155c4248e188faf42c41694031840600c23e5c125004d1e6e28882188f17160c2bd8a6c8cd7172c28a83af07ee53e22adc66b0ab51e1637a86f3017d1da61c5911686070f6c18143dd8fd60d9a181c7690e760c0c9fa83dc8efb03cc4e54767a656580c21b8ac88eaf0e04ade474b87922a5a391c3fb0b924872356c27504860b42341c24f051919e61df8c468bd30ee41e38b348b9b03e469f45af8a4a540a26dc4db07fd16aea648d3c87ff004418e8d45196234bc39e83ff18e50e7e2cb839e863b0044513831d00ee459ca8e454f8b2245a228cc7a10b8e172c68045178aee4c92278c2d9118912a62e3909488e304b49674417825a25ba1eec0111a6211c46a142a58dd61bb405f407780ee0fe41528c7487630b6401d438583e203f604180fc84731cf494b41459f46202a04ec2d91e0101760c385150d0500ee2408515030e0f742d74011847200ec697873d00ba297c04e8011070a304c0a283ed1a4a2b940f8889910de0fac1f283b118e6513c36c85c31a7a40ec969924309da11fc22084a9098233aa1c2c3e9047300ec697805d14be0274008841709e208e41fa8bb31962304c1b790391a161b7c69b8629070a143c5314239982632c41f983bb16ae0d6436f8d370642304c39e8d2515ca226c819898b131a052468590b31a3214741d8873d0ede0eec3e7889b1002219c43b8861112e07c41b786290ea61f2c7ed8231071a08e428c851721e206dc0c0808126620c6c2e182d7187644bc2a7878b0cf113c620b805d0076297c697809d0022349439e83f115ca07c4658886711362184819880107de2ecc2d585770b264aec68585c32aae1b7c68c8d370db220743148d3d08fe3bd220bc011013a017401d8a5f028b165c0a2898f034d07f60a281a6807700ec39d81fd0b9a50fc19083bf289e052460485c307da105c43c84f08b9b0fa401d41fd8076027400881fd0b2e05141f483210457390c0d341fd93ce00ea0d3c6e701e105162f489008077069c0a2803b002202742e6822b077e0fd481c8c05082e1d243be81fc8457051401d80110d16021411545cd834e00ec04e873b0b9a0efc43388a1038e105c3ff45cd80220fcc0a2803b0d1608ae2cb85cd0e760efc55f875717f1069e01d87e8828b50fc01dc1a7007608ac35680110f2e0f1c1dc809d07de04b439d889b113240cc43787230eba47ac118874b0ece05143c286df2166500c6824145927e0514338478592f605145a5476792ba051459d474b92fa05145a647238e76219c4508fbd28ce1b7c63646ad8022069c0968983063a0f1c3ae837723d62d3c127824309af202c0a189c6834f00ec11580110e76017452b83c712de27e43ae8a55113221bc0f88a3f11a6069c0a2810506b643c4529818110424cc426694f2828b0ddc8f58231049e090c7e3880b29c61ce2067c59f240500ee008805d019e04b401d8387013a0ee41e383f111d61d9c5678aa90aee164c8f58adb0462093c1218749101605142208946845708ac0d3809d00220fbc26b812d0b2e4b3c640854b0e5e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x197c012801910ae53a412d882d0192027c07284390a4a51e401191ef0e7625f438b84fb1fd61c041f480b9033a16fc3c486a511fa2eb4672808315c125f601c869912e618dc32f8441004a006442b94e904b620b407280c9087214948f7873b225a2fa427683e9230216fc3c486a5175a339425b8ae092e700e406480e50872149442b81310d321e2c39a872d0c7251e44b987170a061f441d749738072032421c80e50a4a215c34c897292e3140c27d916090af00e407280c9087214940988699089220d449784d50b3a0cc436d8493028e180442b452582621194a29804f0a4a008c218836720a514962329453009e18cc3b081310d324c1c3c5957104fe20d426a87ed0dae1b8418a91de887300e406480e502621a640a4814f02a210e4292802512f9149601c869901ca03240a4814f02a2149421c89710e2e25ce3c5863522a510e634c8449217e10e24b8c03901ca032434c813109fa25cca50897112fb006431b94e909b2096a4b8c0390192039429284fd0d321e2c4b98735294251e40a88503026205240a7897092e705442818131007214940a781490d32197c39a863928f225c63e888a48a4b1d8c34c863312ca074c29283a50e712596a29869912a61c5c18a86d708ca013c31986e102621e2caf0919909a9254e37186e10262140ca2b477dab021df2489c6990cc20a3448949478db6062a3fbc639050a016a289d2810a26144461487290a2614443fb8af4922704c4270489d878e279240accb70afe32e2123cd750afe359a072c039048e039440a882b8d3236d4098837704a23fbc33083970c6e1f2c7d94815a68e1a6401c80e51b6a04c440a882785b658b440d4815807203943ce814926fe53b407280390f3a1d141df8c031812052440a8c04904710b432f479d82621a643c7c37714311e2e32f91010cc10dce29e873881cb0dcc30880390d32039416d81312aca04b48f585cf82863f8a072c3730c22091c01c8373019204c4a498143028e173c39686370c72473407282590519039634c91ef02621e2c333879d238603923c5cfb3008603922e7c03906e6091c34c9493019219842e7825507d2521caf445cf80721a6432f94a10cc2051cae791ef01a203942c78ff7226a43ca072c17f0906082414280e50b9d1e265a28b5116a622bc5a5476782621a64333866108b24732123c0390ece091c3c48251287d1e2601c8619287d174609886990ba11d9e12383730c230f24308469d82621a648e689c70cbd186623980f323d518464fc86a514b1174601391cd0b4b113c32f455b9fc618dc26c447382621a64221c667089e474a123c03902621a64239844f08ae091c6da881a848f04c401c8473089e115c0a4844301921a642d2865b02863f8c0138619048e242c2ad85990d3205fc241902f0b9f4924ab145a582621a640a191d28ab73fac7fb871689f30f44264447380721a6432f813108e613860a191cc88e70dcc0a480390d32455c33384430b320324020804b02fe051cabc8208888704c434c82db08a6244c32f86390fb5037e2c980de87a3140427c80be86e700e409886990ec21194a298633009e0dcc221837300721194a2983d108e6013c09886990d1e47bc80e8367137111ce02786330ec204c434c8443009e18cc3b081310d32528422e842d1056368a1e8c37300721194a29804f0c661d840988699089e4c1cab8827f104d0dce01c846528a6013c31981310d320dcc0a483d088870b6c213d30704fe210a1e8c3d105b6146cacb43d18ec211748f785a103a611cc411857486e704c42329453009e113cab886330d321d849189567000a1d9a1b6d02b01ed0d263ae840b084d00e60088038836330cca4685030e2d00e6270889d00720db42d28131073e277a042c3ed010904563c5964d1ab9042e0858d5f0b0629ba085c5890af629ea069c511293101d61fd9420807318441e886110d3a33cc4a98d030af614444bf89811a6200e43d5836d0b4a06c439d869915be0f243f48a5706ee0fbc3418bab128e338cb0087132502226c42288c1020a0454085844307d20e5c2ad8ca904621e3c704837301a618242e885cf0f120d2403a49538c22052427348af8902522a34ec0391a5218460d8836d0b4a00e434c869d0c2234144578cf50af614441df83c92932303452c8ce507de1a0c4a3c83509fa1354497835d0922025c9cb461180721a7430888af877e28d2308c0390d3a33d40d8836d0e762b841df8c0d07de2eb4457844919ca111ca3a847f22fa184468948af8b2a22ba497c4fd189613521b6c01106d9045e08b8712918b1a6437381310bea1b94a4680bf0a021c5a1edd02b2acd0db644e8d1d113a34c427083db113a0f443b5814906da1d1c44e8d030b9232a456f83fb118919e642684ba89c3227427043db913a0f6a265ca8d0b0a29b21b6c89d00720db466583bf07d2311a1b6c89d007237743a28dcd07920fec54b84cb0ed619e41f88b0303e248743cb836c8997227401c8ddd1b9a0f2454b83fb1aee0efc62383f1160607c426581491b3524761e489ee920b0efc61648e78b9223160f8921c913b00e434e889d1a7122be1e48a58913b227401c869d077e0fa4606489d80721a7465583fb11271cec7914885804a006412f4883a662138c43445a58072022604485a5169d21fe8ff95b5266121a628e938890a3) (q (ReplayFast.packedGroup 6 0x1842015c2b9005600e40d881d3077e12ac31842b9807200ac05381b102621a642fa86e50dce58b4a4682db017e55c438b92e701c60b3c32d82d483a7146c0988633057106c61df80390056074c0d8833304a218c2199c1b103a600e401583bf0c62186441541b183a600e401583bf014e1cec09886990bea1b94a4688c503621c5c27682cf105647bc220911522f651642e185ed112e22d441e923883a700e401581310d3218cc13d956703a500ae0a4802b0c2106c609886990dca06c2167c1310d32197ca44814f23990ae63d1833308a20b3a0e9c1d30a52198c15c804305a112ae12891eb095620ac2a083b28c6330443508c0c8957094425545ff9f8e150a2edc5210a51149684887d8884f1b2480a40a7879200e421383bf0a4a029c3508a590f3a3032053c039014e109c1df81310d3230443c78a5c8baf047c8e645d18c6609ec2e88da28a4b109c01c86990ec209ec6d186330a4a17464118ac88adb208c29445258072109c29281490ada0f249a4456d814e052447d4535952235c42c58a728a63175c35083428a4b1a64319827b03a6559c292452984a60914013452582621a64a368db5292d144e7e381da82f305e430e4427814e095e12b842689571a6433344858c6e18e43e5443981e6055405c81e10fed109e3518b550d4a34d2189c7c70bfd095e01c86990c66197c3b08257085a22e41d28da284af1a6401c83130c66198412b954d0262009c07f9596805700ac189c31306ee00e43b081310d324bf4124923106a60d5607f89c686270d5401c86330ec21a641899053084e4c1a1aac03906aa18cc098869909b24bf21aac313007218cc3b0869906aa368c213c27f298d0d561899053007218cc0988353009e15b4acb4353807218cc199c6990cbd0c4e01c8633254d0b3e31984591085095613f881a839b13ac0bec47d0c4103961df863081a30f244fe40a7807203440f4803901ca029c068817d039a1a6416d81312a9a3f1c30881db8fb632020e6c17d02621a64aa68fc705b60732068c0a700720324072869901a21c5c0ed835d04aa096e05d84eb183d095634c817d05b604c46da80270e2e0d74860825483b7039434c803901a2430438b8131014e0b6c0be957106be40bc31086250b22165ca89851d246218420bec01508b205f43b340d180721a6405382db01ca04c428184fb01a236d4b16802703b61b7412ac14b017d076e01c80e50192029c28184fb01a213f4415869905b658b40988db51f8e076c0138255190201a40a581310d320b3a12ac4fb21d2140c09880f504aa2fb41fa425586660fd20edc131039b18ccacb40d181ca13f401c80c909da1a6405382db026203440e684410cbe199c0be87330c72467c3e58548839b1cec0e681db096e566c58b41db968a1a9467241cd95521a94570417d8d320b6c098865f0e661cb435340d189f6140c34c82db02621d8423294530c66013c37180bf02a2109a053c03901921a6405381cd0072039405380c902621a640be82551056096c129809f03b61c5c860835d06260d4c8ab86db01a20a7a1a9c03901ca0324053817d03b60c4c12d869904aa094c41583530cbe110480e876b0d32430438080bb02aa47bc21c869921821c04275862086a700e409891cd028650fa189c25b014e1a6401c80e503b61c5c064817d24ee0d7412a81310ec60c4c36d8529290d0c4e3b180a70d3200e407281db218203240be8255105647bc38084e909d60c4a0edc03901920394053817d04aa096c129809f0d3236d4098850303b60d4c8ab9487053e40741be869d0d32051c1d688ac86a71dac01c80e50192029c0be82550d32096c129809f03b60d4c27d95ad0e0202e413c8355203a0554169817502e243ca1aac05b0cbd0d4e27d850302621a640a4815100d20b3eb2780be83b713ec01c8253105604c434c8355291a0544167865f01a303440ed42cf8296473212dc03901ca0324053817d04aa1a6433391b129d2010c12d8717059e13ecb03425b8072039406480a702fa0954415825b06a61dac34c91b117d21a64333901d01760554275844123de188421cc1730bb62ae494094192b850d4e07280a7007203240be869923622fa427582550cc2199c88a872d105647bc189d3eb287d096e34c8039014e0d541ae866701ca03240be825510560344966813109f602fc0a881db826212140a381db0f52167442c42558d3236d40988835031e24bc1ae85d102960a7a0bec6990ec21194319827b0d1e113c4b29306814f1a6412d80a70e2e0c4c07286990072029c12d80c9087205f4ac8949b2a9a51e48f786670cc246c4220911517d213ac1f78255095614c4a8e883b0a69095639693eb1371029e072825b0072032434c843902fa5534a3c91ef09f60d4c053823104aa095c2928441203a5724a4d83eb005656c425585128a4b04c434c865f22ae1cb48e695ad2a95029eaa686672362029a1a9c25b06260d4a255d49b10a615ecaf6435381ca13ec098825b06a600e40648699087205f4aa694790cc2078402d417d80721a648f7954d02621d8423294530c664074027878b105a10b4a248da309561c5c4a995b102f912aeb3b8038887320d427e8439095613945f48313236112ae27e8317098910e627e84aa84b700e434c885712e6009400c94e904b610e41f49486887300e434c89730c6e) (ReplayFast.packedGroup 6 0x26ea56fc2ed000d12c65798d6b197a351c2588d6495bb126cad847c99b0e2a8c5878dc90f92335a33ecd591b0e2c3c6f0867d1b592af60858abc818b361c64d8b0f1b92031466b4ad99b62356c6f18d890cfa2c4256ad5831aca36245798d6b0d8e32f2569ce310275276697492df13b12b3e320900f0dfd2b3624886d495974ddc54c4ac5a83e16ea561ca9d1b02161c6e8493d96122a746c0893d1b852b062238d86957b370c93d8d808fbb2c3c6c38dc919ae2a8c1918dd4852b3dcc14a8f9c8a9f16442a788b90fb92ae639e835a95534a1c87e46a78e7642ac64a429b9c0e0a6c3534a97867a458254ac6c122ad137626e850895231504827456d95ca33ac67d8a5f0ada2eca547cb7b16862d9c55a8a0d06462e02546ca4f171d2a2e5a38b5716b22d2c8188b4c80073e7478d8f891f523ba40018eb2926f137c3b548f1926e23c2541c2490c6616be9dd85af004d29fe0c585a291c718ec4714a739c72392c17c8e4494db1b043304a6b8c6610e2178c2f1045d29866a08ceb09de34920dcc6390cc9067e0dc819f2b72189252ec6db093929665308a5f142e296252dd09d17bd282e05a9056930f0b2415e935c92f70c24ae4908892eb283450594f714090a8e15191631c6a0a5c7ac42a39ede0a8c7a5495d809a0ae2491c04d08c123ae4c3897512ba248c4758e7912f5295e52b82950536391a52bce3d055a3dba52ad255087d1e86a268d3c8557560c6c2423f8046006409b405f80be0aac11f452f855a0a9c14d8f488a3314643d0852f1a4d294e39a843e94a3509cad28780949f2d742408b7a949b2a946eb81ef1621292e16c8bba94870cc437d45618ac210fa520c11109a71a6c31484d291a7588446940dda6065a1c22995e72762011c405966b012e02c406e84a5204528fea4784fd2c5e07648434a35a3c613f451a81d921f519d631693c50aa219d20d3c349255e069a51ec349147217740e884e5093e015c011819c9473101421449a786921bcc37a8fcf134e02fa51ac4fd0912523a4cbc51d132e10bc2df4a3386fa1f54ab8497fa46625ae9959596929f004460a432184d63ae20d8c73b06420fbc433888b03620ee418e897e836325ac0d883b92a3617a44a780ec9463417404b84ff0c4928ae0c391fc944f061caf14a23ad0e4c0c8f281210256473250cc251240a47da0d8c1b10641284e3a4857f1d7124c649883968cc75a1c0968662914713bc7e2471991461c622cac595146527ce8f1905d12c927be5de857b178927ae6be857b1b411ebe31987ae93cf30142bd8c028fc330ec3f093848eb31d641f1873893b715ec75c49b584a203b47ee8013003e4abc22e499f8d72169426a883509ca523425281fb0bbe5242076c0ed04a21cd4649466388a612144aa86630a9126662d28fe30885265e28e95a72661265631988e293234bec33349898b42456a4c1c4512af50db61b6813693031dac26f847d210925fe5cc94ad18e125f60088cfc865b0cb4144497384a23f72171cfc705c622ea242d1e52d0e1214981469f8e824502044c0890d3d107600e841c87c71cc41f1496589fa13223c1c4310f0525860088d308b4b18dc2d249558a3e53fa38cc73d112d09ae38c826a8f6b1ccc3da4953894e1032236c73d08d9107600b841c86c7148c1b14913abfa2582085c10b2c3d23f602293b08b1323f42bd8589148523f65208583196d23ee049804d2761220e434849f017604fc441435186a20b321f1c73707c655720ebd15d2226075cadc9084918b02ec43f485993e63ce226dc9b309b5215e39c88b90a7e3eca421c45f0a9520b628d92b10f760494a81409181220142409c0b5102520ae686857b19f9136e26d801107d20ddc3b0827b10470ebc3fbc1e103191f662bb85450f511f1e39b94ff06f21f2c148957a82bf3c6c7748f4702be395a0e7c1cf0f011ede28f87ca8f1309dc3c447af8eb21fb23c7c51f1fc51b1e28a85cb0d8d1e2e011849e8f130b8c11745678ace358c2c48a7e8ed746f48ae46fd9af215ec6ce46e389be1bf2123c2470b0a3662143c28705a51b26041818724791a9e6ec8e771c1e3bb2352cd930f6d059e0b385c71b291a8e6be858915351a866c18589153d132e4aa84ca8d1f111c3d746198e664e2218ec31d0d4200ac09886990c3209443308735143225ba30cc61907721a3a350c31d005606c22b6c0830ad91a3e0158b350d4a31b230cc31d0056136c30c85e88cc714847f143e38bba0f8c3c046319f8e032a30cc6992a55173631290d50c3d15b6088800089570dc41d841978fd6065c2df431d8056546a0d8c3e9063900e699585cc805700e42b681b1095600aa308c1e30bf117b637383490b2e03c21b9c65b06e515b60d880390d3200ac1bb82510f3a0e5c1f88fef009a14c60798136805700aca1f438181620d92053c33105a500ae01c80a7036200ac1c085308a530d5c03282d4870304c41c0825309c20e0434c8db50eba04c432f8143138e0e94294840b03c61e02294c6e502621a64619948d2bfd0e0637286e702621a644af8353828e02fa199c1d30cbd095e1c0856c8057029c0d880390d321d7413d802b03a60d4a0d8c1b104ad0b3e377849c857303dc09b41d38c66368c2169306836355940d88131014e00e436f875d049209641bb869d0046173c30841b1aaca00e405386df1226))) (q (ReplayFast.packedGroup 6 0x105459c803887ff00bc1f486e111ee003c01783e9072a04a41ff89338d7253a2494d21122ca009445948f787d200bc007812d0dc11f1e59c88328ecb3fdc5a546e18d1a0ffa007c02f001e2fd4346c25119261cd41cb44cda3a23e0a007c02f001e0e54266804d17ea19e635c8db513d916be11f89228a6722644948bd6899b00bc1f483951fba0ffa021c57722d21332007c02f0d6e0fa41f783f10dae003c299804317d60944127845b08c210bc26a4533836224cc20785a1040e255c4a88b011e69003e00780430cf20fa4299825107fd14ce9588391872e05361bd815680870fa401786b71fde0ffa007c02f0d6e14cc007804321d62fbc034400f8a6619e41f883e9081e00bc0d8893302260e742a28dbb0b3e1adc0078243049e0e444e385af029a1b8434682d28dc31b84a46400f8a6619e41f883e9081e0fbc01786d7036224cc089839d040e51b447b839706f61f1c21a92cd166e003a33cc393072a013429f86788a670fa40d88933081e0fc42998113106514ce01786b707d20e4c1ca812502660f6413b8939041a14cc2cf4687a7da0cec5e045ff83b2081431245d992621524121824f16690cee3218ace841b04cc2ff402f86760fa403b8b6107de0ffc128802f036234f469b8bb318e632c4316820c8ac7189c582447b9fe60b2a19dc3e916c20ffc12883090ded06160c2847a865744fc19d845a84e74c3421a41c197ce2e920a9c4591305029e343804d132610bc312862108ba05ec24485d90b3900be1f783e902a618d401783970e6e1cc41bc837b183500be0a9863516c200bc1f783e9014e42242d18bb707023f5c26f84eb05961a1c31040a7809a0e4c0a98635014e2d8401783ef07e20fa4217845d0972070434386250c4205ec2ce856312b9070631a832b0382001c139822e865718d4aa28c0915bd054e0538b6107de0fa435d845b17ca0e5c5e28922814f2d8401783ef07d2029c0a986bb1c62114c22c84512af60e5c29f8aa90f961ce41128765065629fa053cb61005e0fbc5f283971552029a5f2c3ef07d21cd41bc8adf015e2f925f1d1cd0cc92d861f489b307fd2aa609685410d0e2f8a47bc07f072e1f1c4624833873a1522353c63b0dda493c36a4681991a0edc54c46799c821a041ec45fd91ee1952285cccd05b22f5219dc4610e5a0b9a0cbc49323b2065caee8678805f0cec0174417966a15221dcc45f1f4657243208bc0867709445fa402f97ee0fbc017839707d21cc439b873506f20dec60e40ad8f1a2254034805f098a02b4058884d089a14fc09f8e7c80bf1e3444a84c8805f2aa41f483ef005e06c45b0402f95522fc41c98417250e0fa420783ef07e22fd432391b10c6a0c2422b844f00ee30940ae811f004e083c19d822f05d21a9c017959d266e103c11282cb0b463fcc581850b092617f479983b91a4900be1c3828b1ec200bc7278687059243ca017c02f00bd1a9e1f88aa9082e4a1c1f483ef17e22fd41848457089e04148d886990882309408f80270c6a15dc0bd82250b46124cac186a710650cee7e0833a984b18d420782070b42255c2158adf066243ca554cbf1082e04b42428133024a1aec1ec8fc10dee0cee554833b000d308e7ea8365183f03a4264441787d2105c5f586f6918b48a4ab588c526e1105e20b839706f60de439a87310e6e0fa41f78c1d87fe306e8d886b5061255145a68adf0086302619882ca97ff55145a68bfb80c60b2a20bc41717ef2fc437b4bf587d20ffa20bc3e907de2fc420b83ff0c6a0c24026845d294210bc5e04225817a02c40038365044a0b2a5f8c3e917d751b41ff4be197c232d221bc437201e532a5f4cd8924ea36025f3cf7d1ebe0bf47544be5870255141664be3912a18925f0cc79176a4bfc6ab4bd784263792525cd85149632f2529c73714a52f1e1288308978b1904173c2e715992f062d180bd15bd2ede05780b10dfd2b3e37b90fd016a2b3a5d8c867201a23045ce48b38c8255f21c0c33106c90a1eac18c7a814f0a1c19d80a6850f1bfc1c082868a0f141c4598baf80ca05fa3b9c5190ee520ce6b988331ad6171c6c44bad80160b4a5d5c49b087d20ce6b98af31b1220cc63d4ba99ae6361c2778d46974b39347548f0b21692e8e2cc937f0bee06ec7d340d3912e508c0694b9d999a378c6d38dda918f532480688c719ed23de92188f6865b0b5419682d097331cf444b886d244e34e2069cd851aae034c6d54b9585be1b525bfc93505b225b25b0cc731a8a33ec6588bb3258e34f25a9ccc32bea2f0a5a6c3092b92245224ac955004656c424a9370822725040894b4b858e0194ab94b4795462a74b138a98967b36c46c4879b16212c060f68b00966f39ec5804859840e3f2c42c4af7817202b457b4b358e6638c47e34b319f063e3c17d8eac965f18a45824b2d876e31e2593c6010c3d26f65928aea8ac31b5437682ec894326f431084a10ac126f6b0889bc92a3255c50d8a4914762a847008950801f06c45248a3b06e206c40078a1b14922a64550873d22752c9665a8c7909e63532582c73d285d008e0118adc960702e4056836496030f24568c3b715a12bde1b2966080bb2a844f88a811512292454c8a6500ba286a576cbcb0e252b8e32a9227088e354a4ded4bd087d19f65ee867d154526c64d8857b1379252e3ea894a95c3247c4d789cd0af2) (q (ReplayFast.packedGroup 6 0x4b9c2a1833b08662f94322420d873a02544698167041a090c1278fc7012a15dc1ca85448f3302cc0aa420d812a0e745fa816723d604cc5f288d317ea02542bb816707e20e748f583e9026604943cc8011041a1aec79b8bd7155209e416a8b0306ca544c3a847998a3a4854ad88be52b911bf60928133004e22e4106439d97ea059c04a857706ee1a0c09683970486152c2a284310a420e7480795c9016a15dc2a2873300fa1b5437d46a58aee1e620b3c4db02cd1a8e1bb83af23d60fa48588c248d43423ca5c8ea28b0b1f5432292e48ad715ac09c416782ce004437b456799f215ec684426f8d760b52123cb032bb242c402d822e84771d7420490a682cf0fa45fa802b012a08ec0b3824706ee09bc29ac243049e2b4c0a7833a84df2fd401580950476059c123857723d60fc4137814f026e05443a885c30a6a013401f86bb181209e416845358e76219c46085350d4238241e48a468a6b1cec44b886d10ce23041e493c50d46299c53b844725ed14362b5875084df1cec29a94b51429091e2d38589111a159c085850d1b4d059e1238243046209bc5fa8683047602542bb802b0292050c19d81671c622b7ca7780b9017a0b9c300861d09da1cec43388c111161a9437e89eb173e1612352c73b112e21b4913858515c635fa2c2c73b10ce222c9078fc5083227bc5e49421177d091e5fa8683047647ac08f833b146e2b7c13a86bb05a20b34032838082cf1eac39d82470b0a1a948b383fb1182497c0b39094946f09e419893e484df2fd411d826f0d060fc40a1833b1c62177e12187eb15ba53ba137cbf5047605241f88683012a15dc1bb91eb023e0cec718858d0e5e56c424984990936009c13a822f05d24dfc35d866f0bbe09ba2c6c7ed04ea2ccc117423b847602542bb8bf507e216344db8a258692178c3a849b7805614d450a8a37099524b63ae857713862084988423b812a2fd4341823b136e090c118875d00560ddc0a18c1d00fa01fc36a862702921cec58288670dfa289449649b78d060fc41bb91eb023e05243ae89b721fa307439c80251ffd26de015873b00fa01fc05580b50daa0d943138c2504ce26b43a394410ced26b64d6857b136d309699b82ca983b43f40138aef0daa2f9e37882ec84771a0c1f883750475025626d83e917ea00ac5f38231012a1d2a5e0c7390a9210cc322409597ea02545f382311781306e096841702861a1a0cbc93f0a3a008c0138797102a065c7d14be797ea02541f88011005647ac082812d17ce2a7a604c05f18460b52585cbd30c8a009c39c853f16712a7e39d8eb90df21d1c5858cd31b8a2a7c0f6835a97cf30245fa809523d604b409983f106ee24fc60d87d517cd306e434802b11062bbc3a18eb898132fd404a91eb024a04cc008802b06ee0cec9738ab697ef47ac096813305ce2f9a55bc7ab1d7107ce0f98ab697e30e744058739205616a25f7c51d10922fbca2e938897df24fc42491ff2056271a5f5d1eb025a04cc3ae83f106ee2f4c5f3c7cb17cb09d45ebc6bb07b12f4e2268aef01412f0601587971781135e3ae84d697832ee475c87490e8e366a53dca7b1d712e963ae8ba3a1fa1ce4b2282751f8d22fe49f88be812b0fc404a4b9f9b4e52b45cf474b97723ae43a3874a94f71d1c3a483c914f52d8638f8b0496970ddc2ea8493072e090c5ca87332302479a46ec73b0df2225c75c883d0e8e371454f8d8311ba2c2a04ac4db012a2fd4537c02b0e76219c45092e90eda1d2c38f8721160a08c48f5810507921c4c5374af18c5219da4f4c59d050502561f4809492c313ac2d1409589b602545fa81490c9f1eac2cac02b1d71025626d809484d701842604095967a1dc4135896117ea00ac39d92e90eda1c7c39080950e92219c44b888b10da20f42ca82310c9e52b45e94595a3d6041429b8d5f135a16524b0cbf500560ddc39d886711424ba43b6871f0e42225c3b7886d107a1f3c4748105072e08c4327896091d314dc5788d69197623a46b7437593d210a2135cbf5104200ac39d8b3d25d21db438f8749112e366c6af886d0c9e0dd41354b3d8e7642aa567c143159d2cde3f58196885310a41a485dd081246940e84a218d060ddc0a189a293d31d741bb83490bba4aa44f481d10fda4d5c121962288cf170c9c943018602119a40ac39f025a01f403f967919011d661f1899b13860e5c39791792ab9161640a857b0b0a32fa233c5dd13d2147401185bb0eb21aec233887f827e45e4adc88bc88cf47fc43f912708be02e4581828908cd0c062ee89e90602288463e4ab783da2ada580c2d915412b661db8a1a836706ccb2049ed83da07cc57f45ad9bbe35446ed8de30b5a36f24dacb0d21e2374a4c9d27b0a76111c6a648bfa1fa2122407c543101e22fa4c1cceb090234624a8c73f296924e631a822f12f5143628694ac8327064c87e4909958624f247bcdb1154a36242be875e902f18fc3c4475f967a2a92370c57d0f35103e6c28bbb197a4bfc63d43ff82222eea1c9caa516222f7c0f68ad884ef2a646bd8dbd199a3efc58340398a8a47b43979506805f231440b400f801e00bc47b8039136a2fd203bc4fd0992242425d4039805e0fa4370800f02da0e54017803917ea1ae46da832c80730fa41f8802f11ee0e5403b800f0252047c1c983ff081e1adc4d982d1036209dc4a58ba30ebe) (ReplayFast.packedGroup 6 0x235ca468275106a20dc15d91ea90872b1c1784837826604945854115825a47ac4aa869080ef0254021819717ea24042bb937f09fa478c38a811503fe080c341809700ed1c561f8828301b1169e38a82ca89cf0ac4abc8076856355e404b404397ea0ddc273801105621d8c28d87970a9e169c2bb85452c5615dc37e91270085153e3b1854e8b4f00ac37c8eb90e8e34e2158c90117ea139c2bb8837032e234c158802b0b4e090c1278fc71085169e4808bf509ce15dc41b8197056200ac2d3872f1087150c220873b2cbe084c69945a797ea139c8f58125120215dc41b83770b4e56f241bc683025a151428f88428b4f15dc5fa827506ee47ac46986fc8b1300ac53d456ba5ca51748be44e797ea20dc0cb856b0462052401588c709cd04562bb888d0b1229c42d381150c3a0fec16c85c320cd24065fa80110c9d23a613c82b72099235e3ae860520561d5a2b5c01117ea47ac082837707e2065c01588370ec61a8c13a8363029208fc32295a9153e15dc2b5895686c74b94a2e8362906f065c0088bf500561eac41b88d7173d20de3d5873b156e2154415952f289a226c44c8fc9106e21bc4d58675115e337246bcbf5032e0fc400887ab11ae00ac474892910aa20aca26873b113622647e4887510de26ac50b92d50b8611fc48081d093573394b338cf4925316545fa48e995ce2fd246ec8130fd60e7246bc02b1429216639d865191623ae43e6883f0e421d1c474450782da0b42139c6452779065e1f48273032e299c12782430462004404a8bf50a0e1dcc15b82bb07e21f641ca883506ee2b4c313802b23da4c042bb8441029e29dc40989d910b2228443586512d16274a3ecc77305760adc41a8279049e0ddc1218ad30e661c5c494945915c6078c1e8450784e6065c533824f048602545fa8507166a205400d81250a8a1f642cf88350db6052ca4648158f3229da3ecca6705762fd4015801114ce08c40cb8243049e141c59a809504e61f643e384410dba0bb440a83c90f561db4450889f10d63f2432a8a9b14f229143ff8a84902b02941ce805a8d9f13f48108a3e84e70fa45338243049e09cc367809484e72fd40088a6704e6141c3b9c24f04860ddc3b18ad3075e19040a7881329dd09ce1f48a6704e6025412782430d9f0e5420b845f1f46235a139c3e914ce0aec15b8bf504f2065c12782430462004404a802b06ee141c569862707e21c5c36d86cf125209cc0a8850322fa02fc58289ab11b909ce39994592986053c13990ba8a0f2f5c0cbca67049e090c008809517ea00ac1f881490f56141c59983e9025a205459a87c70a8a065c2bb876d1142229c44f886b10f63f243b9814314ee2c9c7184773888208c413382b705761c5c7f387732afa189c32886771bb92cce2838bf514ce0fa4127824312ed2c9e409805a92ef2b8c0a18a768a0f2fd40a48a67049e090c04a850707d204b420b88b388be3e8cae488b28a0f299c1ca85068ecb1fac5d5450780221eac5fa83f114ce02541f486db0a0e2ccc4bb876515ce051c8028b2692ef25dc3878bac92ef00ac4bb4b3387e225e612788d50286177a4bbc73b10ce3ae4460857710564dfca9e8e1891af4fb4459450787d2299c12180950dba0bb436d8bf507e249ac008802b056e0aec08d8717166605fc283820311ae5524877897712f215ec0014b338f562b9e0158bf294cf02545fa837723d60fc45338ae717ca1d8c6048133024a2f4c0f5807900fe02ac2628069166530261bb83f123d622542158763181201fc367813b12ba01142644be595ce299c5fa837707e20fa48f58011012a2f9409981250f3230a453b90fd04ea08bc1ec924d0e221c3c613c2cb0f1a1312604c4c50982011489f4ae794ce2fd48f5810506ee0fc41f480110056309c3b18ae70266049428d92e7117e190454f857726d92b9e5fa8c2714ce0ddc1f883e923d6004404a842b185a30bc5738895912a2cca573c6db047e58fc082802b0e764cdc0a8814f026e004c14f948d12be03ac9b981e7181215dc9f085c310ce22c446087cd0f622b9c65990491a3530ce0a8818c985f56a4abe86db1ee130b697286cf06c51a8e1bb83f121861a8a614d1eb024a04cc87e837707e20fa428e80230f9609d411782e91855309e5fa91eb17ca0494099801114ce1e6487e8377005630a401282752c8a1cbc613936c98570e7445281e323024cc2614cbf523d62f9409281330022299c3cc90fd012a0fa40158b35004e55f42178543184f15dc55b4c09820a2a7a5f2ca6717af2fd4008802b177d2f263999181135216ea5dfc7ab0f523ae25cfc7a90b29299e5fa814914cd1186926846109812b8e00f8461167129de87e82e7004d299e00883e9012a2fd41bb91eb07e21a0c096811f09361eac571827514ee00ac53386db148d2b8e00887ab07d202545fa837723d60fc4341812d023e126c01586db15c602cc3008a67266e2cce387800b05a92b8e4f586db0f56126c0158027064e2bbc1d68a4714ce29de387800b0599299e0bc8a14948f051c3004a15a6fe3ae20bcc1790c4127ae7eb95d51849126e46a90fd0b1a1cbc9c4849b0932009c13a9337028e5234165439da81658142dd420d804e126c19341678db2003a04ac4db17ea059c04a8577073a0044106851b0a8a0e544f549ef803e191497349eb8a361514092813306ee)))) (q (q (ReplayFast.packedGroup 6 0x6aa0b3c3ef072e090c128824f0eba20cc7d18c1c828b1d740218349028a02ac47f893513c20d941028131035505160a28c1c827325141cb400187de0e5c000825102722942000d26b04a208c402181670bf6225c436895915a20004a7241398dde04e2383ca991b7a35ec1a7870692b32a8c5658a9c90132bb444d8d6b1b0a351c6c0887529610dc61b88a3a8d1f0edc63d446d98be32345cd8c870d9a32621b8ca4906e21a3a207cc7b1ad635946c08d7b197a103ca878371101211b248fd00b0eab194c92186291bc91a3e51d8a65153a2a0453a87550c52144434748c594ca2a745408a8915262a8428a85c50eed20ae56c8b9a8f1726f41038ad10b7327b407e43ff965a2b444f68e8d1d92020c1ff43038bba11f418180570b721e2c9ed4001822200040ee80831649073e30b81ce8fbf2aec5868b092a1a2c1a33ecb0f03da19f2327cb090d362c1a1c2ca1b14ca27c41c28a92899b47fc2ee864e895737a46ac8c9b1b5a2f745878dc90956335a24bc3f9099904e6397872d0272152436a845f092e062a377c72f0a92449c5f34613804e02d4b3a9616869f35ec2c38dce813302641a7862483cb07943098bd08caf2f6c1098bd48c9f231440e458d8e1e1882279c76b22ba02ec88944d3976a2f645dd84d317a9136e50d8bb515762eecaba8a4117a912f67d98bc689172f1c49c94a117cd089647f88df12da256c27989c483bb2e8450d8b9b157613cc5e640c58fbe031209cc72d0032005c37886ef05da127436a40a7834207740ef878080870fbc26d804304a206c48f583e907e2089409c84850cae029c4b98fef0cca2ce4399872d0c6e24949c486a3091609e498d839d230203cc2dd91cd051a01145e490bf099257ac9ee82c192ae43ca053c6570086094409c8485044a06c41bb83f107d247ac015804d0582047c0a480a70d72257c076892f012e01f44a0891e814f113c026802b0f56029c123c733145e4732053c04d00561eac327937f1056159c053872f0b1a01ec03f9285135a16f427685c326f1029e0268a2f2712009c25e80a704ea091c16547ab8f563ae4a97882b0ace1ceca5a88b70b962e9a160c0430272094416081b08caf010c1288139090a08940d8837707e247ac3ae823b0cae25cca328c232c2e031c6124925a76201140308097098202c49fb465783620894021825107d20ddc3ae856f027212148f583f10056013422e86570d72257c0768097255e25040a4891f80f6247c2cc8f1b1ed63e247598f4705fa41ba32bc04304a206c48f5802b044a04e41f483770eba15bc22e811f089e0134220823b090a04141f881490ca2195c8e6807901560d9400689251d7e560a328c75d0e7214b421492872c46009a22ec251058347ac026848507e214c209cc225008606c412883f107d247ac328866528ca1ccc31b81390d06047c0138a2f11d504e6021825103620fa4112865128ca0bcc332872d1fde11748f583f12c7e04144ac86a326360b0409c89d9a30210f209cc02b0e762efc54f857712ae358409c8e0b1136170c7e4816914b1256631b888313b119460218251036211748f583770ca204b4026802b0e7645ac49987430ec6285475c882b0ace4a7c2bb861d0b8622da328c04304a206c48f583f1209e010c12881b123d6013411283e908ba04141bb83f108a204942a0888313a600ac64992e709ba3cdc54f44dd80ee544c26e85fe88bb08940218251036247ac1bb83f107d21d7411d845d12e61994b0b840b12b2212c3288683023e274a328c225008609440d883e908ba47ac3ae8377047625ccb0b840b12b2212ca328665020a0fc4015873b13de285c1d38c2506ca3fcc074908512ae194250bc02b0f5229ea4f7c63713b323ac3e5445d83620ddc021875d117209448f5804d044a0fa41f8845d11720134092853f11061ce44e9c8eb239908960218251036247ac1bb83f107d259b45e38635236601343a88485089e24a43ae87631356047c53b8275045e05b417482250dfd26ae2158adf12f702e44b44929809a1ce415c80f714ee09d40a48c25045e14b41c0931501d241123a8c25123d62f1c02683f107d21d44096811f294227ac4bd475186ee09448f58bc70c6a215c3ae804d236659b41f8904f185211443e58a7f016201a4112466f88a21f2a2d9c1531f49161645c9308832f1cdc3988915085e0f8c24e95d301760f3a07cc04d0c6a59b4a50901d01f22d3204ac75b072e1cdc41089150dde062a03bc66f01761d42021c4db07d2065c5fa8377012a010c03b85850b6600744f74901804e53bc13a85a70d5916ce2d9812502660f441f8876306ee1aac012883691a7562c1d746ab8ec60ddc013827518660eba2d9c95511a50f461f8876306ee1b9c37285f510420f6c9e980bf291a0f4426284c10f1a022c226802729de16ca2c2c3f100ee010c0cb8bf50d5622343b183770b0a47ac4698901049e2bec45c806e8b0b08fc21585af0b0a053c9d88045026d24063b1837711a62bec20048d3a3d60f6ca7748c78ec60ddc37386e50bea20849e9840107a222360098ae28d572fd40a48076873f0f442604077812a010c0cb8bf500ee0fc448085770d5613f4957888d23c607641cf957904091aae2bb83f106ee3cdc09691eb0a8a1aac397894102fe046c1d7801110252236957839f07e20ddc3ae83490dca) (q (ReplayFast.packedGroup 6 0xee2000c3ef000220840144077840e255c2d0815713da3cea014c0010052010c36c82bd00ee004204ac37723d6090c5e040778eb6094434689730d72324c0268db50e6a19bc8b5403b80ee055a014c011012a00ec01480010eb6010c12880c506ee08ec8f58821020a58fcb0b83f70292081c3ee85a112ae055c4f68df903ca444462740c5800220840628251008600a401d80950a0a000415e81d70252047c8e68287004a14140eb816d01f10a1e128946e83af58fc08282070b42255c11f904f02ae128c4f6846f13790316000882104a20e5c39a86610002199488a86990e6e0254021875b03ae15d42e180cf0189075e12883970e6a000401d837901f202541bd875b00521cdc332911502ea262207cc75b2a8a2bdc16583cf0be6290a063c2510c6e18e43e591ea812b0004410803b0022010c15e851b04a202540928133239a16cc3324095872e054c2a440778bf61f74383890910ce22c444c84db0d3618a4445883f10de3f1403b8ba90b0e0a646a740779326134c5d48fc48077000401d80110eb6094431a8bc701f2025201dc001002218d45e3966d0b6500a600085e3005213cc3b58937029205f2014c0c703ae00061f7803b00520004096812900220944499403b870a0004014812d023e04a401d875d06ee010c008916b04a20a2433282bd239900ee03b8043070a0004014812d023e04a4082937f0022094401d8273050e0a26425866500f64732143c44122d60a1cac1836b1b0a360465e8a4b0c5a0fe41cd42738e5e1cb433293892942572203bc029070a00040218077147a0af43ae8377023e04b4094916b002209445f1407780860e140008029025a047c094810500ee0af425582cf04a247341398665088245ac01d836b0f420a2431684b1076f1cfc1d8cbcb27990a261448cd084e709440218273240d0e161f780c707090e466cf8d7b244a373a1c2c0010052047c09681290022094431a8bc7097a52842189545169a1cc424540778bba0ca443f85bb0e5e01da1b8cac11ab10cb64588899107e21bc32987250c5214e46c0402980520c0e1bb91f70021032e2858dde805300a4065830300210c6628e802f23fd0c0e12891f70e6e1cd41bd86652b620c06217947e8197032c17ec68d00210a265848da51b8635541d88bd8819700a41f7804301960a24167c5fb0956103c3ef889b100221d45f0846d059e111c9e78cd10632370a167cddf199a4bfc5ea428981960fbc014804304a247dc25587350cc209ce34c80ce832f360431684b0819f2ecc4a88cfa819700a41f78043057a004412891f702a624c2014c3ef0052031e3a8801080a736946c085791ba100a6008805307de0004128863523662f1c8d891f7032e528480e87370e6216645ff8381059200a2029c011178e59b40a991f68003033c00080cb00a60ddc3ae8139047e10ac13986e5093e0a2446b836d002a031c15f428984a218646494273819600040298a3d06ee1d7406781390b364c44021810507de58fc0ab82070ade004412889ed1bf23ca47468f1f05fa079209cc88315de21a2067c0cb0002014c51e82070eba0ddc02191eb048609441278bef11ae0adc496859b2cf643cc3f6840b087a40ac0ce4053819e010c09c82732622166c1f78207020a58fc0ab882b15a22cb44f6805284e7033c0658139000214744418125026621a401295c927f9055e10383848273033c06580010606266c2ce8303117a177444181332662009443f813f01720a241ca870f07b101de2ee8076819f0fbc06580430272081c06793110b3609cc340837107fe027c00a815684e709441c84139819600041f18303072e266c12884cd0b39032e139810501961d7400083ef06ee15bc09c8043059e166c9888aed1012292c6fd42cf8086000406583ef057a09cc3ae8377024a04cc3028275086e1f2c7e38aef117210fc31b8010857f1d744d48780857b277447f896d126a268473c89c484e7032c1bb823b0eba04e400091eb04a2235c1d387812c2e1b9430840cbaab604e400080cb00864c444628ad10d1e2f2c10c40cb827200041f78207008620ac139805d15a227b45968083019649acae58e85076e326416c8c5e84e70944065c3970e6e032a112c23f04e5077639e891e8273004409c955b039f0d244b4403b90122bb438e8d851ad635946a38cbd15e6292c01d41ab820a0944021859d0f521ecc7f782bf1d2205365e18963177504e6128839723d61cc4528400180020ddc0a64077839e12ba000c001002209445e3904f072d000600083ef008624fc03b8139020a58fc0928133174a1b64180820710560e1456885b9165904e603b80010a3a008c1cb91ff049e117a03bc3ef04a21d44aad83968003000403b823f097a004203bc001020a010c092813300ee04e45d2816791fe237c4b689d1138a07b455c413980020e5436c80430002041411283ef03ba01dcb1f8125026643f435d8139065a0f6400482bd1f82003209cc02502723f041ec4139859e1b5203bc00107de58fc082804304a218d48d98bc70ea207742a088570ef601dc103878b070900061f78043072e08c412886d9000217ec09c889710da05149bb810b127905166cf8a9904ee15f46bd41398cfa2a8a000c0010eba029c1f786d904760e5c935824f04a2090c0218139028a081c0b380ab026223fc49a89e106ca) (ReplayFast.packedGroup 6 0x2d343094077802201dc4b7875d0002094424281c123d6208411f8145124a19920a2c4570a61042e2fd8145051207748058959244e33445848d811b86042c7df407780ee0944008407792de0ddc11d875d0002010c8f5810504ee059c215823f05da0a1c5a5892d00ee10a4322836d0a1e166c4ae80450e26308c7488bba850f08fc2fd81050eba05147ff87390c4e0a240ee900b0c9a110461181cf040e166c9889555050d0a265879533154607b43e442878ede2bb44088af3177629d41a581ed0841059e021896f23d604140008beb127e059a13bc96f23d60ddc11d875d00020704b0b840b12d108962fd87dd041a2424a6f8896841b2a641a7827683bb0514327869b19a236046e1810b1f7e2a720e0c251090a2f1c31a966d089e115c15c83970e6a55ec22b866483572c3466a8dc71b0a3efc550417d8db23f620abc47d084a1bea000c3f1000101a608d88d300d103d6ac78be880030fa40004077a712517439c403ba302052c562402f82960ee2014c00f0a3a24fc0968023024a53bc6144001807600040178029001e0ddc4ec92e48053000400783ef007600bc075963f020a010c01487510292116c50f80772bd6054409f40eb801e0ddc972852323d6090c12880eb07b65174ad840eb801e26fc8f5824f0ec60ddc0a789a280530004007876300760ddc49f8797005204940998157027100a60078029050d00be00080430076003c01780eb01ea287c2fd81dd02fa08c40d5417d83ba00bc0be8105008603ac000800f007603d450f845b07de1a0c04f815d06ee0a2c106827504f2409446e83ad1a5e46045439337087a07043f6873908de04c44d7850f29990836000800f007600bc07581dd0dee05f4351872f271228bc8c09337028e16ec16584e329190776017817d023e010c000800f07de00ec07580f50d060774118824307c61b74927898f04190776017817d023e0004007803b01d603d434183ef06ee126c35d833b018a4cdc168417d80860004007803b005e03ac07a85fb143e47ac118817d0357247c697417d801e25e48f540f58d060ddc12891f7023e0a24139916a81d700ec000800f06ee04b401491f7063100be021802f0f5203ac50f9585005e000400783ef008647ac935856c81d700bc000803b001e0fbc1bb82510ea20e5cb1f842b209e0bcc332884b0e5a03d40d595bc805f00ec000800f06ee010c0178125026603ac0ab81390e8634bc1d6873d0a3a30ac05c813f114a16ec1fb85c3212a35120abc93f001e177c61440eb8266049401d8001001e0fbc128875111061144144402f80761474000800f23d600a42a48251005d031e00783950d4500ee000800f007605240218001044a031c22d8a1f01d61bdc00783ef057a00ec3b182cf2c7e0414215823f0c8a077411886a304f256a403b9579292a55e42ff87010aba05f2075c2cf072a000400783ef00761d8c0638225059e0414021829902921a8c44a842b047e103c31386db04ce17ecb1f810501e6054499b813700260a7ca46895f01d61a640f381571a890a66021800f07de17ec50f82990012219c44c8231118221bc3518b9d0e0a0312167c001001e0fbc8f5926b0076031c02181490ad90896000800f00760524000800f00761d8c063825107de0ddc1cb87510f6625cc37b415790ce0e1443b874d0ced031e1128001001e00ec3cb876307de0ddc02182bd050e0414b1f80c7059e1cf42a7815713da0dc41c2ccd116120d6c6e143719a7a33ac4578d1885571aac00740c78a36031cad4428786ee47ac1218251049e2fc2112c001001e00ec1bb804300524b9c0928133131e43f20cbc42b044900ee000804300760944143403b808600041438001001e010c1c2803b07de0af41b8963f020a065c220866528ca1cb44f586a303561a0c2eb419785561e841db819685572bb40cb82aa870b0e141ca8370870b010c00083ef00760af41b8812502660e141fc8287850e3512237cdeb07f63352236c73d0a6510de2d383d887f347346494385800200ec37b43718076000400791eb04a2010c1b88384872711dc6d543858462287c0ee43718002003c01d91eb00860fbc15e8251049e090c118880b08820772196c2bb11d107760ee82cf83ae16b214cc5fb10ce2264460886f173a0cb4490937706e100ee16783950002003c1f783850ea2010c01d828d053107360e686fe85330e4c143c5c1050d00ee000800f07de1d441c282cf06ee010c2fd83f9007614c408f90fd086e009cabe829915dd10fe9bf8ad4886f003c21b93370d5910de99b800f04ea1c44165440f94ba55f201dc001001e0b3c1f7963f020a0e143a880430d7600ec08f833b018a28dc16882cd00ca0d9201dc59d09ba00ea167c0430002003c1f791eb049e0e143a885fb07f249ac2b682cf07ff050c87e43f993c625b44dd807513890b3e1fc8001001e47ac121837707de55f41678aef14b90fe61c28001001e0fbc3a891eb0462010c1f1c5fb0012219c44c8bb1118221bc490922717390f3e39e90cc87731f5c02d439b95be02f453f43858002003c1bb8029024a04b4099879921fa0b3cb22873904ea2cd2167c001001e010c1f7875105331d0c143cd2f1a8a342c68c873d03cb172c45b41d7a75e378a07cc0c515be02bc19888ac818b09d413c8ade8053003c1f7875123d6090c12785d91166))) (q (ReplayFast.packedGroup 6 0x3ae5558ab3155e228c55340cf876a31ca02ccb8f171a2c845a187c500b1031e7e38c80818b124c96e40ad849209643184097abce221203bc6c100030fa4000406f872e1ce4118856280d309ec02fd3ef0077051c0c6400fa552269c3748a3c80030004007876106ee09ec1d781e100760632021c44128a1003e007803b802226cc000402f9f92369a000c3e907e20002014c3fb09e10006000806f001e0fbc1bb802f005200ec021805f00d2090c12783db15c60c62034c00f0ec60ddc00091eb0d4609d41b180c506da08fc063405f801e00040c7868d02920252021c06f001e00ec3b18029005e0fbc000814903821f64604403b80760e5401d810500be00a4017806f001e0fbc1bb8043000201dc2fd806926fe225c44d883d2066051414c8097023e04a4056894b04ea1a8c3969337108502b65768276812f17ec44b883d028a1d7c07a83fb0e26258c3948b5280d30fbc00080690252139a03bc06f001e00ec02f8029000200bc1bb83ef0086324c35c818f0e5a18e4497856f26fe1664298811f01da1e744a581a310260bf201dc05f00520004017806f001e0fbc02191eb0d1a090c12785fb15c6139c9bf803b11363f240dd884f116a13b4abc809709761394642403b92961fac01d405f80be0e5402f8029000200bc037800f07de0ddc8d98077023e04a424d8ae314ee43f40128275045e118499b890080ef00a401791b30bf601bc02f83ef0002010c2ea8069040e166c9bf85f703763d14526841b0b824252034c59d0b5e27ca02fc029000200bc037800f06ee0fbc02191eb0d1a090c127832b15c629dc4bb859d0d9e2cdc103859d0f5217dc0dd8ee71e8a058452f402980de017c03b802902660494000800f0ec601a41f78377106e2f4c00e82aa805301dc09981250002017c3cb806f001e1d8c034802f06ee010c5d18029255e278c4eb896d13a227144e6874d07f61cf4254407780be146c3cb806f001e1d8c1bb804323d603ac958930100ee090c3b9814f27be081c2d482b700f2204c47f85710225017e02f8395019e00043e38441015a01bc0078043000201a408a813108da2742056c06f001e017c067802f065a00043e38441048601a44aa8645049e0fbc02183770eae1cbc2a2859f125e13f4abc82b10d320b1425d825b08fe1c04ad68425230202b496c8d3c815b217c583405f819e01bc00783ef005e00041bb91eb024a04cc096817d0e5a017c05683ad059610dc1ae8fd50976572426440ad84ea210a02fc12d026602b4554805e819f01bc00783ef005e00041bb80cf024a04cc0968799102a43f41218275045e0f6438786d30e22309a067c06f001e47ac121824f00021f1c220823100d20fbc02180cf028629dc098900d13a1033e037800f23d6090c1278b350a8a00043e3844104620fbc0178069008620542cf801b0db6052ca4688350d324034697402f80de00bc37b40c7809a23f2062c149001d02560a7813680ef000404a806984a21212017c06f001e00bc0a4806900ee03141278530818b01bc00783ef000200bc0348763029201dc0638279038214c4026803f184609ba03bc37725ce0494099833a80d3003c1bb853523d500be000806f001e0fbc1bb8043005e01a403b80cf023e04a419d8e31018a0b9ca778a370d760cac61182cc819f17ec08285d50512225c44d81dd11ee20f47e48abd278a52d452d407780de00bc0348001001e0ddc1f7804304a22f1c31a966d0882113c22b89ab018a24a408f89390e5e29dc174807708d604140b3843e80ef031403b80bb1606168c16584b902f6076203bcfcf150e05bc31240698002003c1f7812d024a04cc3cc833b102a090c2428bf6805f01bc00783ef000247ac121802f00d22d2c2498b950e661cb45178a2080d300bc021806f001e47ac128824f048608c40858acf001e47ac00083ef1c620b9c348402f80de003c8f582430002093c1f787c70d0e006c12886bb166a15141bb8c1b0b3e03e43968069005e09e40a58fcf039901be1f7800100ee033c167806f0db2065c1a788c6832f00041bb86d90eba4b9c099839517a61214322801d07a101be16780cf06ee08ec3ae800100ee1b640be806f0faa1b941ca834f032e047c094814715c6523401382751849065e3ae836d002a013402282bf0992131c2058501210101be03b80cf0eba0b3c00086d902fa0ddc2b7834f032e047c09483950eba0ddc571913f06ea009c577806f08010dd60128275124a08ba1a7c077019e010c1a7898f01d90d3e000845d12e505f61bb8001025a04941ca95bd090a09d441b40cf800201dc0be82cf019e047c008804304a203b435c847300f259d44ad8935092e25b217ed56d12d90b3e17e8076819f01dc008800104a2063c33c407787de01dc1678149019d0c6609d802714ee517421980a0859f01dc067868300020c643ea8375059e0d3c0084371937626bc5708962869f04b408f86830eba0ddc0008251250e473433289290ade194218cc0cf0eba01dc167811f025a0044021868306ee09443ce81670606473449a94b513c10c0e2c28664859f0c0c067429995e62bf49128afe850f363c9128db884ef35946b590b31ae5051665e8cc3244a3322067c01100ee000433182510086051408f8473019e35020b3c73f19f50516000825123ee286439b87310e6a0de41bd844f08ae) (q (ReplayFast.packedGroup 6 0x1d741bb86d90abe0882132c0610b420174410836d00ba073c36c80cf04464abc475425191960f14470422585b20c4a04ecb43013a2ad20a6cba11776053450d41cf819e018402e800106da08c40e7825117162084512822504ca07262658b2f039109461b680cf00ba0a5c11182512cda26049434297a512088a128c36d24d6033c030805d044602ac05980b7026259b4102876b04a2236439d889910ce1e444508297295a55d214bc0cf00ba0db411180b301560814098807b039e272c974891c839f073c00842658e9608920e7c36d019e073c02e4251819e0af4111c14f0ab5073e3ae8377075e10240a785690ab618d41b141b985564f22030c3ef00ba146c067837725ce00041b6822300c2097c09cc29129f9018602e851b019e0ddc973865b0a9101761f48061072a01743738061000204e421581b9050a514c00841b987de073c030813908560afc2cd80610002425c14b90b912d106ae68c8cb115ca33ec7df8a5e829b3efc55d413980ba1b7c03080cf0eba0174373800102720a14113853f0372004209cc0cf06ee1d7403081252b790176030839507de033c3ae8061027206ac02e837505f60ddc1328ec5020a0e1400093110b360d840a68001063a3ae439087490e262d7c1e28a68829b093c0a68251046a20347ac43858272033c4f48061019e01741bb875d027206ac1328375047e3ffc39c85af1249099611f863b0baa4ef20e7c0cf039e018202ec3ef05f604e4030810500020d84b1f8fd700ba166c9888e9104ca0f1c0a6405d819e0ddc3ae81ab05f63f5c37480612c7e04e411f8001069228f409f8fff0e7248c433f8361070a07341e2805c870b0c7400683c704c90bee1f782fa86eb18cc1afc95d0cc90bee0678061027210ac0008361057e073c2cd87b9052d0afe4bd82ec845b18d44ae83088357018409c842b000206ac4bd82848357018407980cf0eba0ddcade41978eba08b4b0941398022033c0cb8061024a0ddc0d58139042e0afc3cc8fe2857f018409280cf06ee065c0d58139246214fc97c41abac760eccb43878e827301840998125019e1d741bb81ab117e04e20d5c061024a033c3ae8377000206ac39c851f057e3f8c5058756857f018406783770eba06ac39c87830cc906ae06781ab00c109ae1a6931e832f065c2cf41f3801a0a4c98f41dd800244920d5c0010871065e0308125019e0d240aa406187d20fbc03040a7a99206aa030c0a70dbe033c0308733014e1b9c3ae8377000207ca053c0a7002103763548b0e814f0184053835f06da0afc03080ff00c21ccc05381970dd20374067836d04b21d741bb852d0b0a1f4c13584c7014d065e1af820700020d841ba81dd2622065c35e8b8b1e8e3e74479931114f620320cbc35f014e0184399800114da065c15fd287065d065e03080a703ba03fc00f8001032d077605383750a96114c008401f8036007c29640a787de004415f86df019e0184399875d06da029c17d832e814f0d7c1c28001019e0d841b6926b26220dd40538319101a0772053c2070eba0c7475c8749014e272c56d438580c2148428f80cf0e661d748f58fe305f702cc4b341f3870a0db2019cf9d1dd23e2478d8f471d6600cc17d81f2870b415c3ab42bf80c21ccc067875d06ee00041b6875720b203fc15f4379910a14aa0abc1570c450dd62cf835f80c2033c3ae87330692259a17cc6151f9e10243c04297a622081c15188f304ca3c7c79482f91e590186030801082cb00040b2426584ca27d20b2ce4128f1018606783770eba1ce400092310c7251e41bc80cf06ee1d7439c81650a8a4c441f7923100020db432c865b04b20dd41c282970dce01841af80db01d213242b6831d14f5018610387170f4e01844788802870b27e41e48b5686f7081c0e688f3063a3d1a1bcc165019e0ddc3ae87390c7248c4000854528f218d406782830eba029c1a483ef00020e1c1b6865906ea1ea414b86e70dca28d493588eb0ada02fc18e85032c1615cc0af429786c2550472b8f731f3a29ec14b87c486eb00041614165819e0ddc3ae873906da196c0b2436da3d6033a1b1c0b70df50d3e2c991f4822b04545068b750b022e021a6c36112550cee6a88dbd0902377a196c6bf143e3eba18ccb5d16ce2e445c0831901ea1cfc95f432b823e04a4013431996f62dd42e28b8086270f5c95642fd9636233c58c405986c2492402c4221844245d2173c50514c20d347cc424f86c22e3c07a8b2116861f1412742cf999232f42bc8cc2858b1bc430542b796ce35ec3548d8685572204433873f0e36361452586ca813b2a345bd8b8f013a2c8214cc9f5141227ec3668a00813b061c04e428985ae11fc844426f800218d4b3685b3152909466bd8b071b3e1e6c54c424f85b23dda121cbdd19ae2c3c6f48dc905b2061c1a28efc83c308d45824153927e18cc0a9884883bb14145308dff113640cc6588d191a4a2b948598d0a839b0d845908b8f16862ad43e28b7b05b2061c77e41c196fa284c5b741978d8226620c7c4472cbd05f60c38b7a82cf0a6c4f840dda3f203720a2d2a913361d648bc832f2ab9045608a858b0afe27fa08acb6d0b06280a089cb6b155a2dcc5ad86c9167d03b6076914f0cba1322085d0c7221205fa07cc0010bd1033e07c81b1019d03e6000959481eb0c4c5c08b750af22d9a076d14f0ae5) (ReplayFast.packedGroup 6 0x3d607a824f063a3ae45b081c082a70164067875d00ba05940188077001e1662085c0cf06ee016407580310f5a48c2075c0010d861a64067875d00ba01640b2803100ee003c1bb800124620964287832f0b3202ac4a0806b02fe025e08281aa80ef0004096867102a647fa018c3ef02ca00c402c80cf00ba0ddc0008e410dd203ac1bc803100b2033c1bb805d02ca39043ae80770dd203ac0a1809681d7148428f801103d63f8a03bc0310d0a0162018c031072a0592018c0590062033c02e816506ee1d740a180770022025e31981390cbd01de01880cf02ca01643ae800100ee007400982610c660cca03bc001019e01741bb8165012e0164018875d02864c1c399863f138e1522018c16500b2033c1bb8001039e00c400e8013003e48c4130403180021b0c02c80cf06ee01743ae83af0286073c374869902ca1024927800106c2051c0d08fe304b204e43e986f300624dfc2cc810b098e01dc18c82e7048501de1b0873b1d7222643a4879100ee163c4e583c701d501de52b8b4880631dfc0d0803101ce18842bb84ed06c201dc0e681b9048501de39d8076839f0174000816500b2073c00e8013229609840f5c66311d5073e00080cf00ba059404b85cf0d8506ae57083710e263ae43a489a482cb017402c80cf23d604b41bb828d023e0fbc0b2801080ef01dc75c41658eba18cc18186650dd245ac007856f250e1cac3d7405980b2033c0a4805c80b301640084077a53a155a02cc059000201dc124947880ef033c02e8059000247ac146811f14da018611491cd016a0a1202cc011019e1d741bb805d00c205ac0b6816f025204b40a1800107de0d840b28145035608c41248077249203d404e8059063a3e7420f8f468357059402e80610252033c0a18077048e19820b2c001019e01741f783610eba0ddc030816d025a051c0a1819d075e10240b2924f027201dc9249157039a550458b8b550e7652d20b2c001019e01741f783610eba0ddc030816d025204b41d7840902860c0c39991cd2bbe1b04068406180220184067805d06ee00041f7836123d61d741d78409249e051c0a1819d070e092412c809d02ca10a40d58599006607268e687ec806701e4098894115c200ca0d5c0cf02ca0ddc3ae805d02860fbc8f5824904b202741d784090cb20d8c3f64165819e0ddc3ae805d02860fbc8f5824904b20274030800102721b040b2415782ae065e1e380f482cb47ac12c824907de000445591cd167223aa0abceb90e921d1c1e38b70829b47ac12c82490c8e0fbc0009249115647344e089068273196c2c2409dacda3072030c0cf07de47ac3ae83770002018442486710cb647fa030c0110002033c02e91eb07de025c2e786632cda23aa02ec3e900ba0184067809d00221d741bb8633132a0ae44ae82590cc902760088139019e0274030805d06ee000491885230a4e068c1b687b5029a02cc055820500f205920a6c3cd22b904e6030805d06da0fbc09c409d87de018436f814d00ba018404e813912ae053402e8061013a04e4410815700021ba416e81a32b960d8416186c30b4249241bd414d80ba0274000815705ba033c1a4819d2bd6018437495cb06c208c4512814d0aee19ec1619249039a0f244ba415780ba018404e8139019e1d741bb800104b218cc54182b900f601e405580b3040a055c0b2c9570b42272c1284157819e018402e8633029b0ddc2b48a248273033c3ae83770002265428d81dd026604e204ec09d002104fe748931e81a304c403c81f2813b0174067837700c22654319875d06be0db2030c00100c20274066c21d28f1027604e806100020db4053c42b28f10276030805d019e0ddc973851b04520592030c061072a0fbc008806102ae0334067805d014e1b9437385f50eba0ddc04e882127a6053c09b8013009a0e7a04ec15700c2029c066809d019e01740828821029e04dc02686670d32255c42c81aa813b017406785f5027e57ac372823f093e58fc373842b05ea04140008a250aee2a4484b86670d321c44068814d1c1614bc04e40d1878e000419080d082af0fbc00880cf00ba03344108061026604941bb826525cd033636c80a787de01841ca805d104200440538061032e01740668157000201dc335842b05e60d8484b895705260dea0abc5e3126e055a0cbc0a7019e0184137805c814f017441080cf00ba0334030837705de029c0cb8a25039e000435e8361136e07220cbc00117161af41b08125026607ac03e807901560034033826a819b01841ca80cf00c201741bb820d052e033411f842b0c8a15a2066c20d00ba033c14b800117161af41b080610732208428d868b0cd6065c1039097069a23cc0e68e2d1e563c947978f21019a0c941e48e14852f0834030805d052e26042d0429780ba033c137c37725ce2084092813304cb12144e9420d80c2029c00841cf819e000435e836114de0726b078a8e814f0174067875d04de08b2030c3ef00c2017400081cf06da08c41328821052e0aac36c81c9041a02240538b2f1585072618e81c9063a1d2a155c0cf144a017214bc05d019e073c2fa8265104206841b68061044602ac10282970556237c4b689af11fe271419189cc855701e4155895713950aae09888ef11f223d43a39328852f59b438a88ea84cb073c1b6805d000209944428296829b05345e64297819e))))) (q (q (q (ReplayFast.packedGroup 6 0x1c408580552ac907cea89934a82cb32842bd8ca282a724fc28e9596821701c40d8802f2aca0386a2986b502ca09ec16880e1070101c603881fa81e302140784071805e07cc0389039039a0c74042810a8133004c9fc81c280e300bc9a381b100e200bc18e81490131042e1b48eb880e307cc017859702a601c40d5873b113221f41df8c0f02163002038c15300e206c40fb8349147a09420fbc071005e06c40f98135063a073439d889b1f920efc6088c1504e210643ba415383e659b4184845108b2144c0d89571236201c4360802f0c6a091c10283f481e32ca45098b2a81330da40e74071805e06c40a4807106d20832038c1b103e60524017831d0b2e054c04c81f700e21b9c1a480f104570f1c47640718e76073c44c889b10f63f2403841f783d20fd204cc09907e9054e0f985970362054c0a3822a82a700bc0d881f30292054c22c84510486073418e873b1d72226444d887b1f9201c435c8db51d06144a038c1cd00e22ca40fb8675078e2d42121c243236109463ae837d080a585c0a1833707cd093eadd854283931d741be8e43289e078c27585f90a3a050c424937d039218dc22c824e82a73f7433287330a86165c0a9424fa42a47fc3ed859e826b052409a424784ea0ff2102c27505d50266184845108b259b4289859705ca08141238099259d091e31a89470da9090eb3685970e1e03ac312422d8e76219c450949d0ed908360e6831d1d7108168d88711063507ce0f981fb805e4d1a0f9c02f03620c740a481d1839a07020e7ceb9039b1d243a38904838303e475c41b9aabe150a0d5d641240648542178882834f11442a141a1871a06da0a2c51d0289040628e810110910626a49817e82cb1ad4b06415786fe1caa0a9c66508724b5a09ad2b10f76053c09a414d8476585a0a2c9131589042e60394b1181904060808ac48177124c05485a309d602ec0e840f9877e279a075c1fb04060a7a017c3ef07e2003c000831d01f20ddc085802f0ec218cca29836101d647ac146811f07d2199491888b922d604fc195881f2b92204c942814909da0c0c0b7816b0b7a170c87989b10ace1d1480f413f84fe1cac089d55f028e473a075c0f9021600bc3b0837523d5018627e8178805f0f1c0174031801e00045b4857b16ed00be07c800f005e199407586390c6e00048f5828d023e0cac0308b26805f0fa401780f902160c7409f803123d61be42bb811302924dfc09cc16b23c5044e18e80f9021604e4000813f006247ac37c8105023e0a341bb873b259a3ecc8b58301029210c413984352a5e226c4588fc9107e0bf459d87ff022500c618e810b01f204e40178031028a15dc3d48cf1105228d20a2c6f9027d00c682791ea805f0fa408580010d82107409c80f9001e0c7439d82f3005e29b422784570e6600c48f58149065628bc3d54031821604fc00086c101f20d8418e86f90f5205440a78031088500be1b092cd001a226c5918b15005e2c7a09cc00123621b0409f83e92362110408580f9063a04e422b870f028a47ac36e814d0aee1e540bc91e31462080c0c484c4829b0414007800125be228441d853b129a3f2a0a2c0f90e8a042c18e8eb90f521d8c11691ea827f003c0008b58827303e431a810b294255f47a791ea821703e430680f5878e03ae000884081a3003c0008a0e813b351c0418bba812f27f446789fe80bb2da411a8bbc80b30d147ba4057878e2812019c80d0f8900c603e80ab016a02dc976806701a1003e1f883e900ba033c0a4800f0dbe0fbc00880cf00ba003c373875d06ee00040189057075e050c01980cf00ba0ddc3ae82590492072403f81470efe0742019c033019e0ddc0078031049209643ae805d0dce050c34e814700ae01641ca819d0002025c802878d26fe272c0ab8ae4812f415c0bf902f26fe295c0ab8b5680b3092412c8001025a15147e380ab1282450c0bf4057819e1d741bb805d04b2050c124809d02de16641bb824904b2198c47584d6806700c41ca80cf06ee003c018824904b21d7402e86e7028602740a3803301e20a0c0d388ea8067033c02e83770eba003c37281470062050c0ce8259049202740b980330bba524402b403380ba033c3ae83770002003c373803120ae05d40b9857700661b94124825902861a740a3819d013a04e402c95db062a520c7f191cd23be131c31084a10b86143c04b8b5705362b9204bc73b00ee025c14d81131635025e57a8af91fc22ba203bc7490da101663ae837702ea05cc0a183af029a1dfc2c64033819e01741bb875d006209640078143049202742f6847103d500c6007805d0dce00040188033050a242c02e80cf23d604b49bf8599001e0f340b5871121e500ce06791eb023e04b4146875d06ee00040b7816d00b21b642b78033239a08bc3f64059819e1d741bb800106064734814803380f2576c57082a3027d00c6067805d028e47ac00786e702de03c40a281a70db223aa007c0cf00ba05241f7801102ca00cc08d80cf00b209fc3ae805d006201dc0078377246209643d7850f0262250404b859902fd00ce07580cf0eba017402c8165006201dc0008361001e08c41bb83af0dd2406c085803302de05b492480f4806700040b2810b110a033c1bb805d028e1d740a1819d00b203ac37483af203600c403b8361001e08c41c38153006603d492487ad2385) (q (ReplayFast.packedGroup 6 0x2bc42aa93d88707174c9bb834285f30d243ae82f886a30d441bdc24b05f50d4602b83750b2e09ac289827504820b34168833f06a211041bcc5d3068653ac493435182da152a0fbc59704d61d741a480e70bce023c11d8351049655c2084c3750c8e00c41188241049607dc2cb83790212150c39787370ba60c8c350834286f300c411883750056165c1894375838e0c621a8c27906a10db638c876c863300ac116831885f7018c17d434d86d20d321b1c01b0f31015e1f78056866f1d143a483c716ed015e02b95648667191c361403b80760eba02bc1c700ad0c8e1df894e80af0fcc02b418983121aea190c1470f090ae628182b912e10b268a582a480af000402b943e821f00ac37c4057800200ac32380570646043c09e82a3911a062407c82a284130efc9d64189828e1bcc37a808f9f9e02fc25f808f0bd504f60008320821f0c8c13d81430d6e000402b802b05ce4a1c199833706c60d5c164814704120624087813d07d60db21b8c3bf21564eb21b6d0b1033a557c56288fa86c7015c00080f90646166401586b705ce4a1c199834d028e09ec165806504120fac0c690f2869b00ac172433786461adc015800105ce4a1c13d86eb066e0d341afc2cb028e12fa1a6c065028e0a9219bc3230056000402b86b705ce1bac376928702860b1c9a880730312051c24893dd1b190cce191827b028e050cb21819d0056000402b82e70dd203e4172833305960d5c25f82090be2062408788fb02790cce0328784864b291ca4843238002073401580570381074601581d0864300ac0188231063b03e45dc40578002015c35b81b9045a0c74128807d00fe02d405b914c84a3165c1358761028618f403981db067a58641be825110e21ce20edc27b214a557c1bf81da863b00ac18cc36905470efc151430f8a3a1f543d187db098506e613d80010056191c18782e70b2e0c6405980b507d6042420981b8863300c41258241046200ac189cfc70f26150a187c0310462000401594c90dd2272202bc6470d76015c18792af09fa165ca4785ed0c4a096c87a8a87259d0c3e0008309839a0c061b4859485fb09d40a1894a85f7024c095845500a10bd6226849114a90bce0a18fc7004e273c226849124aa294a175c14300e5015e3238001005600c4118824104960bac2cb83eb03660bbc1df805685df165c59a830f1902150c0908ed902120c9a175c02b05cf0da401882e584622ee2162c40526c107de0008031046200ac582900d0c520efc0fb419387da2354249851d2a9e24540c98ac4857f098c10f911c857b087c131429b912e2f3c5824299891a137c260422d8c8e004207ec0fd258906c636b818589261afc26a405da24e550a02bd4c9181d00c60c2802b00ba003c00081b1006201c41e483c723d6015c5b78b89020a18340fdc8a916c506160c2805c836306c402e41b78792015a0d8c185000200c403883c90292015a0cbd5db1d1d0616000807100621f9a09ac3e90fdd01761df8071181600c602e803100020f1c5a240fd87122c1202ec689006300c40d8802b01fa04d4000800f0c1a0fbc0a48197045a1be402e8bb8826b00c40d8802b00e20efc0c283690269061607e8149036104d637c894e81fb00c40d88207287e00048f580e507de0414b1f83c9078e23cc07e89f4812f18f435b869705ee203a018c1b1012e00c409a807100220efc3068c148063025c0d8802b026a06141e39565001e05245b480310459061604b8071077e00044a7416586920b1209ac09701a250fa072c3c91139025e07281b1012e18348f5810507de0fa4000802b0e761dbc3e783c9078e27d44f289f701060fec0db81e70525025e0d880e523d60414000802b00e21cec37c8897113615dc41e8875026a025c0a483c703f6254c1094097836247ac08283ef07d200041e483c713ee025c3f18298826b03940d883ef07d247ac1bb8771026a0a3408f81650c76452c4bf813f004e10ec2b041658362039409a814900560fa40008071078e1cec43388c10df215dc22d86bf030a05944a98fab1c12597c2a88b70826b1cec44b883d036203948f5810506ee000409a87610c761ce428783c9078e27f40c7c4470a7104d60d8802b0e760f241e38a07031e27f2072d5650e7606c401586f90aee039414d8071057a50fc09a93d702920fdc84985c3080e0efc6029421180d04d601581350e76219c46088770df21d141df8c0f181a19d460242bd8e7606c401586f90aee039414d81ab287e05241df82be81cb06c4015829b0e76225c43682bd01ca599c4e4429baaca06c414d82e5287e0b9c1df802b0df215dc1be873b181a24ecb2f84410a86152c399851f040a1f6a173d3d707ee224a172c29b287e06c41df807100561be42bb873b0366052415fcbf9180e2afc3638c04853706c41df82bd00560a6a15ec02b029203e437c429b85361be215cc0b9053d0aae11b8608845b111c116410b8df2042c116897c85471c649d6429bacc6300a14bc0e30a110a4e84985170df1042e323810a850b090440b40238a3a008a128c63f04a109ce81c842682af18fc0ab42718ff217ba137c641159909ae28f898484cb1cdc40f425b8162096a0eec1dd222d09461c18788848f4b0c50e4243817a1e7a106c2bb1031056e3a6815a83f72dcc4548b6483ef305c2238c208217111c4be4071805e) (ReplayFast.packedGroup 6 0x2e82021c057176500e61f680570072064c18e8323000208c4093895520721cf432381bb02e6010c2a58577053209d4aaf8147082602f425284c109da22d4a64939918850a669ba93b080d31cdc034417380020cdc14c817304ea0cd4aaf4173824e152c0009375028e05cc23a43378a421cdc3978455000a0afcaaf848d066b562c54b43238462049c3c98548863b0fb4048831d02263f1a048c12700c61154048411384ea044c45d431da0720c740978001024e152422080f0845708ac39c431da072000412e82bd8bee191c0dd86bb1eda09ce11b8c128327049c01c90390002015c8ff844104e604bc07841919bd60e4c66a40a3824e47fc22a89552ae2050c0518275207204bc28e920303261cb40c8822f2bb250a20c8d1e723b21b6c36e8191109a221a0c9c12723fe115428e920312aa40e40c987390c8a09d41d7839d02ea2b1a139c127007247fc2209451024e47fc22a851d04ba09cc39686f705474764249896084e7049c4aa957120721ce437b822b8c860bca01cc22d007103c639e929b2cbe313201cc05701e200e45d940f1824e40e4000873d0c8e08c407881bb22ce2c1480688450e3e1c94314844104e6152c2bb80791a6d03c6093805d23fd01e639b90a507ee156484a8db08073049c00080570e7a00e42bb854b088208ac093920300ae40e42fb80010376459c078888b18a2310c4518c18807340e400080570e7a01e415181bb22ce230401c8c53188630c495d841b214500e639e889910de08dc91380391a6d0a8e00081270e7a47fc220822bacbe4a6c01c8c4c80f340e400080790bee06ec8b3886101e231446219367183103c6323929b046e11047b682a30d7501e6093873d23fe110494d8c510696298490740578c8e015c078801d0026006c115831d04be01e44dc8233a2da47aa03cc05701e208ac18e83230c8e004c00e825f00f201f40158233057a0fc4aed8031001a4abc361432392060f2c46642bd863a08ac4dc42338c8e015c0788013003a0c7412f822b016a02cc0558233001e0fa48f583f10826576c105803116721504b1590f2846703c43238057063a08ac01582bd046658ac5dc422b81e2004c00e80570c8e0c7412f822b07e218344468030863b03c40008948857b0af450883cb16250af61e083c313e90a6e11b900d29e2042a087c38b0579042e39e829a81eb043c06840f181e203d408542ef81e656f2085d43f01e3052407840d987e2165c23891e301d60362078c0f10002042c1778301878e214a177c0f105cf09542ca42c792fe4cac09f410b81e204b4306823104aa00ac18040f181e203e401586470df20c8a078d565058e03c4085805705ce07662cb85ed09fa478ca4781d9040612ec271860102d64b3a173c2ef058e042c015873d0d6e1b7c02d857706e10b1eab2805701e2042c32382e70b2e21cc13a80fb0d760b1c18743198b2e21cc1bf834904763f3c18c42c78b2e08c41df8c11063a1104163431d8c8e150caaf83f7181a423c4a742c780ae0b1a187c2cd05a20a94032854522e6557a163c3bf182229f41a58378854b1efc16840fb8b2e21cc010801704d603ec0ed863d04da0cf40a38fcf061e0b1c18c817f0406521415284890c390c662cb816b0c490c3e13a837f002e08bc0cf8fd92c86048c8b982cb21ee1892173c36905cb00ac75c87492cad0a4e13d85490a96557c0ba833d05960d9406d8c1e84db1474187826d28921e8c3ed426d8a3a0c3c148837d12fd03c601580f102160a4c015812f010a09b2097c12712aa1adc17b8ac9028618fc0974293aaca02141b4802b05ca07343b688a110d60e0c118802b05ca07343b688a70f2221ec14942e580ae042c01582e504b90a4e01586470d7607341c2425d824e255415184550286028c995957102ae42940a3819f07da3f620cfc157066a08143748412821700ac0cf810b07e2000401882310c8e0f1c206900c8217067c015864701f2042c344419f80ae191c1738597033e0004306812d29f6152a0fec6252a52187a0cfc05705ce021401885970c8e01742a1854b242a147c3ed8147043e05ac312861f033e07f4a94419f810a165c32380570062017490a854b04620fd4015825d033e2fb41fb840505262e6212ec057010a0fd4323803104ba08c42cb802b0ec2590c3b48147201a11042a5816b0b990b9e01582e704aa1834096823106031a9475c42e785ce0bbe015826c85cf00acab2836905ce0b940188039824e1adc13d82d102ea00e2173d56500ae00ac173834d04da0a8c22083690c8e0c0438f864d10de229c0088208854709ec09382730a96557c0b9814702ea0cf423a8a29059509b61b481cd06d909560078001066d015e1f7805683731d84ab88255075d016e135876100b504f6136854a821309d412082cc80af015c9a340fb8ec2165c135805b8c7a4c1c13f887280af55940a483f3063203ec015864702120a8c084827b00ae165c116826b04a22b2405980b507d6104c02d4109837204f207dc1c72aca0fcc1ba805701f60d6441a802b006208c418e837500ae03ec1ac88350062092c120871709f6191c2cb83eb03660bbc1168701016a593c0b680c681f70fccab2810906a201e403f8b39098a110427685d301f60d0a1a8c109039a015c015835101f208b410488a1114e21ac43d8791070608c41c2c5d30686))) (q (ReplayFast.packedGroup 6 0x11040c580a90122020422f842d2c061a6432a838d14c23b92040c27b0dd6092c031835e80f3015c01c827b029200b439e8647240647fc2208075113221bc2fe82311a7a084c34c81bc80eb1d8431d83eb028e0402016c647002200b2021c12b089a14fc34a403d846201d2016c12f0072000402b873d0086052405e803d0bee00b4082812b01022264437807903320284220844d01361a6404c812b014211343ed82750002110404d86990a0d0206016812b020a015c05e812f0072010c0a484f5028a1b6c04087db1f8e0bd2040c37d000209d4102814704620a7ca46806505a601d634c8172805b015c05e812f0072010c0a4803d037617dc000873d005a226c4588fc910ca213c03a81990102022c2a584c10aee472a045c73d113221bc22084550eaa3f1c118827511760f7caaf408183761cf444d8fc9109e22c4432889910de15242a284410aee1d543078215014630f203ac73d1162219444d8fc911321fcc43789550376064406d8075248611042a593b10aee0204307841f060d00b602b80bd025e00e40218149007a06ec000873d0c8e05141be808b005a143c3998fc7028e081414f8231057e0d74280847f0e2e1a647ef8b050c52370a016c12f017a0514045895500ae00e40218149007a15242a2857707fe11041be847900ae06ec2fb80010c8e1ce43a1815b005a550c10f8021028e0f9c1fb811c805b0df438184a702ba0a2c1028f671d9a009c0a0829f018201941ae85011c6e3d6c7b4802d099e433a0adc37d0002015c1188205004e050414f806506ba0b5434c809a811711540a3829f0a02022c26441458072064a08ec73d11624a2c4328d2518762c4206dc73d113601d47e48237012100f609780bd00ae00e402181490002056c0958a33033e036c08e803d109a11342478c49098d036e39e889910de04840958149129609d40d2872d01b611042a08755028a08c405c82f0834b0ebc8c090432661067e28e84f5033d056e28e80bd025e015c01c80430292000439e8647240625548ff85770882056c396819f007a226444d88b11a4a21bc7e487cd10ca1d540488237071a1f8455d403d800204744268147007a57742da84ba833f476405291e7109a077c2a6415b8a3a0a444aa95712406052400087691092056c13a82f30c89056e1d7814702ea00f456383e1281502f609780570072010c0a48001017a056c082873d0c8e00240b9889b04623f2415e8bd117be2f0c42e8bd882b7015c01c812f017a010c0a480010bee1cf432381bb00121aec04d88991dd61104437854b0aee056c9138b0910f237420adc647001208c41c682bd172d02f6021815b020a0004323800902e608c405e415b8a3a000432385490882043e004809a808700040a480430d6e0bdc0ad810f12aa15243de8ac88087050c1368149037600040218105025601e41be93d7028e25fc28f853f05ee3f1c34c819f024631249d8419f87ee0df4995873d11363f24000819f0462042c3bc8c5280f31cf444d8fc9112e1fec03a8091046e154c6584043828609b40a481bb000225540c993d700f21154021932b0d322b2203cc0790525064e00083f4825f08b409741819a96353c65a8aeb216635320b9c73d113221bc913810b1899049e0938d3682b7048409580010c8e052435b932b15920094131810e825f015c01c800102921cf444d8fc911321fcc6928d0b182635146758ae51766428c041823708320c1a093c73d113221bc1f29226821f09ec0a182d1059a018c03283312656580c274835281e317dc0dd8a611f6d036e0b79214817b052432386bb00120484095810500021cf4152826704ea09e404d8441242a05ec16a8b0306ca00f44268181103a091c23f89b51a8a056c69b407984621cf444b8847069e15242a5850f05ee15dc34c8b6100f1026e39e80f12cbe2f62048cc53188630c423b8bfc80871cf444c886f07ee110432686270e3e44d484a853d18a60a6c5ef403d8a3a2b1201cc3f3045a00e402b803d008634940939039012206ec68c8231024e255434c90390e7a22648b3889b10de218481994db1fbe11fc04c854b0aee1e1a04cc2310002191c22087bd2a862b2410f86d50ea9024611880010e7a191c8ff8769021e11043de8761014a247a021c03d0072015c00090390122010c04c81bb1a32026c69280bd1f8e0fb408940bd824e40e481b85490aee110439e8899257621bc05182370ca618a469b40a398a630c420d9420813740e4097825c8133049c4aa80912ae2191c28e83ed028625fc0518008807b015c093873d176600f41188899113621bca6d805707da191c0008099207201a469b8629182632c46a285c10d3d0266093805d0a9100f601c805701320fb401e869902263f1c03182d104f61a6403182d5067e1cf444c87f3024e00043238009013601440408273060d026e39e889910de147c3998441081e09cc3aa403d824e40e481b8549037634942bb86990e7a4aec0f3803d07da069201ec1c5038600f404d80db05a90266093903900ae191c8ff851d1f46449c69280bd0132265a05ec18120720fb401c86990002015c39e8173017a0dbc65840998b7e2b1424c95c9017202620b9c127240640e428e83ed00021cf40c080bd14c618a469b827b037902f66298c3117fa172448840398c8e004401c804280eb2f0c5ef8bcd00ea) (q (ReplayFast.packedGroup 6 0x478c00b8275029207641ac824101360b2c0bb8c80805b00640118057010a17b42cb8647029200e41f581b3008600b413c8147007900b61ac802d02120b4c0318051018d010e27d825a805b0d64323802d00a232042908042805b1adc1ac82cb0482092c0638105005900e600c8023010a165c00080570e7a00e413a804900ba1cbc290851f1f8e1f6c031813d05aa0cfc6098ceb15ca0aac5d9405d80ae00640118049007209ec32381490b2e021400085ed0e7a32042a1805d00d205dc312861f09da170c22080730b8222da039cb1117be12dc6ad4069828e0b541ae948d09f6400c0bc4049807209ec024403d8c02582c05f40398c8e05242f68597000200e402880690a8600f402e82d080d3165c28e814702d607f201ec647007a0122028c08500021efa024c0010d32049a01ec5970ec2025a01cc6470002165c640854b0a3e017422f806305a21a6435b8126804700643238039007a008c0c481f680470dec2cb826b10e6090432383f304a21aec04d8023190100f601e80190eba165c01c8647009204ac02882750fb63f1c2a18433074a215a028c0190b2e00f43ae80e70bce191c01c804900d20d2425f80510d760b4a034c177052e1892028c647003200e401e804902561d742cb834901ce179c25f86f5017e019477882cb0d3208c4120831280930d243ae859701ce179c25f8c810e6e148428f823b008601cc05f827b0d7614a201ec057003200e401e85970e7a191c1f980090d7601440958049004a090401140499f8e01242a140518b2e1cf42a580498882014201ec5970002191c13d863d02860fcc01e80430256024c0348543101e1104b018699201a08c404540438b2e32042a5851f00e62fec22f403d8c8e165c31e827b0e7a0cfc1ab803d0256024c03488990a86203c43787910882580c34c92e3028e1c241648de8807b32041f580688073006402b8039007a0c6432380850092165c43982750072000435d80430f7e0b4a021c59710e6000404282750c8e012435d830f04620524021833f0c8e00242cb921508824cec6a04049829203ea01ec6470022015c00c803d0002191c0048126807b191c2cb8149007204ac090932b010a00f40218105000201241fb87bf00021cf444d8fc904f63bc4165869904622c14085848718a5012613d87612abe05b40ee82ca808707cc1c0403d8a3a054ca2481b28073165c640872f0e6e00e41a480e70476179c05f8203175d00e62cb854b2562320404280010c8e00e443980fb0d7609d4187955f043e1bdc39983370806001a01cc5970a9611040008647021e320428f85970a9609ec0ed800108be017419e806308f605fa016c001059600f4169402380021f6c13a82a4803300b401c80430032015c011822d0292015c1f581210146147418f95b08047012436c81490045010e323801100ae00e4016801900861bdc02481490c8e0044011c3eb0046028a024c12102561f6c039957108d1010e02b80390032048403a826d005a04ac995809304f6041439e804301020124135817b012202a416592db04621a64a6440a986ae0c82048d42d1369020600c8075005a02040b7826a80871ba40218081092209bc18884c680eb00e401680190256048499580930292191c03a80110121024e3b0837d050a2142048c0570e7a02440dd94d91a1502460b781aa80eb0524095812126561ba4375807501220fac374806902de150a048c27b0002062c1f586d50616484c045c7bf059501e66a58d4f15d632d46a685c5111d01261bd957100021cf4b2190a502860fdc039802702ae0b5c44d88012526303c8978cd4803308b4016804912aa01e400c91ff0a924ec4290809300e6009c1f58112803300b41f5805700320124016808b02921cf404881bb1a6e226c7e493c51a8902464aa802d06b200e4901845505fa0baca14407980922554016809108aa55c404c881a809300b400c808b029200e402b807901521cf444c886f0c8e11047d191270eaa08c4024845f1f8e0fac24a80a280930d64031804905aa0b2c1f5820c80f300b400c808b029200e402b8079015347fc1f580a38e7a342c6a28ae51a321b1c65840798c8e3e8c893807921fa009cae480a9004606ec39e889b1f921ec46a2407988820d64125806305aa1a6403c408b86b209ec35b8143059a3bc4039806512aa55ca00cc02d00322554040808b0ded026e120827505c6044a045c02d0032022c0484099848211a2048c9550a921cdc290807305f611a420b408b80ae00b400c864712aa3bcc04086bb001200e4000844108aa55c404585f703763bac39e900d2cbe0e34626408b8a3a02ec396822a8103050c03983eb05f601a44b540198032052402b85050c8e002435d8079088247fc07840798e7a0146b2f8d36803300b439e827b028622644378791003201e402880910a91014613d824b00c6014418b82ca80f3015c01c827b005a191c22091270bfa08c403c80632316117c7e39449085a48cc4c39613063501e600082d105961a6419f82131aae303c9cc819b1bd1006603c8057007209ec0a18149005a1cf431d86eb0102006404580918a3e01a403982e2811706ec2a385771a8a22dc3a78afd10f2365a00cc0190496018c028849d05960c3436a408184f6052401686eb0c76015c000873d00f2226c7e4889910de06ec2fb85050c8e) (ReplayFast.packedGroup 6 0x2d0c5c7811105b23b02037c05700de1d8c004812701fa0ddc007864711c619c41f4873d11362004090812f878a297a090cb93156a2d0c5c78a2b16f501be07e83f10012015c07e800f07d201ba08ec0570012049c0298699006e03f400783770e7a0fa48f583f1020a01bc3b1811d1fae045436b86070ede1fd4090812f02830abc1e28a492be22a82097c20711e62d0c5c782d91e39049e0938b208243192c1548a0d17022d9c2c39582823b0fa41bb83af047a57343e88716822b002402980db8c8e0222037c73d022a056c15782a9024e1b5c1e280db1fa5014e037814900a608c407e8037299204741f480c180ae03f4007800922ce030208ec0fd00ae014c118812081232aec5e88bdf17862eec90f8ba080a701bc0a480fd00de015c30691eb020a003c1f48037001205ac048823522ce014ca6480c191821b5c0a0409197a22f7c5e180c7177501be07e83f1006e05843b1870301fa003c1bb800900ae1cf40488231023a04bc1f4866d0182226c582806f10021c9c29183c5154a27c45248a27151103065068ab516ce0444060412f8462238ca64812e82e70f14550411d8462015c00480d5160a18a41e28a9c81ab2cbc5c6409180ae00dc0b0870301fa003c1bb80090e7a0fa48f58105023a181c0608127046a2c14a64862725ca1b5c04840c18e7a2834479891712322e045c98ab516422d9c5a183fb0966161c06093b321e221e426880d5088e0d040c18830823b03f48f5810500ae003c1f4800902ee05cc0938235160a1c94314811c82e71cf40b9417780ae03f400783e902c20ddc004873d25ce189c0b981e1024d05ce5c98b8d2b122d0a0b0c0fd07e205820b5cb8117262d9c0638b7482c303f4007800900ae04540b0916711820f145528a93150211dc524416187d203f208ac8f30e7a2e045c98115288e2dd20adc73d00f2049c1e28aa5152627c452481f107f60d149d94127878a286a03cc8f317022e4c05e811516ea1c8c5a1403781fa01e40a483f1006d025e5c883c5154500de004864710b603f41f7807901fa00dc1ca8057001203f4007812700f200dc1b08033040e1d8c1bb860702b61a1479780971eb9056e02b873d01fa1dbc408800906c20ddc1d7933707ee026c4798b91189e2c82093c3610066081c32386bd024e3cbc04bc8f3046a025a01bc00906c2015c0198647040e1d8c07e800f06ee1cf41cc83e9072e08c416e81270cd201bc80691670ede148c3fa81a306663cbc76b8f0911e620140b08097035200da093c36100661af409340798012191c42d807882a71d844ce882280f303f41f880fd07de01e2093c207024e3cbc4f68b46825f2a841e28b8e80f303f403c839501fa003c1f487f701fa0ddc1f480570c8e0024019836100f204bc3b083af230243b47eb804706663a9c76b8f7b1f1e3c241e981ad15ad05060c88672825f01e4118805701fa0486007873d11362c147e486291ba2379c6d2847707d232c203cc00906c2015c01980fd001e0ddc39e83e923d604140978141047a410c6248153025a047c14682c726560d9c1ee889b112e409c0138783087606ec819883d0daa131c7cb8121050e0244240807882a747ac1bb83a7028b1d8417741418ec203f48f583e900ae0ddc007873d075e3f5c13f80f323020504096828d07ba04ac2fb81bb1ef23e341e98f0682830ddc3b08a87075e09fc10b87cb0b364c44879412f81fa47ac1f4800906c2015c019800f0c8e1af4087812f047a05040968133028905061b086470d7a1cf444d812b1f92050493c95af067208a40034145840e019c7978e4b054e23ca097c0090c8e1af402b80fd001e0fa48f5836100661cf47c78127025a226c7e4812b025e3f5c0a0d60f17022e4c23b8b74825f3e3c7bd83d323023c22095ccc9059e330c01c8cd8824f081c20d8f2e82432bcc13b8cbc80a71cf458288970e4a18a441e8d8100a614da08ecac30e263602087cb8b0d7a3d72085c361006603c642d80f08213287c22d8f6481fb015c07e8c1282031b5c04440fd8776002402b8b5681bb037455a40fb88ee2d0a043c73d156a2d0c5c98b750d8e2dea01bc88b0fca0d1ca21870d060e00dc04387a504220ad2078c6c31eb9036e5808a48818f230c20d886281834a043928238817b1d343a78b7081773d7415681751c7102c6ade905701720552054c3e90ac9026e04d80a38a5e18bc717409b85420a3c1538e3a81332f3455d8bdf17421b1c5e14023a01a2c143148022812f2f4450d81ef1575024e1bf80988117560456240818162123427b84ba80eb17dc0dd8fb880e749fc0c740638e9e079201ed407181d006650d83bd172d0026000943f0012015c4c74009845a01cc1f58075007a00640008057001205246098cfb00c61cf43238081143e19242248d451a1615dc2e0805081032ecc69b82370c520f3a031cc131a8a342c69b85c10a22018a004c07500ae191c004873d088a350203ac07327ae0fdc0a480570e7a226c7e48d451a161d3c3ba40738c8e004402b81491a16015c65880571a8a1d3c39e93f480d30fec44494ac80c718a407e405d8a22045c1f98b0880a31444a35896280931d34021c8990d624a2a01ec1490032015c39e864726fe00446928d0b1a8a00e63a785c9296e511a016c75d0589008e672844719e9006600c8597004602142f6802d10e6)))) (q (q (ReplayFast.packedGroup 6 0xcc1b080d51dae49243c680411d4e098499990fd041e001c7bd833d01723e3c0ce87c11e110056005803701fa003c00480570c8e0fa48f5828d07de005401a80af007e00a435f806b05fd00a60148b20807f09f4a3c40358e0213ac26f8178802b002c07e91eb023e0fbc146860d07d20fc401b800f0012015c32380150e5e00d401f804515ba56c424c84930656118c1748a87028e05bc05f861f0c4a1afc0448a1f01d2469c0198f92808b19ac16f802505d20114030963f08c603ac36d8a470d7e022450f81791d5e3cf478794832c1e201a030c081148e0182022cb8b0d7a00cc1b0960f1e122ad40be8b42807f191c02b800901fa00dc0058015006a0a348f5811f21fa0fbc1f48377001e1b54117956f2b9213940138a770eca291c01f80af0dba2a1c915403f95be03ac0b7861e806b03f4005828d23d6047c87e83ef0c1a0fc401b800f0012015c3239279075251e4012827d000e03ac35f8089124600d450f8304806b25947ea8834802b47ac08f83ef051a18341f88377001e273c00a83af047a2a1c0b787d10c49005687e815d0c0649e4a3c86d5004a06d413e8007092616c42db846301d60404310963f143e1afc08494831f623c3c7578f3d001a072c01a400b81fa0fc407e83ef002a002c3b0803701fa0ddc00480570e7a191c01f83e929ce049c02282310cda0b74033856f00de0244023804f0fde01ca048c76101460772037ca0d156a2e3c5b38b43012207b408882d92bd64f6c760406780ce03f2022c057001203f41bb80370016005401f812729ce0fa439e91eb012e0254022804d015202449d88173046a01bc06040a987d202a43f14095801603f401b8015007e02548f5409781fa00dc005801500cf18ec05195a8807f0ddc416401581fa0fc407e83ef00ae03f4007803f00161d8401b83770012191c093806700da05cc11a80c1002a0b74ade8005050243b4023806f099225943714073818205cc9d8806fa8fa014a00ac057001203f4323806d0182049c11a81730ec20ddc1f491eb020a08fc0378015008a013404b8bc90e72143c03989650215025e06081732b464ec4039c07300a501b6506806d156901be07e806923d5019e02b8009007e002c3b080fd06ee003c32383e90ade019c338812f010d019e1bb91eb02ae085c3e5403f81fa0fc407e83ef0c8e015c00480fd06ee002c3b0863b0eae09fc01f87390a1e1cf436b809700661ea4433888b0e12037415b86a90432283201fc63b0e723f1c424852107de04cc1f4839703461b5c08d804700660d8442d86c31c963c2476b8ea702c606b44f8400b81fa0fc400480fd006e002c3b183770c8e019c03783ef007e221411080a38e660ddc0a885690a1902465068ab516f62d0c5b381ed02220d6a01fc64700ae002407e837707b60fa4093876323d608cc11f842b009a01142b593b1007e2e3c5b38b5d149e12d2037c0fd07de015c00480fd006e002c09385912562019c3b18377001e0fa41ca909725ce1bf42b78229075e08f4ae68c490136382c74881691419019e07e8377006e002c3b180f30c8e002400783ef00ce0fa404480db007e0b74037801728f20ebc0a8958b053d01be4ce83af0572024201fc0570012049c11a80fd06ee003c8f5842b28f201bc1d7803f2b9a028a079d2b1024a146c3dd89ce80cf015c00480fd0c8e003c04480db024e00cc1b0823500ce043a06dc00900ae2ad407e8037001604d41f48b7b1686002407e8057141a07b439e80d5046207e41ad400b81fa0fc400540c1878a29d2005c0090c8e002c04480fd07de015c00480fd001e049c1f48029046a03ea014cb93017a2e3c0148b428017002406d80fd07de002a037c0fd00d303cc119400b8c8e1cf402b800901fa003c01b800b020a049c1f4839500d201bc84b81150182002402b80fd001e0fa41ca8069212e049c323873d020a01bc11a827d0d7e38e41568f5d205e5734790841b1ec50456a3c80c18d7e0bfa037ca0d17262ad45ba8b4303da1b1c5bd81b128ee2d72034c1270c8e025c0198361021e08d45c980bd00d22d0a005c0fd06ee002402b83e9072e0fbc118812701b6002c07d806e8123024406080b9031903eea64817280df2e3c1128b4280db2dd43708b668017015c00480fd07de0ddc1cb864705ba08c41f48037001e0354036806700de087436e80c10b3a1c3c00587a90529030604895492c0a1882048c8a503aa078c310406f84be011c02789650b3a1ea4196406d81fa0ddc1cb80090c8e0fbc16e83e9001e01bc00b821d00da1afc92490b92b9a2292037c2dd04be013c2a4872f28f256f2033c6bd06c201bc00b821d24922edc033406f84be0104a3c9248806f03f41f7803680a70f14532403780de052407e806f07e2014c01b8115023a08c409083e900ae03f400780090e7a030404891670ede04ac46087f52be20abc5c080fb172504863238009006e014c0378115023a22143b0805701fa0fc400783770e7a0fa433886d702a617dc0dd8087008e013c02082b3055e0a7444d93b11ca238fc7249033030251fc14094830435047602b80fd07e2003c004873d07d247ac30680c1012204140b5876f02560abc15488c881f703ec5ba406f81fa0fc401b8053023a08c402b8009024e03f439e80db00de0fa433686d72b961dbc3fa8141040e28344798ab516ce) (q (ReplayFast.packedGroup 6 0x40741ab80650b0a0e94165404380220054138803d8882008401140398022005412691b10d3200849cf8055009234da010d43f0022007400a8055049a165c01c824f08b21144014957104ea589417082d70086008401e40438b2e1d7407383af0616179c2089160807b379c6298deb0e82015a010c011002a0154126801d287e165c12785c100421d0460940218022093422c802900421d9c0214039812618d49d18028805b4e7c6c48c53269a014200ec02d003a595a016c01d1a1500263ae80930c6a09c49d28009089e1ce407f8026803b00749bf802d00565462016c01d26fe004400a8055049a00b46c0805d189900b69bf8753005a00de3328627273e304c0288cfa805b4dfc2208023a78233ea00ec011287e00541268a2300e23504a1f8011002a0074126963d0cce1164270401d80220054126943f144601c4530869918261d0494e40139bc2004c6e74015800e1fa2009d4331aa2367c27785c9203d0046a1f81492b3e00b43ae801d00460054008943f002602140e8402d802a0044a1f8013010a00ac07c8b3d0411004e00e943f002a0044009803104a6091401480f905c900a62cb85131f8e069a009c01d287e00540158011005207340e085970025007601c801480331be4a858eb8802b567c01b80730022005400e8061003100761a486e50dce02fca4685031ead0066039801500320044064943f003a304c064939f19f600b46a28d37083649d2016d39f176633ac57291d711c9007635c899f09aa03ac36d84930649005603980151826350401e943f00320044039939f003a00b41f68d37113621d45d98cb1074234f43f88699296900b669b804b07da07fc01695a31a1632c469e875306de4b22025c1ff005a0fb43ae81650c6a2f1404684ff2736412cab885850e72040c077402d8eba021a00ec03d287e006400880730eba0fd41be8a39005a007431a81430606161415d9156807b50fc00c801100e6350469b8d0b273e4d345d9803d0096351494583fb0111012e6a28cfb15ca33ac3b7928b0f9e106c472403d97664d349cf80831a8a33ec28880631a3200f41f68d3d0c5a32c48c2804a81130fb46584083a69a351467d8ae50a22045c45b870b0aee119a01ec63509260294151896104860654176924f02250066039801100321ae4b168db505b6144ca1f40199826004403980830ec209ec35a80e10c66074c17b93070462094c91891572b7e150ca24836b020a165c083838f0bc2006401e87fd05b21fcc7dd40838e82004403980890eba50fc2cb80850d5e004c07385c31a8234dc6758d0b17662b9468c876f010614543bb87f5237e3f7c1448d3c81130044039943f0b2e004c0428d451a6e1d0444d8fc90ede1f3c5728bb31a8233ac1a5925f0106182420d81a0810f270c17c88bc809732c41d08d3c8023567c02589d50021012e01b80870096004436f8308809700dc043875d002200ac39d804b011209ec35a8633260e174c2d2868909de4a72044c3090021021e01b801100561cec1b483708097004401cc00713bd0046692803718261d040088007176634bc0308d37287e00e436c8d3d0c5a226443e87c3196207241f6944f105e2b942e188788073001c6978d0b0e82351401c804b26fd00460088037829250fa008c011182500763ae801c80231d04008808717663504a1f834b0ede00dc3fa8d372c8603843748cb104620f5201bcd411766262c4c68d0b0e8200dc0448cfa806f00dc0e48cb0806f2ecc3a08d41113221f41d08d3d006e298438540118022021a044c5110af21d4c028896325020464086844b09de1c2a043cd0b1a8a304c2e4874f0e8222da039c0071a5d01be01581ce80c31d8423286b300c21d8423286b328a6074c027953a80cf011ca42406184f6074a02dc0cb1bbe015e316928c80971ae46da8826808b1d3490e40378c6a00dc35a81be806f037c01b40418096264201bc63508a6288ca3282531f8e202c17a87da80531ad431985a51591008e35a85d0803b0df4202814c802b1d8435a863301c209ec12b8696802709ac1d985db2c75002e5c485c716f1002622784572ae1001e3238057001203f4003801d002635241f4896d001e278c40983ef07f6065c49a40078016052407e83ef000e002c01b80fd0012015c00a80290c8e008c00782310e7a0e5402094fb01ae287c1e780d30c561e82020c3e901b213f444293b90992011c0a3818d037100a601186470462216c2d540238dae191c44282dd0ec20ddc31d873904620fa43538023104a00a43238a1f10b64032014c4710b2e0e8c30e4023892614b42cb86c300b5005607e800b07e2015c3238009006e001c1bb800f0e7a0fa48f5860d051a041408f82c712fe4cac01383dd086210ec02f8fd70daa021c00a962f143e008c7a883b11495008e32382a9046a195a00ac00f07d2021c323873d00660d8404c823501e1001e07e83ef002a03f41ca86470012005407e800f006e0b741f4800700ae033401180af0052454c35f91432491008e38084eb09be18840ac861c800f03f400a800b006e002400386dd001e0fa406682310c8e406401a872f19020104023804f12ca022401140418c8e0b74442823121fa0c9c07586db011200fc0528022807f0c9424e403586ee586a003c057001203f400783f1002a0fa406686c50c8e0b741188b8b0d7a) (ReplayFast.packedGroup 6 0xb2005c00907e2002a009c7b92491002e0098009072a004c004800b002a0fa40178105000200740148129023e47343328f4f28de11042189389076e33ea014ca6b209e199200ec02f000218340978b56802b0024005802f07d2004c082800f0002121400a8129023e47344cc86650d8200740b78138803b11049bf95831b0236246b98d6515e6563c3a688e6802b12140008a6b0cca115c03440138012002c1f78377072e00740098015006a092412c802907d2003c000805300560c0401b403d96ae010c025403586ee0e5c12c83ef000200f43608048802b00241bb800b001e00740098035002a0e5c124825900020fbc1f4857705ce014e935802904622d5c025823100872ecc39f8ceb00862b92028c73f11321fcc183876f102218246a58cb512c60fec0d78420809736245798d472b1e2eec04e83450c1237ccae68df0807f2eec39f8098802b0ddc1cb825904920fa41f78015007d01260a18998807f58bc4b282b100ce03140408bc5007d00d600e8013001600241bb83970492096401483e9001e000436080350fe21bda01ac00b00120ddc00980010d820e5c12482590b4a206a009c01d00120ddc005839704b209241f780350d26004c01e804580121ea407a800900020ddc1cb8231024e01b406080530e7e0f144f88043868a182201ed48f23c65214076401387de0ddc0008361072e0fa43d482c30d8200f401580d125be004c7748e57113e058c7e48a071b4e27da01ec6c10f520d8401995411f3900d62ce8577003a00241bb800b072e096412483ef0002202caf3865b0cba114c1b980352b020ddc00083970aee0fa4007858928f249ac161803d00864cc430b8b57078a059a021c40f22a500f69248b56806b0b0c1b08035075a492201ac58916ad007601e80090016003c00e803506ee0e5c12c824907de0fa4000937f028e050c8c091cd1fc6010c3978743075a0eac56280450092197c34c804b2b963ae42fb81bb1c063e1c78c8fa707a604aa025c65f0d3256ac388847f21e6163c52b8a8a8093003c2fb937f08821974024802b2b4606ec6a285e51f4d012675c8074808b1b0432f85a507361bda021c00906ee0e5c000814304b247340a3800f04920fa42d4865f008606341d74043a0b2415c98d848321e500f6004800b003a00d42cc403784aa3ae201ac377072e579c2e7401d8012002c01a93110b360ddc1cb83ef000200742cd9311040e0eac87990b9062a05543be80e515c900760008377072e0b0c10383e9001e0e1c058801d0e661964ac0814b006e022c0af85190bee0acc72a4037840e23cc03c802b1e8d00760008377003a0e5a01ac377015a0e5a00ed58d0161002e00483ef003a00240078001000e002c0828021078e01ca010cb87005600f200bc007002e0f1c6f18d9f1af6031c6e7401796de2df45c480c716c5002e0038009000200e400e800b001e0ddc1f48397002e00841e382310bf62c1c6ed8de31b3e33341a2860900b635440c288d11b7900865b78b89170e2d8c05e802b13b500760058009001e00dc00083e90c1a04b41f7801701b253ec06b4017800e00e400b83c7160e378c6cf81d71b9e0d1485181f12079005e5b78b7d15622e245c38b41170617240f8857f07f60112005c00907de002a009cf9d055a395a005c00900021af45c5800f006e001c1b0800b0042004c0828129007a43b40b6924880270004010800706c21af400780370026007400b803502e2450c0718624802f001c1b086bd0aee005c5c58b89170e02f475c401d800e003c1f4800100420b7401c83610d7a2e2c01b927921da41640238b31028e075c0ce800384aa2fcc42a8002802717ec007800100260f1c00e4021800e000401c83610d7a2e2c007803723d60a340828021007a583c93c800d013e1e345188a73054e02ea01ecb6f171207ec5c34039963a0f1c5ea4021a3d60414003800f0002004c1e38020801700241bb8037025a000430682dd07d20d8435e800f000e002c64080d70e5e001402783af2b1601ac01ad249169d002e0048037025a183400083610d7a003c003800b0e5e15142a4804f133a004c00bc1752491004e5b78b1d16fa2e245c38b83170a172430d400b801200dc096800f000e18340008b8b0016004ca7d936f0031002e004812d0c1a0fa40008361001e0ddc0058873002e08741d780352b16120c035817e801718341bb80010ce21af45c5800f000e15dc0ba80cd075e49241fb8b7d17122e1c0058200806f0004003802d836e2e1c1e28a988027004c6f14023960e33346de833b0196061c78040219b9e376c6f183911b3e47a441c401d9b9e378c2928d9e80130024acf4015889e115c40d40118c6e053c01340098022071c008800903d20052004d43f00220054126800900e2288c07c805500dd00266a08009003a0084008801500aa093401680391a6e342c9cf8d45113621d401185770f420ca44c192d480471d4c0118441006d00b6685943f002a004402a801d0042002401c939f005a15dc3d08d371a8a0a0c31687530eba0d24ad180e71fb6179c1b5823b011d00b600a801100aa00740108009007200f40088055049a199431387350e5a00b41a483f304763f3c1f584c10852534a01cc7710ded0026008943f003a005401080390012010c685400984e218d412685771a8a1d7400481650652))) (q (ReplayFast.packedGroup 5 0xfc400180ab0166001400483ef0002576c005800f10260ddc1b189950c6648c42b480a304160b02005c3770002000c05b80b5016602ac00d92ed114a003c40940099122000a002c003000e236c1de83c51286000448740038016000c3b1800906ee539c00282690c6648c44ca956709b247ac010800f009a004c01480268017000c0a48009000200140018223005e003c1f4800b0ec60ddc84b800d075e0544858809b16ad00360048003000a002c00083f1014e002c3b183770a364b9c09982270021002e1bb839704920964008813a800b000c0a480148007002c3b0800500120ddc001945308ca09241aa9230800b001c0048001001600b4002811f02524cac00c8761001a0094987400d8012002c3b08007000200b4002812d06ee105400b4005800e0024000800b005a003c1bb83e900be00241bb800b0ec2000c1f783e90dae15bc1cb8001110a001c16e800f005a0fc4140899d000a011c0a3918109f251fc0068d2f0056095442a8eb8801b19c4006802b0045005e00380090002002c001802d023e04a41b3932b025a003c1f88105002e1d841bb832b0fda099436b87d32c5e00741f78884803b0ddc00383e900620fbc2b780228033002c0048007000200b4007876106ee0fa401d86850015003616e8671027a008c2bb801880070024007800b00120ddc00e800324620034014c63306ee09241f4813e801b002400587610006003400e8377065622e41ca80218002264200ec00906ee002c0068145000609fc3198761246203dc3db801307e20004020813680270fc44ae400d8012003c009800906ee0fa4005805f002605740058761000600241bb83970c661ce419783e904b209247e3823107de0fc40008007023656347f185a908461f4c32f8699001a49ac00e8021060200f2010c00106c200dc0198ea51c8e3e447ca84ad01864bd200ec57707d2000401b803f006633ec6a2805115c9004e001800b00120ddc31987610e720e5c12c82491f8e0fc41f78045001a56344cc400d86ee0e5c12c83f10c660fbc3b0865d001a1f4c050400d86ee0e5cac68fe280070024007800907de001c0048001002a000c0968105004200e41b0800b0d86216c009811f02524cac1f8800104fe43b419583e90fa63f5c36a800d02463122001c009001e00241bb801507d2002c3b0803b0012005400e837700020fbc1cb83e9133a3f5c02383a700020fbc1bb839705ba0fc41f48147033a001c01c83610d86216c598800303ad0076004800107de0ddc1cb83e900161d84003803906c222140a98047009e152c2a485770e661b0c42d9307074e3f5c598803703ad005600380090002) (q (ReplayFast.packedGroup 2 0x34b3683ef001600541bb813100fe01ec0088013060248c4287801f257a01da00ac3c71219002eaed807d1236278c4b6893500160fec02c4013801200040018007001a59b40078a2c802300240008003000e001400683ef2cda0fc41f4893f03d5003648783c713a1002e5bf89dc80133ad400140058012) (ReplayFast.packedGroup 1 0x1800500025562002c00103e9000e0678001800a0524001800900020fa40078813000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40648 : (runProg 6 (evenMask 217) (s40648,get4 s40648 0) p40648).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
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
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6477 := (m.poolC false [20, 43] [57] 0 0 (by decide))
  have Z6481 := (m.poolC false [20, 46] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h32 h36 h46 h54 h61 h64 h75 h94 h96 h100 h119 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s40648 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3589,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z799,Z4760,Z799,Z799⟩,⟨Z1579,(R (R Z5352 u36 36) u100 100),Z1579,Z1579⟩,⟨Z2453,Z6585,Z2453,Z2453⟩⟩,⟨⟨Z247,Z3803,Z247,Z247⟩,⟨Z961,(R Z4874 u124 124),Z961,Z961⟩,⟨Z1879,(R Z5479 u124 124),Z1879,Z1879⟩,⟨(R u119 Z2644 119),Z6930,(R u119 Z2644 119),(R u119 Z2644 119)⟩⟩,⟨⟨(R u65 Z430 65),Z4120,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5041,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2072,(R (R Z5673 u36 36) u100 100),Z2072,Z2072⟩,⟨(R u119 Z2877 119),Z7337,(R u119 Z2877 119),(R u119 Z2877 119)⟩⟩,⟨⟨Z599,(R (R Z4491 u36 36) u100 100),Z599,Z599⟩,⟨(R u121 Z1277 121),(R Z5176 u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2249,(R Z5781 u124 124),Z2249,Z2249⟩,⟨(R (R Z3260 u125 125) u128 128),Z7656,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3649,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z845 65),(R (R Z4787 u36 36) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5377,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6744,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨(R u7 Z306 7),Z3859,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u28 Z981 28),(R Z4899 u124 124),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1921,(R (R Z5522 u36 36) u100 100),Z1921,Z1921⟩,⟨Z2671,Z6980,Z2671,Z2671⟩⟩,⟨⟨Z470,Z4200,Z470,Z470⟩,⟨(R u7 Z1135 7),(R Z5071 u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2119 121),(R (R Z5689 u36 36) u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2940 57),Z7409,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z649,(R Z4548 u124 124),Z649,Z649⟩,⟨Z1359,(R Z5233 u124 124),Z1359,Z1359⟩,⟨(R (R Z2294 u100 100) u124 124),Z5806,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3372,Z7783,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3715,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z891,Z4816,Z891,Z891⟩,⟨Z1712,Z5397,Z1712,Z1712⟩,⟨(R u121 Z2550 121),Z6816,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z334,Z3882,Z334,Z334⟩,⟨Z1006,Z4942,Z1006,Z1006⟩,⟨(R (R Z1971 u110 110) u118 118),Z5556,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R Z2717 u100 100) u124 124),Z7070,(R (R Z2717 u100 100) u124 124),(R (R Z2717 u100 100) u124 124)⟩⟩,⟨⟨(R u75 Z520 75),Z4284,(R u75 Z520 75),(R u75 Z520 75)⟩,⟨(R u32 Z1184 32),Z5109,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2177,(R (R (R Z5705 u36 36) u100 100) u124 124),Z2177,Z2177⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7475,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z689,Z4628,Z689,Z689⟩,⟨(R u28 Z1409 28),Z5282,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R Z2347 u125 125),Z5829,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3446⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3759,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z914,(R (R Z4848 u36 36) u100 100),Z914,Z914⟩,⟨(R Z1762 u100 100),(R (R Z5443 u36 36) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2608 u118 118) u122 122),Z6889,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z366 71),Z4052,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1050,(R (R Z4997 u36 36) u100 100),Z1050,Z1050⟩,⟨(R u71 Z2016 71),(R (R Z5656 u36 36) u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u119 Z2857 119),Z7159,(R u119 Z2857 119),(R u119 Z2857 119)⟩⟩,⟨⟨(R u28 Z558 28),Z4392,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R Z1230 u96 96),Z5150,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2220,Z5757,Z2220,Z2220⟩,⟨(R u121 Z3059 121),Z7535,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R Z4724 u124 124),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨(R u94 Z1476 94),Z5313,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2432,(R Z5860 u124 124),Z2432,Z2432⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3596,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z808 u96 96),Z4764,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1597,(R (R Z5356 u36 36) u100 100),Z1597,Z1597⟩,⟨Z2463,Z6716,Z2463,Z2463⟩⟩,⟨⟨Z270,Z3826,Z270,Z270⟩,⟨(R Z969 u67 67),(R Z4881 u124 124),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1898,Z5487,Z1898,Z1898⟩,⟨Z2649,Z6937,Z2649,Z2649⟩⟩,⟨⟨Z446,(R (R Z4144 u36 36) u100 100),Z446,Z446⟩,⟨Z1103,(R Z5049 u124 124),Z1103,Z1103⟩,⟨(R Z2079 u100 100),(R (R Z5677 u36 36) u100 100),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R (R (R Z2900 u54 54) u55 55) u64 64),Z7351,(R (R (R Z2900 u54 54) u55 55) u64 64),(R (R (R Z2900 u54 54) u55 55) u64 64)⟩⟩,⟨⟨Z615,(R (R Z4504 u36 36) u100 100),Z615,Z615⟩,⟨(R u28 Z1290 28),Z5182,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2258,(R Z5788 u124 124),Z2258,Z2258⟩,⟨Z3321,Z7683,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z35,Z3665,Z35,Z35⟩,⟨(R u65 Z853 65),Z4792,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1672 1),Z5382,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2509 57),Z6782,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z317 7),Z3863,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u28 Z985 28),(R (R Z4909 u36 36) u100 100),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1925,(R (R Z5526 u36 36) u100 100),Z1925,Z1925⟩,⟨Z2679,Z7001,Z2679,Z2679⟩⟩,⟨⟨Z480,Z4224,Z480,Z480⟩,⟨(R u7 Z1146 7),Z5079,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2126 121),(R (R Z5693 u36 36) u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2947 57),Z7430,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z653,Z4564,Z653,Z653⟩,⟨Z1385,(R (R Z5250 u36 36) u100 100),Z1385,Z1385⟩,⟨(R (R Z2316 u46 46) u61 61),Z5811,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3378,Z7792,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3722,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z899,(R Z4824 u124 124),Z899,Z899⟩,⟨Z1732,(R Z5406 u124 124),Z1732,Z1732⟩,⟨Z2563,Z6836,Z2563,Z2563⟩⟩,⟨⟨(R u7 Z338 7),Z3886,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1015,Z4948,Z1015,Z1015⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5570 u124 124),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),Z7078,(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R u75 Z529 75),Z4304,(R u75 Z529 75),(R u75 Z529 75)⟩,⟨(R u32 Z1196 32),(R (R Z5129 u36 36) u100 100),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R (R Z2187 u110 110) u122 122),Z5722,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u57 Z3021 57),Z7490,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z713 7),Z4656,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u32 (R u28 Z1413 28) 32),Z5287,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨Z2407,(R Z5835 u124 124),Z2407,Z2407⟩,Z3454⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z3775,(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨Z938,Z4859,Z938,Z938⟩,⟨(R Z1787 u36 36),(R (R Z5447 u36 36) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2613,Z6894,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z370 71),Z4068,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1062,Z5003,Z1062,Z1062⟩,⟨(R u119 (R u71 Z2022 71) 119),(R (R Z5660 u36 36) u100 100),(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨(R u119 Z2862 119),Z7168,(R u119 Z2862 119),(R u119 Z2862 119)⟩⟩,⟨⟨(R u28 Z566 28),Z4408,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R Z1234 u96 96),Z5156,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u75 Z2225 75),Z5763,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨(R u28 Z3080 28),Z7558,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨Z759,Z4737,Z759,Z759⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5318,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2437,(R Z5869 u124 124),Z2437,Z2437⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3619,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z814 1),Z4768,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1602 u96 96),(R (R Z5360 u36 36) u100 100),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6720,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨Z291,Z3830,Z291,Z291⟩,⟨Z973,Z4886,Z973,Z973⟩,⟨Z1903,Z5500,Z1903,Z1903⟩,⟨(R u119 Z2656 119),Z6955,(R u119 Z2656 119),(R u119 Z2656 119)⟩⟩,⟨⟨Z453,Z4172,Z453,Z453⟩,⟨(R u94 Z1110 94),(R Z5056 u124 124),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u57 Z2086 57),(R (R Z5681 u36 36) u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u119 Z2911 119),Z7379,(R u119 Z2911 119),(R u119 Z2911 119)⟩⟩,⟨⟨Z629,(R (R Z4512 u36 36) u100 100),Z629,Z629⟩,⟨(R u94 Z1319 94),(R Z5190 u124 124),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2269,Z5795,Z2269,Z2269⟩,⟨Z3335,Z7708,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3689,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z864,(R Z4797 u124 124),Z864,Z864⟩,⟨(R u65 Z1694 65),(R Z5388 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2522 57),Z6794,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u71 Z322 71),Z3874,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z989,Z4915,Z989,Z989⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R (R Z5530 u36 36) u100 100) u124 124),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2690 u36 36),Z7031,(R Z2690 u36 36),(R Z2690 u36 36)⟩⟩,⟨⟨Z485,Z4240,Z485,Z485⟩,⟨(R u119 (R u71 Z1165 71) 119),(R Z5086 u124 124),(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨Z2138,(R (R Z5697 u36 36) u100 100),Z2138,Z2138⟩,⟨(R u121 Z2957 121),Z7453,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4588,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u32 (R u28 Z1395 28) 32),(R (R Z5255 u36 36) u100 100),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2332,(R Z5816 u124 124),Z2332,Z2332⟩,⟨Z3386,Z7815,Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z87,Z3737,Z87,Z87⟩,⟨Z905,(R (R Z4840 u36 36) u100 100),Z905,Z905⟩,⟨Z1746,(R Z5415 u124 124),Z1746,Z1746⟩,⟨Z2584,Z6860,Z2584,Z2584⟩⟩,⟨⟨(R u7 Z342 7),Z3996,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1020 u92 92),(R Z4964 u124 124),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u7 Z1986 7),(R Z5579 u124 124),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u119 Z2758 119),Z7105,(R u119 Z2758 119),(R u119 Z2758 119)⟩⟩,⟨⟨(R u75 Z538 75),Z4328,(R u75 Z538 75),(R u75 Z538 75)⟩,⟨Z1209,(R (R Z5133 u36 36) u100 100),Z1209,Z1209⟩,⟨Z2194,(R Z5741 u124 124),Z2194,Z2194⟩,⟨(R u57 Z3031 57),Z7504,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4688 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1459,(R Z5296 u124 124),Z1459,Z1459⟩,⟨Z2420,(R Z5845 u124 124),Z2420,Z2420⟩,Z3470⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3782,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z943,Z4864,Z943,Z943⟩,⟨Z1791,(R (R Z5451 u36 36) u100 100),Z1791,Z1791⟩,⟨Z2629,Z6898,Z2629,Z2629⟩⟩,⟨⟨(R Z410 u11 11),Z4088,(R Z410 u11 11),(R Z410 u11 11)⟩,⟨Z1073,Z5016,Z1073,Z1073⟩,⟨(R Z2052 u36 36),(R (R Z5665 u36 36) u100 100),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u119 Z2866 119),Z7296,(R u119 Z2866 119),(R u119 Z2866 119)⟩⟩,⟨⟨(R u75 Z577 75),(R (R Z4469 u36 36) u100 100),(R u75 Z577 75),(R u75 Z577 75)⟩,⟨(R u57 Z1248 57),Z5160,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u75 Z2234 75),Z5771,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3211,Z7586,Z3211,Z3211⟩⟩,⟨⟨(R u32 Z774 32),(R Z4749 u124 124),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z5322,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2441,Z6057,Z2441,Z2441⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3642,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z825 1),Z4777,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u32 (R u28 Z1611 28) 32),(R Z5371 u124 124),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2489,Z6732,Z2489,Z2489⟩⟩,⟨⟨Z295,Z3840,Z295,Z295⟩,⟨Z977,(R Z4892 u124 124),Z977,Z977⟩,⟨Z1911,(R Z5504 u124 124),Z1911,Z1911⟩,⟨Z2666,Z6971,Z2666,Z2666⟩⟩,⟨⟨Z460,(R Z4183 u124 124),Z460,Z460⟩,⟨(R u94 Z1119 94),Z5063,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u57 Z2099 57),(R (R (R Z5685 u36 36) u100 100) u124 124),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2933 57),Z7392,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z641,Z4528,Z641,Z641⟩,⟨Z1341,(R (R Z5210 u36 36) u100 100),Z1341,Z1341⟩,⟨(R (R Z2289 u100 100) u124 124),Z5801,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3353,Z7723,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3707,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z884,Z4810,Z884,Z884⟩,⟨(R u65 Z1701 65),Z5392,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2542 121),Z6804,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z330 71),Z3878,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z999,Z4931,Z999,Z999⟩,⟨Z1951,Z5544,Z1951,Z1951⟩,⟨Z2705,Z7059,Z2705,Z2705⟩⟩,⟨⟨Z489,Z4256,Z489,Z489⟩,⟨(R u71 Z1172 71),(R Z5100 u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2161 u46 46),(R (R Z5701 u36 36) u100 100),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7459,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z679,Z4612,Z679,Z679⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5270,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5821 u124 124),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3413,Z7849,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z162,Z3750,Z162,Z162⟩,⟨Z910,(R (R Z4844 u36 36) u100 100),Z910,Z910⟩,⟨Z1758,Z5424,Z1758,Z1758⟩,⟨Z2590,Z6885,Z2590,Z2590⟩⟩,⟨⟨(R u71 Z362 71),Z4020,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1032,(R (R Z4992 u36 36) u100 100),Z1032,Z1032⟩,⟨(R u71 Z2007 71),(R Z5586 u124 124),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u119 Z2853 119),Z7141,(R u119 Z2853 119),(R u119 Z2853 119)⟩⟩,⟨⟨(R u75 (R Z544 u67 67) 75),Z4360,(R u75 (R Z544 u67 67) 75),(R u75 (R Z544 u67 67) 75)⟩,⟨Z1221,(R (R Z5137 u36 36) u100 100),Z1221,Z1221⟩,⟨(R Z2212 u11 11),(R Z5750 u124 124),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨(R u121 Z3055 121),Z7518,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z740 71),Z4708,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5305 u124 124),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2428,Z5854,Z2428,Z2428⟩,Z3495⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3787,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z948,Z4870,Z948,Z948⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z5462 u124 124),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R Z2639 u55 55),Z6920,(R Z2639 u55 55),(R Z2639 u55 55)⟩⟩,⟨⟨(R u65 Z422 65),Z4104,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1077,Z5025,Z1077,Z1077⟩,⟨Z2059,(R (R Z5669 u36 36) u100 100),Z2059,Z2059⟩,⟨(R u119 Z2873 119),Z7305,(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨Z585,(R (R Z4480 u36 36) u100 100),Z585,Z585⟩,⟨(R u121 Z1270 121),Z5166,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2243,Z5776,Z2243,Z2243⟩,⟨(R (R (R Z3235 u55 55) u61 61) u64 64),Z7640,(R (R (R Z3235 u55 55) u61 61) u64 64),(R (R (R Z3235 u55 55) u61 61) u64 64)⟩⟩,⟨⟨Z788,(R (R Z4756 u36 36) u100 100),Z788,Z788⟩,⟨(R u32 Z1554 32),(R (R Z5328 u36 36) u100 100),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2449,Z6333,Z2449,Z2449⟩,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3591,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z802,Z4761,Z802,Z802⟩,⟨Z1590,(R (R Z5353 u36 36) u100 100),Z1590,Z1590⟩,⟨Z2454,Z6689,Z2454,Z2454⟩⟩,⟨⟨Z267,Z3805,Z267,Z267⟩,⟨(R Z964 u67 67),Z4875,(R Z964 u67 67),(R Z964 u67 67)⟩,⟨Z1893,Z5483,Z1893,Z1893⟩,⟨(R u119 Z2645 119),Z6933,(R u119 Z2645 119),(R u119 Z2645 119)⟩⟩,⟨⟨(R u65 Z431 65),Z4124,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5042,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2076,(R (R Z5674 u36 36) u100 100),Z2076,Z2076⟩,⟨Z2878,Z7339,Z2878,Z2878⟩⟩,⟨⟨Z602,(R (R Z4492 u36 36) u100 100),Z602,Z602⟩,⟨(R u121 Z1279 121),Z5178,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2252,Z5782,Z2252,Z2252⟩,⟨Z3317,Z7658,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3651,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z847 65),Z4788,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1659,Z5378,Z1659,Z1659⟩,⟨(R Z2505 u128 128),Z6746,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u7 Z314 7),Z3860,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z982,(R Z4901 u124 124),Z982,Z982⟩,⟨Z1922,(R (R Z5523 u36 36) u100 100),Z1922,Z1922⟩,⟨Z2673,Z6983,Z2673,Z2673⟩⟩,⟨⟨Z473,(R (R Z4208 u36 36) u100 100),Z473,Z473⟩,⟨(R u7 Z1137 7),Z5072,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2121 121),(R (R Z5690 u36 36) u100 100),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2941 57),Z7412,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z650,Z4552,Z650,Z650⟩,⟨(R u75 Z1379 75),(R (R Z5247 u36 36) u100 100),(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨Z2295,Z5808,Z2295,Z2295⟩,⟨Z3373,Z7787,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3716,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z892,Z4817,Z892,Z892⟩,⟨Z1717,(R Z5401 u124 124),Z1717,Z1717⟩,⟨(R u121 Z2551 121),Z6818,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z335 7),Z3883,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1008,Z4944,Z1008,Z1008⟩,⟨(R Z1973 u118 118),(R Z5557 u124 124),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z2718 u100 100) u124 124),Z7071,(R (R Z2718 u100 100) u124 124),(R (R Z2718 u100 100) u124 124)⟩⟩,⟨⟨(R u75 Z522 75),Z4292,(R u75 Z522 75),(R u75 Z522 75)⟩,⟨(R u32 Z1191 32),(R Z5113 u124 124),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R (R Z2183 u110 110) u122 122),(R (R Z5706 u36 36) u100 100),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3018,Z7479,Z3018,Z3018⟩⟩,⟨⟨(R u94 Z692 94),Z4636,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u28 Z1410 28),(R Z5283 u124 124),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2401,(R Z5830 u124 124),Z2401,Z2401⟩,Z3447⟩⟩,⟨⟨⟨Z181,Z3760,Z181,Z181⟩,⟨Z915,Z4856,Z915,Z915⟩,⟨Z1763,(R (R Z5444 u36 36) u100 100),Z1763,Z1763⟩,⟨(R Z2610 u122 122),Z6890,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u71 Z367 71),Z4056,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1054,(R (R Z4999 u36 36) u100 100),Z1054,Z1054⟩,⟨(R u71 Z2018 71),(R (R Z5657 u36 36) u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u119 Z2858 119),Z7163,(R u119 Z2858 119),(R u119 Z2858 119)⟩⟩,⟨⟨(R u28 Z560 28),Z4396,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1231,Z5151,Z1231,Z1231⟩,⟨Z2221,Z5758,Z2221,Z2221⟩,⟨(R u121 Z3060 121),Z7537,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u75 (R u71 Z749 71) 75),(R Z4732 u124 124),(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨Z1485,(R (R Z5315 u36 36) u100 100),Z1485,Z1485⟩,⟨Z2433,(R Z5862 u124 124),Z2433,Z2433⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3610,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z809 u96 96),Z4765,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1598,(R (R Z5357 u36 36) u100 100),Z1598,Z1598⟩,⟨Z2472,Z6717,Z2472,Z2472⟩⟩,⟨⟨Z286,Z3827,Z286,Z286⟩,⟨Z970,Z4882,Z970,Z970⟩,⟨Z1899,(R Z5492 u124 124),Z1899,Z1899⟩,⟨(R u119 Z2651 119),Z6940,(R u119 Z2651 119),(R u119 Z2651 119)⟩⟩,⟨⟨Z447,Z4148,Z447,Z447⟩,⟨(R u94 Z1104 94),Z5050,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R Z2081 u100 100),(R (R (R Z5678 u36 36) u100 100) u124 124),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R (R Z2902 u54 54) u55 55) u64 64),Z7362,(R (R (R Z2902 u54 54) u55 55) u64 64),(R (R (R Z2902 u54 54) u55 55) u64 64)⟩⟩,⟨⟨Z620,(R (R (R Z4505 u36 36) u100 100) u124 124),Z620,Z620⟩,⟨(R u28 Z1291 28),Z5184,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2261,Z5791,Z2261,Z2261⟩,⟨Z3325,Z7701,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3670,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z854 65),Z4793,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1674 1),Z5384,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2512 57),Z6789,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z318 71),Z3866,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z986,Z4910,Z986,Z986⟩,⟨Z1928,(R (R Z5527 u36 36) u100 100),Z1928,Z1928⟩,⟨Z2681,Z7005,Z2681,Z2681⟩⟩,⟨⟨Z481,Z4228,Z481,Z481⟩,⟨(R u71 Z1158 71),Z5081,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2128 121),(R (R Z5694 u36 36) u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7432,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z654,Z4568,Z654,Z654⟩,⟨(R u75 Z1386 75),(R (R Z5252 u36 36) u100 100),(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5812 u124 124),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3382,Z7801,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3729,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z902,Z4825,Z902,Z902⟩,⟨(R Z1735 u36 36),Z5407,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2576,Z6837,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z339 7),Z3976,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1017 u92 92),(R Z4950 u124 124),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1977,Z5572,Z1977,Z1977⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),Z7091,(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R u75 Z531 75),(R Z4308 u124 124),(R u75 Z531 75),(R u75 Z531 75)⟩,⟨(R u32 Z1197 32),(R (R Z5130 u36 36) u100 100),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z5723 u124 124),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u57 Z3022 57),Z7497,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z714 7),Z4660,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u28 Z1414 28),Z5288,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2413,(R Z5837 u124 124),Z2413,Z2413⟩,Z3455⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),Z3776,(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,⟨Z940,Z4860,Z940,Z940⟩,⟨(R Z1788 u36 36),(R (R Z5448 u36 36) u100 100),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2616,Z6895,Z2616,Z2616⟩⟩,⟨⟨Z386,(R (R Z4076 u36 36) u100 100),Z386,Z386⟩,⟨Z1067,(R Z5010 u124 124),Z1067,Z1067⟩,⟨(R u119 (R u71 Z2023 71) 119),(R (R (R Z5661 u36 36) u100 100) u124 124),(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨(R u119 Z2863 119),Z7170,(R u119 Z2863 119),(R u119 Z2863 119)⟩⟩,⟨⟨(R u75 Z573 75),Z4412,(R u75 Z573 75),(R u75 Z573 75)⟩,⟨Z1235,Z5157,Z1235,Z1235⟩,⟨(R u75 Z2228 75),(R Z5766 u124 124),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R u28 Z3091 28),Z7562,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u32 Z761 32),(R (R Z4739 u36 36) u100 100),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5319,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2438,(R Z5871 u124 124),Z2438,Z2438⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z817 1),(R (R Z4772 u36 36) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1603 u96 96),(R (R (R Z5361 u36 36) u100 100) u124 124),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6725,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨Z292,Z3833,Z292,Z292⟩,⟨Z974,(R Z4887 u124 124),Z974,Z974⟩,⟨Z1905,(R Z5501 u124 124),Z1905,Z1905⟩,⟨(R u119 Z2657 119),Z6957,(R u119 Z2657 119),(R u119 Z2657 119)⟩⟩,⟨⟨Z456,Z4176,Z456,Z456⟩,⟨(R u94 Z1113 94),Z5057,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u57 Z2089 57),(R (R Z5682 u36 36) u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u119 Z2914 119),Z7384,(R u119 Z2914 119),(R u119 Z2914 119)⟩⟩,⟨⟨Z632,Z4516,Z632,Z632⟩,⟨(R u94 Z1320 94),(R Z5192 u124 124),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2272,Z5796,Z2272,Z2272⟩,⟨Z3337,Z7710,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3690,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z875,Z4798,Z875,Z875⟩,⟨(R u65 Z1695 65),Z5389,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2535 121),Z6795,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z324 71),Z3875,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u28 Z990 28),Z4918,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5531 u36 36) u100 100),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2693,Z7032,Z2693,Z2693⟩⟩,⟨⟨Z486,Z4244,Z486,Z486⟩,⟨(R u71 Z1167 71),Z5087,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2145,(R (R Z5698 u36 36) u100 100),Z2145,Z2145⟩,⟨(R u121 Z2961 121),Z7456,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4596,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u28 Z1398 28),(R (R (R Z5256 u36 36) u100 100) u124 124),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2334,Z5818,Z2334,Z2334⟩,⟨Z3388,Z7827,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3738,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z906,(R (R Z4841 u36 36) u100 100),Z906,Z906⟩,⟨Z1755,(R Z5417 u124 124),Z1755,Z1755⟩,⟨(R Z2585 u54 54),Z6869,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4004 u36 36) u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1021 u92 92),(R (R Z4967 u36 36) u100 100),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u7 Z1990 7),Z5580,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u119 Z2761 119),Z7114,(R u119 Z2761 119),(R u119 Z2761 119)⟩⟩,⟨⟨(R u75 (R Z540 u67 67) 75),Z4340,(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨Z1212,(R (R Z5134 u36 36) u100 100),Z1212,Z1212⟩,⟨Z2200,Z5744,Z2200,Z2200⟩,⟨(R u57 Z3032 57),Z7508,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z733 71),Z4692,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1461,Z5298,Z1461,Z1461⟩,⟨Z2423,(R Z5848 u124 124),Z2423,Z2423⟩,Z3488⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3783,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z944,Z4865,Z944,Z944⟩,⟨Z1805,(R (R (R Z5452 u36 36) u100 100) u124 124),Z1805,Z1805⟩,⟨Z2633,Z6899,Z2633,Z2633⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),Z4092,(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨Z1074,(R Z5019 u124 124),Z1074,Z1074⟩,⟨(R Z2053 u36 36),(R (R Z5666 u36 36) u100 100),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u119 Z2868 119),Z7298,(R u119 Z2868 119),(R u119 Z2868 119)⟩⟩,⟨⟨(R u75 Z579 75),(R (R Z4471 u36 36) u100 100),(R u75 Z579 75),(R u75 Z579 75)⟩,⟨(R u57 Z1253 57),Z5161,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u75 Z2235 75),(R Z5772 u124 124),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R (R (R Z3232 u55 55) u61 61) u64 64),Z7628,(R (R (R Z3232 u55 55) u61 61) u64 64),(R (R (R Z3232 u55 55) u61 61) u64 64)⟩⟩,⟨⟨(R u32 Z777 32),Z4750,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z5323,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2444,Z6065,Z2444,Z2444⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3644,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z827 1),(R Z4782 u124 124),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5374,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2498,Z6733,Z2498,Z2498⟩⟩,⟨⟨Z296,Z3841,Z296,Z296⟩,⟨(R u28 Z978 28),Z4893,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1914,(R Z5506 u124 124),Z1914,Z1914⟩,⟨Z2667,Z6973,Z2667,Z2667⟩⟩,⟨⟨Z461,(R Z4184 u124 124),Z461,Z461⟩,⟨(R Z1125 u118 118),Z5064,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2112 121),(R (R Z5686 u36 36) u100 100),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2935 57),Z7393,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z644,Z4536,Z644,Z644⟩,⟨(R u28 Z1343 28),(R Z5220 u124 124),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R Z2291 u124 124),Z5802,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3355,Z7727,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3708,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z885,(R Z4811 u124 124),Z885,Z885⟩,⟨(R u65 Z1703 65),Z5393,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2544 121),Z6807,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z331 71),Z3879,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1000,(R Z4935 u124 124),Z1000,Z1000⟩,⟨Z1954,Z5546,Z1954,Z1954⟩,⟨(R (R Z2713 u100 100) u124 124),Z7062,(R (R Z2713 u100 100) u124 124),(R (R Z2713 u100 100) u124 124)⟩⟩,⟨⟨Z490,(R (R Z4268 u36 36) u100 100),Z490,Z490⟩,⟨(R u119 (R u71 Z1174 71) 119),(R (R Z5103 u36 36) u100 100),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨(R Z2162 u46 46),(R (R Z5702 u36 36) u100 100),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7464,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u94 Z681 94),(R Z4616 u124 124),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R u32 (R u28 Z1405 28) 32),(R Z5275 u124 124),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5824,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3415⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3754,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z911,(R (R Z4845 u36 36) u100 100),Z911,Z911⟩,⟨(R Z1759 u100 100),Z5425,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2596,Z6886,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z363 71),Z4028,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1044,(R (R Z4993 u36 36) u100 100),Z1044,Z1044⟩,⟨(R u71 Z2010 71),(R (R Z5653 u36 36) u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u119 Z2854 119),Z7148,(R u119 Z2854 119),(R u119 Z2854 119)⟩⟩,⟨⟨(R u75 (R Z545 u67 67) 75),(R Z4364 u124 124),(R u75 (R Z545 u67 67) 75),(R u75 (R Z545 u67 67) 75)⟩,⟨Z1224,Z5139,Z1224,Z1224⟩,⟨(R Z2213 u11 11),(R Z5752 u124 124),(R Z2213 u11 11),(R Z2213 u11 11)⟩,⟨(R u121 Z3056 121),Z7519,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u75 (R u71 Z742 71) 75),Z4712,(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5308 u124 124),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2429,(R Z5855 u124 124),Z2429,Z2429⟩,Z3498⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3789,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z952,Z4871,Z952,Z952⟩,⟨(R (R Z1816 u67 67) u100 100),(R Z5471 u124 124),(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,⟨(R u119 Z2640 119),Z6923,(R u119 Z2640 119),(R u119 Z2640 119)⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),Z4108,(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨Z1079,Z5026,Z1079,Z1079⟩,⟨Z2064,(R (R (R Z5670 u36 36) u100 100) u124 124),Z2064,Z2064⟩,⟨(R u119 Z2874 119),Z7316,(R u119 Z2874 119),(R u119 Z2874 119)⟩⟩,⟨⟨Z587,(R (R Z4484 u36 36) u100 100),Z587,Z587⟩,⟨(R u121 Z1271 121),(R Z5170 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2245,(R Z5777 u124 124),Z2245,Z2245⟩,⟨(R u119 Z3254 119),Z7641,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨Z791,Z4757,Z791,Z791⟩,⟨(R u32 Z1557 32),Z5330,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2450,Z6477,Z2450,Z2450⟩,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3594,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z805 u96 96),Z4762,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1592,(R (R Z5354 u36 36) u100 100),Z1592,Z1592⟩,⟨Z2459,Z6713,Z2459,Z2459⟩⟩,⟨⟨Z268,Z3806,Z268,Z268⟩,⟨(R Z966 u67 67),Z4877,(R Z966 u67 67),(R Z966 u67 67)⟩,⟨Z1894,Z5485,Z1894,Z1894⟩,⟨(R u119 Z2646 119),Z6934,(R u119 Z2646 119),(R u119 Z2646 119)⟩⟩,⟨⟨Z440,Z4128,Z440,Z440⟩,⟨(R (R Z1101 u30 30) u54 54),Z5044,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z2077 u100 100),(R (R Z5675 u36 36) u100 100),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z2897,Z7349,Z2897,Z2897⟩⟩,⟨⟨Z605,(R (R Z4496 u36 36) u100 100),Z605,Z605⟩,⟨Z1282,Z5180,Z1282,Z1282⟩,⟨Z2254,(R Z5784 u124 124),Z2254,Z2254⟩,⟨Z3318,Z7665,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3661,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z849 65),Z4789,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1663 1),(R Z5380 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6764,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩⟩,⟨⟨(R u7 Z315 7),Z3861,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z983,(R Z4903 u124 124),Z983,Z983⟩,⟨Z1923,(R (R Z5524 u36 36) u100 100),Z1923,Z1923⟩,⟨Z2675,Z6988,Z2675,Z2675⟩⟩,⟨⟨Z476,Z4216,Z476,Z476⟩,⟨(R u7 Z1141 7),Z5073,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2123 121),(R (R (R Z5691 u36 36) u100 100) u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2945 57),Z7421,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z651,Z4556,Z651,Z651⟩,⟨(R u75 Z1381 75),(R (R Z5248 u36 36) u100 100),(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨Z2310,(R Z5809 u124 124),Z2310,Z2310⟩,⟨Z3375,Z7788,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3718,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z894,Z4820,Z894,Z894⟩,⟨Z1720,Z5402,Z1720,Z1720⟩,⟨Z2556,Z6827,Z2556,Z2556⟩⟩,⟨⟨(R u7 Z336 7),Z3884,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1009,Z4945,Z1009,Z1009⟩,⟨(R (R Z1974 u110 110) u118 118),Z5561,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2719,Z7073,Z2719,Z2719⟩⟩,⟨⟨(R u75 Z523 75),Z4296,(R u75 Z523 75),(R u75 Z523 75)⟩,⟨(R u32 Z1193 32),(R (R Z5127 u36 36) u100 100),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R (R Z2185 u110 110) u122 122),(R (R (R Z5707 u36 36) u100 100) u124 124),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u57 Z3019 57),Z7483,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z700 u110 110),(R Z4644 u124 124),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u32 (R u28 Z1411 28) 32),Z5284,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨Z2402,Z5831,Z2402,Z2402⟩,Z3451⟩⟩,⟨⟨⟨Z184,Z3762,Z184,Z184⟩,⟨Z916,(R Z4857 u124 124),Z916,Z916⟩,⟨(R Z1764 u100 100),(R (R Z5445 u36 36) u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R Z2611 u118 118) u122 122),Z6892,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z368 71),Z4060,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1056,(R (R (R Z5000 u36 36) u100 100) u124 124),Z1056,Z1056⟩,⟨(R u119 (R u71 Z2019 71) 119),(R (R Z5658 u36 36) u100 100),(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨(R u119 Z2859 119),Z7164,(R u119 Z2859 119),(R u119 Z2859 119)⟩⟩,⟨⟨(R u28 Z563 28),Z4400,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R Z1232 u96 96),Z5153,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u75 Z2222 75),(R Z5759 u124 124),(R u75 Z2222 75),(R u75 Z2222 75)⟩,⟨(R Z3069 u124 124),Z7544,(R Z3069 u124 124),(R Z3069 u124 124)⟩⟩,⟨⟨(R u71 Z751 71),Z4733,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1487,Z5316,Z1487,Z1487⟩,⟨Z2434,(R Z5864 u124 124),Z2434,Z2434⟩,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3613,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z810 u96 96),(R Z4766 u124 124),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R Z1600 u96 96),(R (R Z5358 u36 36) u100 100),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6718,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨Z288,Z3828,Z288,Z288⟩,⟨Z971,Z4883,Z971,Z971⟩,⟨Z1900,(R Z5497 u124 124),Z1900,Z1900⟩,⟨(R u119 Z2652 119),Z6942,(R u119 Z2652 119),(R u119 Z2652 119)⟩⟩,⟨⟨Z450,Z4156,Z450,Z450⟩,⟨Z1105,(R Z5052 u124 124),Z1105,Z1105⟩,⟨(R Z2082 u100 100),(R (R Z5679 u36 36) u100 100),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7366,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z625,(R (R (R Z4507 u36 36) u100 100) u124 124),Z625,Z625⟩,⟨(R u28 Z1302 28),(R Z5185 u124 124),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2264 u36 36),Z5793,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3326,Z7702,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3675,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z856 65),Z4794,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1689 65),Z5385,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2518 57),Z6791,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z320 71),Z3868,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u28 Z987 28),Z4912,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1931,(R (R Z5528 u36 36) u100 100),Z1931,Z1931⟩,⟨Z2684,Z7007,Z2684,Z2684⟩⟩,⟨⟨Z482,Z4232,Z482,Z482⟩,⟨(R u71 Z1161 71),Z5082,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2131,(R (R Z5695 u36 36) u100 100),Z2131,Z2131⟩,⟨(R u121 Z2955 121),Z7440,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z657,Z4572,Z657,Z657⟩,⟨(R u75 Z1387 75),(R (R Z5253 u36 36) u100 100),(R u75 Z1387 75),(R u75 Z1387 75)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5814 u124 124),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3384,Z7806,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3733,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z903,(R (R Z4838 u36 36) u100 100),Z903,Z903⟩,⟨Z1743,(R Z5410 u124 124),Z1743,Z1743⟩,⟨(R Z2581 u54 54),Z6848,(R Z2581 u54 54),(R Z2581 u54 54)⟩⟩,⟨⟨(R u7 Z340 7),Z3984,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1018 u92 92),Z4951,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u7 Z1981 7),(R Z5575 u124 124),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7092,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u75 Z532 75),Z4316,(R u75 Z532 75),(R u75 Z532 75)⟩,⟨(R u32 Z1200 32),(R (R Z5131 u36 36) u100 100),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2189,(R Z5730 u124 124),Z2189,Z2189⟩,⟨(R u57 Z3029 57),Z7499,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4668 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1447,(R Z5290 u124 124),Z1447,Z1447⟩,⟨Z2415,Z5838,Z2415,Z2415⟩,Z3456⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u100 100),Z3778,(R (R Z191 u67 67) u100 100),(R (R Z191 u67 67) u100 100)⟩,⟨Z941,Z4862,Z941,Z941⟩,⟨(R Z1789 u36 36),(R (R Z5449 u36 36) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2621,Z6896,Z2621,Z2621⟩⟩,⟨⟨Z387,Z4080,Z387,Z387⟩,⟨Z1070,Z5013,Z1070,Z1070⟩,⟨Z2030,(R (R Z5663 u36 36) u100 100),Z2030,Z2030⟩,⟨(R u119 Z2864 119),Z7294,(R u119 Z2864 119),(R u119 Z2864 119)⟩⟩,⟨⟨(R u75 Z574 75),(R Z4416 u124 124),(R u75 Z574 75),(R u75 Z574 75)⟩,⟨(R u57 Z1239 57),Z5158,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u75 Z2230 75),Z5768,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨(R Z3092 u64 64),Z7564,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u32 Z770 32),Z4745,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z5320,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2439,Z6029,Z2439,Z2439⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z819 1),Z4774,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1604 u96 96),(R (R Z5362 u36 36) u100 100),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2485,Z6726,Z2485,Z2485⟩⟩,⟨⟨Z293,Z3837,Z293,Z293⟩,⟨(R u28 Z975 28),Z4888,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1908,Z5502,Z1908,Z1908⟩,⟨(R u119 Z2658 119),Z6960,(R u119 Z2658 119),(R u119 Z2658 119)⟩⟩,⟨⟨Z458,Z4180,Z458,Z458⟩,⟨Z1114,Z5059,Z1114,Z1114⟩,⟨(R u57 Z2095 57),(R (R Z5683 u36 36) u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2923,Z7386,Z2923,Z2923⟩⟩,⟨⟨Z635,Z4520,Z635,Z635⟩,⟨(R u94 Z1331 94),(R (R Z5196 u36 36) u100 100),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2275,Z5797,Z2275,Z2275⟩,⟨Z3351,Z7719,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3691,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z877,Z4799,Z877,Z877⟩,⟨(R u65 Z1698 65),Z5390,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2538 121),Z6802,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z325 71),Z3876,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z993,(R Z4919 u124 124),Z993,Z993⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5540 u124 124),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2696,Z7055,Z2696,Z2696⟩⟩,⟨⟨Z487,(R Z4248 u124 124),Z487,Z487⟩,⟨(R u71 Z1169 71),(R (R Z5090 u36 36) u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2157 u46 46),(R (R Z5699 u36 36) u100 100),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2962 121),Z7457,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4600,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u32 (R u28 Z1399 28) 32),(R Z5266 u124 124),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2336,Z5819,Z2336,Z2336⟩,⟨Z3390,Z7843,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3739,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z908,(R (R Z4842 u36 36) u100 100),Z908,Z908⟩,⟨Z1756,(R (R Z5419 u36 36) u100 100),Z1756,Z1756⟩,⟨(R Z2586 u54 54),Z6878,(R Z2586 u54 54),(R Z2586 u54 54)⟩⟩,⟨⟨(R u7 Z344 7),Z4008,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1022 u92 92),Z4969,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u7 Z1992 7),(R Z5582 u124 124),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7124,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u75 (R Z541 u67 67) 75),Z4348,(R u75 (R Z541 u67 67) 75),(R u75 (R Z541 u67 67) 75)⟩,⟨Z1215,(R (R Z5135 u36 36) u100 100),Z1215,Z1215⟩,⟨Z2206,(R Z5745 u124 124),Z2206,Z2206⟩,⟨(R u57 Z3033 57),Z7510,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u75 (R u71 Z736 71) 75),Z4696,(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨Z1464,(R Z5301 u124 124),Z1464,Z1464⟩,⟨Z2426,(R Z5850 u124 124),Z2426,Z2426⟩,Z3489⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3784,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z945,(R Z4866 u124 124),Z945,Z945⟩,⟨(R (R Z1813 u67 67) u100 100),(R (R Z5453 u36 36) u100 100),(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,⟨(R Z2634 u55 55),Z6917,(R Z2634 u55 55),(R Z2634 u55 55)⟩⟩,⟨⟨(R u65 Z418 65),Z4096,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1075,Z5021,Z1075,Z1075⟩,⟨(R Z2055 u36 36),(R (R Z5667 u36 36) u100 100),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u119 Z2869 119),Z7301,(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨(R u75 Z581 75),(R (R Z4472 u36 36) u100 100),(R u75 Z581 75),(R u75 Z581 75)⟩,⟨(R u57 Z1254 57),(R Z5163 u124 124),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2236,Z5773,Z2236,Z2236⟩,⟨(R (R (R Z3233 u55 55) u61 61) u64 64),Z7634,(R (R (R Z3233 u55 55) u61 61) u64 64),(R (R (R Z3233 u55 55) u61 61) u64 64)⟩⟩,⟨⟨Z780,Z4751,Z780,Z780⟩,⟨(R (R u94 Z1547 94) u96 96),(R Z5325 u124 124),(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨Z2446,Z6257,Z2446,Z2446⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3645,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z840 65),Z4784,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1614 32),Z5375,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6735,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩⟩,⟨⟨Z297,Z3854,Z297,Z297⟩,⟨(R u28 Z979 28),(R Z4896 u124 124),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1919,(R Z5508 u124 124),Z1919,Z1919⟩,⟨Z2668,Z6976,Z2668,Z2668⟩⟩,⟨⟨Z467,Z4188,Z467,Z467⟩,⟨Z1129,Z5067,Z1129,Z1129⟩,⟨(R u121 Z2115 121),(R (R Z5687 u36 36) u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2937 57),Z7399,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z646,Z4540,Z646,Z646⟩,⟨(R u28 Z1346 28),(R (R Z5223 u36 36) u100 100),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R (R Z2292 u100 100) u124 124),Z5804,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3357,Z7728,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3710,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z887,Z4812,Z887,Z887⟩,⟨(R u65 Z1704 65),(R Z5395 u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2547 121),Z6814,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z332 71),Z3880,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1002,Z4937,Z1002,Z1002⟩,⟨Z1957,(R Z5549 u124 124),Z1957,Z1957⟩,⟨(R Z2714 u124 124),Z7064,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨Z491,Z4272,Z491,Z491⟩,⟨(R u119 (R u71 Z1175 71) 119),Z5105,(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨Z2164,(R (R (R Z5703 u36 36) u100 100) u124 124),Z2164,Z2164⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7466,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u94 Z684 94),Z4620,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R u32 (R u28 Z1406 28) 32),Z5276,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5826 u124 124),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3441⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3756,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z912,(R (R Z4846 u36 36) u100 100),Z912,Z912⟩,⟨(R Z1760 u100 100),Z5426,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2602,Z6887,Z2602,Z2602⟩⟩,⟨⟨(R u71 Z364 71),Z4036,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1046,(R (R Z4995 u36 36) u100 100),Z1046,Z1046⟩,⟨(R u71 Z2012 71),(R (R Z5654 u36 36) u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u119 Z2855 119),Z7154,(R u119 Z2855 119),(R u119 Z2855 119)⟩⟩,⟨⟨Z546,(R (R Z4376 u36 36) u100 100),Z546,Z546⟩,⟨Z1227,(R Z5146 u124 124),Z1227,Z1227⟩,⟨Z2216,Z5755,Z2216,Z2216⟩,⟨(R u121 Z3057 121),Z7520,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4716 u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5310 u124 124),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2430,Z5856,Z2430,Z2430⟩,Z3500⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3799,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z954,Z4872,Z954,Z954⟩,⟨(R Z1817 u67 67),Z5476,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2642,Z6926,Z2642,Z2642⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),Z4112,(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨Z1082,(R Z5027 u124 124),Z1082,Z1082⟩,⟨Z2070,(R (R Z5671 u36 36) u100 100),Z2070,Z2070⟩,⟨(R u119 Z2875 119),Z7332,(R u119 Z2875 119),(R u119 Z2875 119)⟩⟩,⟨⟨Z590,(R (R Z4488 u36 36) u100 100),Z590,Z590⟩,⟨(R u121 Z1274 121),Z5172,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2246,Z5778,Z2246,Z2246⟩,⟨(R u119 Z3255 119),Z7652,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨Z795,Z4758,Z795,Z795⟩,⟨(R u32 Z1560 32),(R Z5338 u124 124),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2451,Z6481,Z2451,Z2451⟩,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3595,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z807 u96 96),Z4763,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1595,(R (R Z5355 u36 36) u100 100),Z1595,Z1595⟩,⟨Z2461,Z6715,Z2461,Z2461⟩⟩,⟨⟨Z269,Z3823,Z269,Z269⟩,⟨(R Z968 u67 67),Z4880,(R Z968 u67 67),(R Z968 u67 67)⟩,⟨Z1897,(R Z5486 u124 124),Z1897,Z1897⟩,⟨Z2647,Z6935,Z2647,Z2647⟩⟩,⟨⟨Z441,Z4136,Z441,Z441⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5045 u124 124),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z2078 u100 100),(R (R Z5676 u36 36) u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R (R (R Z2899 u54 54) u55 55) u64 64),Z7350,(R (R (R Z2899 u54 54) u55 55) u64 64),(R (R (R Z2899 u54 54) u55 55) u64 64)⟩⟩,⟨⟨Z609,(R (R Z4500 u36 36) u100 100),Z609,Z609⟩,⟨Z1288,(R Z5181 u124 124),Z1288,Z1288⟩,⟨Z2255,(R Z5786 u124 124),Z2255,Z2255⟩,⟨Z3319,Z7682,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3663,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u65 Z851 65),Z4791,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1666 1),Z5381,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2507,Z6780,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z316 7),Z3862,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u28 Z984 28),Z4904,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1924,(R (R Z5525 u36 36) u100 100),Z1924,Z1924⟩,⟨Z2677,Z6990,Z2677,Z2677⟩⟩,⟨⟨Z479,Z4220,Z479,Z479⟩,⟨(R u7 Z1143 7),(R (R Z5076 u36 36) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2125 121),(R (R Z5692 u36 36) u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2946 57),Z7428,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z652,Z4560,Z652,Z652⟩,⟨(R u75 Z1384 75),(R (R Z5249 u36 36) u100 100),(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨Z2313,Z5810,Z2313,Z2313⟩,⟨Z3376,Z7791,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3719,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z897,Z4821,Z897,Z897⟩,⟨Z1729,Z5403,Z1729,Z1729⟩,⟨Z2560,Z6835,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z337 7),Z3885,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1012,Z4946,Z1012,Z1012⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5564 u124 124),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2738,Z7076,Z2738,Z2738⟩⟩,⟨⟨(R u75 Z525 75),Z4300,(R u75 Z525 75),(R u75 Z525 75)⟩,⟨Z1195,(R (R Z5128 u36 36) u100 100),Z1195,Z1195⟩,⟨(R Z2186 u122 122),(R Z5715 u124 124),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z3020 57),Z7484,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z707 7),Z4652,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5285,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨Z2404,(R Z5833 u124 124),Z2404,Z2404⟩,Z3452⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3763,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z917,Z4858,Z917,Z917⟩,⟨Z1765,(R (R Z5446 u36 36) u100 100),Z1765,Z1765⟩,⟨(R (R Z2612 u118 118) u122 122),Z6893,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z369 71),Z4064,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1058,(R (R Z5001 u36 36) u100 100),Z1058,Z1058⟩,⟨(R u71 Z2021 71),(R (R Z5659 u36 36) u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u119 Z2860 119),Z7167,(R u119 Z2860 119),(R u119 Z2860 119)⟩⟩,⟨⟨Z564,Z4404,Z564,Z564⟩,⟨(R Z1233 u96 96),(R Z5155 u124 124),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u75 Z2224 75),Z5760,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3079,Z7549,Z3079,Z3079⟩⟩,⟨⟨Z758,Z4735,Z758,Z758⟩,⟨(R Z1499 u125 125),Z5317,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2435,(R Z5868 u124 124),Z2435,Z2435⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3615,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z811,Z4767,Z811,Z811⟩,⟨(R Z1601 u96 96),(R (R Z5359 u36 36) u100 100),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6719,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨Z289,Z3829,Z289,Z289⟩,⟨(R u28 Z972 28),Z4884,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1902,Z5498,Z1902,Z1902⟩,⟨Z2655,Z6950,Z2655,Z2655⟩⟩,⟨⟨Z452,Z4168,Z452,Z452⟩,⟨(R u94 Z1107 94),(R Z5054 u124 124),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2083,(R (R Z5680 u36 36) u100 100),Z2083,Z2083⟩,⟨(R u119 Z2910 119),Z7375,(R u119 Z2910 119),(R u119 Z2910 119)⟩⟩,⟨⟨Z626,(R (R (R Z4508 u36 36) u100 100) u124 124),Z626,Z626⟩,⟨(R Z1313 u30 30),(R Z5188 u124 124),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R Z2267 u36 36),(R Z5794 u124 124),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3327,Z7703,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3677,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z859,Z4795,Z859,Z859⟩,⟨(R u65 Z1692 65),Z5387,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2521 57),Z6793,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 Z321 71),Z3873,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u28 Z988 28),Z4914,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1937,(R (R Z5529 u36 36) u100 100),Z1937,Z1937⟩,⟨(R Z2689 u36 36),Z7014,(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨Z484,Z4236,Z484,Z484⟩,⟨(R u71 Z1163 71),Z5084,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2136,(R (R (R Z5696 u36 36) u100 100) u124 124),Z2136,Z2136⟩,⟨(R u121 Z2956 121),Z7442,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z663,(R Z4584 u124 124),Z663,Z663⟩,⟨(R Z1389 u92 92),(R (R Z5254 u36 36) u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5815,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3385,Z7813,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3735,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z904,(R (R Z4839 u36 36) u100 100),Z904,Z904⟩,⟨Z1744,(R Z5413 u124 124),Z1744,Z1744⟩,⟨(R Z2582 u54 54),Z6852,(R Z2582 u54 54),(R Z2582 u54 54)⟩⟩,⟨⟨(R u7 Z341 7),Z3988,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1019,(R (R Z4954 u36 36) u100 100),Z1019,Z1019⟩,⟨(R u7 Z1984 7),Z5576,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u119 Z2757 119),Z7096,(R u119 Z2757 119),(R u119 Z2757 119)⟩⟩,⟨⟨(R u75 Z535 75),(R (R Z4324 u36 36) u100 100),(R u75 Z535 75),(R u75 Z535 75)⟩,⟨Z1205,(R (R Z5132 u36 36) u100 100),Z1205,Z1205⟩,⟨Z2191,(R Z5736 u124 124),Z2191,Z2191⟩,⟨(R u57 Z3030 57),Z7503,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z720 7),Z4680,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1458,Z5294,Z1458,Z1458⟩,⟨Z2418,(R Z5841 u124 124),Z2418,Z2418⟩,Z3458⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u100 100),Z3780,(R (R Z192 u67 67) u100 100),(R (R Z192 u67 67) u100 100)⟩,⟨Z942,Z4863,Z942,Z942⟩,⟨(R Z1790 u36 36),(R (R Z5450 u36 36) u100 100),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2623,Z6897,Z2623,Z2623⟩⟩,⟨⟨(R u1 Z392 1),Z4084,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1072,Z5015,Z1072,Z1072⟩,⟨Z2044,(R (R Z5664 u36 36) u100 100),Z2044,Z2044⟩,⟨(R u119 Z2865 119),Z7295,(R u119 Z2865 119),(R u119 Z2865 119)⟩⟩,⟨⟨(R u75 Z576 75),Z4420,(R u75 Z576 75),(R u75 Z576 75)⟩,⟨(R u57 Z1242 57),Z5159,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u75 Z2233 75),Z5769,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z7584,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z771,Z4746,Z771,Z771⟩,⟨(R u126 (R u94 Z1544 94) 126),Z5321,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2440,Z6041,Z2440,Z2440⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3633,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z823 1),Z4775,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1605,Z5368,Z1605,Z1605⟩,⟨Z2487,Z6729,Z2487,Z2487⟩⟩,⟨⟨Z294,Z3839,Z294,Z294⟩,⟨Z976,Z4889,Z976,Z976⟩,⟨Z1909,Z5503,Z1909,Z1909⟩,⟨Z2663,Z6969,Z2663,Z2663⟩⟩,⟨⟨Z459,(R Z4181 u124 124),Z459,Z459⟩,⟨(R u94 Z1116 94),(R (R Z5061 u36 36) u100 100),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u57 Z2097 57),(R (R Z5684 u36 36) u100 100),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R Z2930 u118 118) u128 128),Z7390,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨Z638,Z4524,Z638,Z638⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z5206 u124 124),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2281,(R Z5800 u124 124),Z2281,Z2281⟩,⟨Z3352,Z7720,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3696,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z882,(R (R Z4801 u36 36) u100 100),Z882,Z882⟩,⟨(R u65 Z1700 65),Z5391,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2541 121),Z6803,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z326 71),Z3877,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z997,Z4930,Z997,Z997⟩,⟨(R (R Z1950 u46 46) u54 54),Z5542,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2699,Z7056,Z2699,Z2699⟩⟩,⟨⟨Z488,Z4252,Z488,Z488⟩,⟨(R u119 (R u71 Z1171 71) 119),Z5096,(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨(R Z2159 u46 46),(R (R (R Z5700 u36 36) u100 100) u124 124),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2963 121),Z7458,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4604,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u32 (R u28 Z1400 28) 32),Z5268,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2339,Z5820,Z2339,Z2339⟩,⟨Z3410,Z7846,Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3741,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z909,(R (R Z4843 u36 36) u100 100),Z909,Z909⟩,⟨Z1757,Z5421,Z1757,Z1757⟩,⟨Z2589,Z6879,Z2589,Z2589⟩⟩,⟨⟨(R u71 Z361 71),Z4012,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1023,(R Z4977 u124 124),Z1023,Z1023⟩,⟨(R u7 Z1995 7),(R Z5584 u124 124),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u119 Z2852 119),Z7126,(R u119 Z2852 119),(R u119 Z2852 119)⟩⟩,⟨⟨(R u75 (R Z543 u67 67) 75),Z4356,(R u75 (R Z543 u67 67) 75),(R u75 (R Z543 u67 67) 75)⟩,⟨Z1220,(R (R (R Z5136 u36 36) u100 100) u124 124),Z1220,Z1220⟩,⟨Z2210,(R Z5748 u124 124),Z2210,Z2210⟩,⟨(R u57 Z3034 57),Z7513,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4704 u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5304,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2427,(R Z5852 u124 124),Z2427,Z2427⟩,Z3491⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3786,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z947,Z4867,Z947,Z947⟩,⟨(R (R Z1814 u67 67) u100 100),Z5461,(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨(R Z2635 u55 55),Z6919,(R Z2635 u55 55),(R Z2635 u55 55)⟩⟩,⟨⟨(R u65 Z421 65),Z4100,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1076,Z5022,Z1076,Z1076⟩,⟨Z2058,(R (R Z5668 u36 36) u100 100),Z2058,Z2058⟩,⟨(R u119 Z2872 119),Z7303,(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨Z583,(R (R Z4476 u36 36) u100 100),Z583,Z583⟩,⟨(R u121 Z1265 121),Z5164,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2242,Z5774,Z2242,Z2242⟩,⟨(R (R Z3234 u61 61) u64 64),Z7639,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z785,Z4754,Z785,Z785⟩,⟨Z1553,Z5326,Z1553,Z1553⟩,⟨Z2448,Z6313,Z2448,Z2448⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3647,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z843 65),Z4785,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5376,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6737,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩⟩,⟨⟨Z298,Z3858,Z298,Z298⟩,⟨Z980,Z4897,Z980,Z980⟩,⟨Z1920,(R (R Z5521 u36 36) u100 100),Z1920,Z1920⟩,⟨Z2670,Z6978,Z2670,Z2670⟩⟩,⟨⟨Z469,Z4192,Z469,Z469⟩,⟨(R u7 Z1132 7),Z5068,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2117 121),(R (R Z5688 u36 36) u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2939 57),Z7407,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z647,Z4544,Z647,Z647⟩,⟨Z1352,Z5229,Z1352,Z1352⟩,⟨(R (R Z2293 u100 100) u124 124),(R Z5805 u124 124),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3359,Z7774,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3713,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z888,(R (R Z4814 u36 36) u100 100),Z888,Z888⟩,⟨Z1706,Z5396,Z1706,Z1706⟩,⟨(R u121 Z2548 121),Z6815,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z3881,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1003,(R (R Z4940 u36 36) u100 100),Z1003,Z1003⟩,⟨Z1963,Z5552,Z1963,Z1963⟩,⟨(R (R Z2716 u100 100) u124 124),Z7069,(R (R Z2716 u100 100) u124 124),(R (R Z2716 u100 100) u124 124)⟩⟩,⟨⟨Z492,Z4276,Z492,Z492⟩,⟨Z1182,Z5106,Z1182,Z1182⟩,⟨Z2171,(R (R Z5704 u36 36) u100 100),Z2171,Z2171⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7470,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u94 Z686 94),Z4624,(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R u32 (R u28 Z1407 28) 32),Z5280,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨(R (R Z2346 u110 110) u125 125),Z5828,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3443⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3758,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z913,(R (R (R Z4847 u36 36) u100 100) u124 124),Z913,Z913⟩,⟨(R Z1761 u100 100),(R Z5429 u124 124),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2607 u118 118) u122 122),Z6888,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4044 u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1049,(R (R Z4996 u36 36) u100 100),Z1049,Z1049⟩,⟨(R u119 (R u71 Z2013 71) 119),(R (R Z5655 u36 36) u100 100),(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,⟨(R u119 Z2856 119),Z7158,(R u119 Z2856 119),(R u119 Z2856 119)⟩⟩,⟨⟨Z557,Z4380,Z557,Z557⟩,⟨(R Z1229 u96 96),Z5148,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u75 Z2219 75),Z5756,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R u121 Z3058 121),Z7531,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z746 71),Z4720,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u94 Z1475 94),(R Z5312 u124 124),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2431,(R Z5858 u124 124),Z2431,Z2431⟩,Z3501⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3801,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z958,Z4873,Z958,Z958⟩,⟨Z1871,Z5478,Z1871,Z1871⟩,⟨Z2643,Z6928,Z2643,Z2643⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R Z4116 u124 124),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨Z1088,(R Z5040 u124 124),Z1088,Z1088⟩,⟨Z2071,(R (R Z5672 u36 36) u100 100),Z2071,Z2071⟩,⟨(R u119 Z2876 119),Z7334,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨(R Z598 u92 92),(R (R Z4489 u36 36) u100 100),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u121 Z1276 121),Z5174,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2248,Z5780,Z2248,Z2248⟩,⟨(R u119 Z3257 119),Z7654,(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩,⟨⟨Z797,Z4759,Z797,Z797⟩,⟨Z1566,Z5339,Z1566,Z1566⟩,⟨Z2452,Z6513,Z2452,Z2452⟩,Z3570⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40648 ok40648)
