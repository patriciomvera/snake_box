import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s20449 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 128653330300956) (lf 155653) (lf 155653)) (node (lf 1035923583015338118) (lf 8486511197877514797142) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449747535) (lf 972886378545872966) (lf 7449747535) (lf 7449747535)) (lf 1728691)) (node (node (lf 918828892453732493) (lf 1008923970718318632) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12819226795) (lf 6494001588452941152268) (lf 12819226795) (lf 12819226795)) (lf 8191327264458147414166) (lf 3211529)) (node (node (lf 14295670933) (lf 139650057355316) (lf 14295670933) (lf 14295670933)) (node (lf 1531963) (lf 7969849206241004863510) (lf 1531963) (lf 1531963)) (lf 17114587295) (lf 3293511)) (node (node (lf 2214846487) (lf 128656551526476) (lf 2214846487) (lf 2214846487)) (node (lf 1679557) (lf 909818391173873702) (lf 1679557) (lf 1679557)) (lf 109412288176133265261609034) (lf 3408255))) (node (node (node (lf 873787397950718084) (lf 9371900838335818137628) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 89464347790445215167578120) (lf 1144046255204139120) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 12396716473473078771728) (lf 17114783975)) (node (node (lf 2214731789) (lf 7822230229749414133804) (lf 2214731789) (lf 2214731789)) (node (lf 3959857203) (lf 936825695689637900) (lf 3959857203) (lf 3959857203)) (lf 1777879) (lf 3211543)) (node (node (lf 14429905047) (lf 1035926878395613236) (lf 14429905047) (lf 14429905047)) (node (lf 4094124061) (lf 6125039693076896153626) (lf 4094124061) (lf 4094124061)) (lf 9445746397716005191888) (lf 3359063)) (node (node (lf 14966579351) (lf 139652339056726) (lf 14966579351) (lf 14966579351)) (node (lf 8486466157489704943750) (lf 891806191687614506) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 7315497005) (lf 12214255627))) (node (node (node (lf 13221798021) (lf 12080021544) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131661) (lf 7969732104954111623176) (lf 26941055131661) (lf 26941055131661)) (lf 5839151123) (lf 761917)) (node (node (lf 14027071633) (lf 11543707692) (lf 14027071633) (lf 14027071633)) (node (lf 103915996995749) (lf 7969930269934786052116) (lf 103915996995749) (lf 103915996995749)) (lf 122059885199514) (lf 3227943)) (node (node (lf 118757994446984) (lf 8855355989767643299894) (lf 118757994446984) (lf 118757994446984)) (node (lf 105015911309487) (lf 7674638256163890004000) (lf 105015911309487) (lf 105015911309487)) (lf 15772442787) (lf 3359083)) (node (node (lf 2886000675) (lf 8634031101774372962380) (lf 2886000675) (lf 2886000675)) (node (lf 118761216049288) (lf 7969885249331675054128) (lf 118761216049288) (lf 118761216049288)) (lf 69826438291535) (lf 1144030862645379156))) (node (node (node (lf 106507) (lf 15033172008) (lf 106507) (lf 106507)) (node (lf 8707709976289488486540) (lf 5903633720499123699724) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 990910679573217476) (lf 140754603131102)) (node (node (lf 7748434236364146507923) (lf 1053936878858616876) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642742935) (lf 720658410730946582) (lf 105015642742935) (lf 105015642742935)) (lf 14832803997) (lf 3277113)) (node (node (lf 15944730714125) (lf 126456320278586) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235326147) (lf 7969741127546529169444) (lf 15235326147) (lf 15235326147)) (lf 127008828350631) (lf 3408249)) (node (node (lf 11611185315) (lf 1080976068808933452) (lf 11611185315) (lf 11611185315)) (node (lf 100344827939109294114947140) (lf 891817186803892286) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 974965) (lf 7822230220953321111580)))) (node (node (node (node (lf 548875) (lf 7822338307344378200092) (lf 548875) (lf 548875)) (node (lf 2751782949) (lf 8855491115348650704982) (lf 2751782949) (lf 2751782949)) (node (lf 7449731143) (lf 8191327257303536304202) (lf 7449731143) (lf 7449731143)) (lf 958517)) (node (node (lf 1187975) (lf 1035951066443415592) (lf 1187975) (lf 1187975)) (node (lf 62125695688745) (lf 7010555458514021908492) (lf 62125695688745) (lf 62125695688745)) (lf 9076798001593970114710) (lf 3195149)) (node (node (lf 117110136283269) (lf 7896161325630509187124) (lf 117110136283269) (lf 117110136283269)) (node (lf 94905178124558541550665770) (lf 7969885235038023893014) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 53332690018385) (lf 3457357)) (node (node (lf 4228112411) (lf 117661971955796) (lf 4228112411) (lf 4228112411)) (node (lf 1613957) (lf 972868785957175334) (lf 1613957) (lf 1613957)) (lf 109412288176132714901618730) (lf 10470088732))) (node (node (node (lf 1409392645) (lf 1035913684256079900) (lf 1409392645) (lf 1409392645)) (node (lf 102816082665643) (lf 792724801734443046) (lf 102816082665643) (lf 102816082665643)) (lf 16174948557) (lf 16577781943)) (node (node (lf 3288473609) (lf 100067101294636) (lf 3288473609) (lf 3288473609)) (node (lf 12148170915) (lf 6125012668180596998164) (lf 12148170915) (lf 12148170915)) (lf 1843417) (lf 3326231)) (node (node (lf 10134659209) (lf 837769594302578742) (lf 10134659209) (lf 10134659209)) (node (lf 12685107381) (lf 7969741122048971030554) (lf 12685107381) (lf 12685107381)) (lf 9445746397715736690848) (lf 3244383)) (node (node (lf 1297054836638056464) (lf 128658296356966) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 14564335815) (lf 7969930282029413957674) (lf 14564335815) (lf 14564335815)) (lf 15906726061) (lf 15436144742))) (node (node (node (lf 319495) (lf 918834384642424872) (lf 319495) (lf 319495)) (node (lf 90673421238057828838834188) (lf 7969741112153366380552) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 14295916691) (lf 2105533)) (node (node (lf 1543675923) (lf 8633995055385167888428) (lf 1543675923) (lf 1543675923)) (node (lf 103366241173652) (lf 999880488519450644) (lf 103366241173652) (lf 103366241173652)) (lf 6510321693) (lf 3260715)) (node (node (lf 10404098780955983101962) (lf 8855392018564662329398) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 140200551833759) (lf 7969849211738563002400) (lf 140200551833759) (lf 140200551833759)) (lf 15839543460) (lf 3285391)) (node (node (lf 12013838499) (lf 8634040108973627719756) (lf 12013838499) (lf 12013838499)) (node (lf 13893214411) (lf 909823888732012592) (lf 13893214411) (lf 13893214411)) (lf 62129856716849) (lf 1080990363466727526))) (node (node (node (lf 1155085) (lf 983080) (lf 1155085) (lf 1155085)) (node (lf 3288719403) (lf 675616916899020812) (lf 3288719403) (lf 3288719403)) (lf 990910679573102740) (lf 140204243140798)) (node (node (lf 10182981059645083369476) (lf 7896026217641687826484) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1107989974220161190) (lf 7969741119849947774998) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 69825498701903) (lf 3473723)) (node (node (lf 85837127663780156267462668) (lf 139650460008506) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 14161633475) (lf 7969786163542802956324) (lf 14161633475) (lf 14161633475)) (lf 127008761233574) (lf 3506553)) (node (node (lf 11611185285) (lf 8486511196778003169364) (lf 11611185285) (lf 11611185285)) (node (lf 114912724082885) (lf 909831585313407038) (lf 114912724082885) (lf 114912724082885)) (lf 974931) (lf 7822239228152575868956)))) (node (node (node (node (lf 1204357) (lf 8855355975473992138780) (lf 1204357) (lf 1204357)) (node (lf 7046766631) (lf 9371999954911015813216) (lf 7046766631) (lf 7046766631)) (node (lf 14966989007) (lf 972891876104011856) (lf 14966989007) (lf 14966989007)) (lf 8121147479)) (node (node (lf 1302663) (lf 1080992560946429992) (lf 1302663) (lf 1302663)) (node (lf 11216124826914795094032) (lf 792710507210866700) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 66526963769431) (lf 3162383)) (node (node (lf 10256777031044682629126) (lf 8855392017465150701620) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 855787295844221098) (lf 7969903249436533407766) (lf 855787295844221098) (lf 855787295844221098)) (lf 12986944728738600517664) (lf 3244369)) (node (node (lf 10805829787) (lf 131955623329876) (lf 10805829787) (lf 10805829787)) (node (lf 12027664488512300269574) (lf 7969786166841337839658) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 129758144315562) (lf 12080021511))) (node (node (node (lf 9463472261) (lf 837764092583575592) (lf 9463472261) (lf 9463472261)) (node (lf 129205167022243) (lf 972874284790382640) (lf 129205167022243) (lf 129205167022243)) (lf 132505178579089) (lf 8121032793)) (node (node (lf 9731940489) (lf 837764096744439852) (lf 9731940489) (lf 9731940489)) (node (lf 12282388627) (lf 765693307493105684) (lf 12282388627) (lf 12282388627)) (lf 14967005387) (lf 3490077)) (node (node (lf 14563860617) (lf 123157516910646) (lf 14563860617) (lf 14563860617)) (node (lf 12685058205) (lf 7969849208440028119066) (lf 12685058205) (lf 12685058205)) (lf 1892579) (lf 3408225)) (node (node (lf 123705863954589) (lf 131957099724906) (lf 123705863954589) (lf 123705863954589)) (node (lf 14027366537) (lf 7231979457584931782704) (lf 14027366537) (lf 14027366537)) (lf 1941709) (lf 16107044875))) (node (node (node (lf 1368199) (lf 100063611633704) (lf 1368199) (lf 1368199)) (node (lf 95119232770189) (lf 7969786148149640167432) (lf 95119232770189) (lf 95119232770189)) (lf 1728707) (lf 140753327849660)) (node (node (lf 10403094675) (lf 8634031084182186917932) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 693636812966674454) (lf 1499191) (lf 1499191)) (lf 1843421) (lf 3522861)) (node (node (lf 10537361555) (lf 1035927977907241014) (lf 10537361555) (lf 10537361555)) (node (lf 1144019321196232862) (lf 7674755349754201849888) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 1892455) (lf 3441009)) (node (node (lf 15235080355) (lf 8855446073854818779212) (lf 15235080355) (lf 15235080355)) (node (lf 13893198019) (lf 936845486496284720) (lf 13893198019) (lf 13893198019)) (lf 13577312605488510795824) (lf 10469310492))) (node (node (node (lf 112710479126669) (lf 1035940071326973992) (lf 112710479126669) (lf 112710479126669)) (node (lf 3154468903) (lf 6493947545257412608012) (lf 3154468903) (lf 3154468903)) (lf 52232775720983) (lf 141304291786976)) (node (node (lf 99516339626131) (lf 112162266251316) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653868811560468630) (lf 765694407004733462) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 17114603743) (lf 3309887)) (node (node (lf 88521223348365) (lf 1053944575440011322) (lf 88521223348365) (lf 88521223348365)) (node (lf 1459208065340948484) (lf 972867686445547556) (lf 1459208065340948484) (lf 1459208065340948484)) (lf 66528037642343) (lf 3391869)) (node (node (lf 56627600613411) (lf 8855473099850629562452) (lf 56627600613411) (lf 56627600613411)) (node (lf 8707854109071898132676) (lf 104460987465790) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 811059) (lf 8633913981795782049820)))) (node (node (node (node (lf 1335431) (lf 8486457122796149047324) (lf 1335431) (lf 1335431)) (node (lf 7046766629) (lf 1080990362460094566) (lf 7046766629) (lf 7046766629)) (lf 62127843434573) (lf 8523800631)) (node (node (lf 1695903) (lf 1144046255204073512) (lf 1695903) (lf 1695903)) (node (lf 131953275027628) (lf 891789699013197836) (lf 131953275027628) (lf 131953275027628)) (lf 14564384981) (lf 3326223)) (node (node (lf 12282159251) (lf 963869284357554228) (lf 12282159251) (lf 12282159251)) (node (lf 855786745484361882) (lf 936831193247776790) (lf 855786745484361882) (lf 855786745484361882)) (lf 141302345490593) (lf 3424597)) (node (node (lf 10671579287) (lf 126458199326806) (lf 10671579287) (lf 10671579287)) (node (lf 15503777987) (lf 7674701312056231444522) (lf 15503777987) (lf 15503777987)) (lf 7315742797) (lf 1080962875676033076))) (node (node (node (lf 11074117765) (lf 1080958476085461032) (lf 11074117765) (lf 11074117765)) (node (lf 1053944578930204834) (lf 7969624018563054534664) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 132506252353681) (lf 1007675)) (node (node (lf 10805715081) (lf 123156845821996) (lf 10805715081) (lf 10805715081)) (node (lf 3557187605) (lf 7674701299961603538964) (lf 3557187605) (lf 3557187605)) (lf 122060556353738) (lf 3244321)) (node (node (lf 87970997764232) (lf 12214796342) (lf 87970997764232) (lf 87970997764232)) (node (lf 69823216705583) (lf 936833391868379162) (lf 69823216705583) (lf 69823216705583)) (lf 15772475619) (lf 3424615)) (node (node (lf 15100813457) (lf 139654083887216) (lf 15100813457) (lf 15100813457)) (node (lf 972891882010476680) (lf 8191210149419573297200) (lf 972891882010476680) (lf 972891882010476680)) (lf 69826572574827) (lf 963886877550231636))) (node (node (node (lf 1188959098322862084) (lf 1144016568389681192) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 103915460010125) (lf 7969930263337716285448) (lf 103915460010125) (lf 103915460010125)) (lf 102762974726248130400632852) (lf 14093884496544902398014)) (node (node (lf 12013723795) (lf 8634085127377715462188) (lf 12013723795) (lf 12013723795)) (node (lf 7986405415) (lf 7010483406417541988374) (lf 7986405415) (lf 7986405415)) (lf 15101305045) (lf 3522869)) (node (node (lf 837756402579759250) (lf 112162668904506) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 5033746499) (lf 972865487422292000) (lf 5033746499) (lf 5033746499)) (lf 61029808365639) (lf 3473779)) (node (node (lf 1351717) (lf 1035940072535146572) (lf 1351717) (lf 1351717)) (node (lf 1679437) (lf 96764406071344) (lf 1679437) (lf 1679437)) (lf 132506990543024) (lf 85769960357916))) (node (node (node (lf 112711552966797) (lf 963886874261880872) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702699) (lf 7305631306099873546252) (lf 11879702699) (lf 11879702699)) (lf 103367511432038939215151126) (lf 3482023)) (node (node (lf 12147990677) (lf 126455917625396) (lf 12147990677) (lf 12147990677)) (node (lf 8120606761) (lf 7969786155846221561878) (lf 8120606761) (lf 8120606761)) (lf 140202833862863) (lf 3227973)) (node (node (lf 8117414157133615939724) (lf 116561923440716) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1614019) (lf 792724800862027814) (lf 1614019) (lf 1614019)) (lf 1621361844068098150) (lf 3506557)) (node (node (lf 100617059360931) (lf 1053958869091172436) (lf 100617059360931) (lf 100617059360931)) (node (lf 8707854109071898083468) (lf 909835983762571334) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2023635) (lf 116558702215196))))) (node (node (node (node (node (lf 286725) (lf 131951865233436) (lf 286725) (lf 286725)) (node (lf 1035927981061849222) (lf 8855446079352376918102) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5302214727) (lf 108859033976902) (lf 5302214727) (lf 5302214727)) (lf 135255098540210)) (node (node (lf 918828892453707908) (lf 1035945568885194792) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12819226791) (lf 7969741114352389636108) (lf 12819226791) (lf 12819226791)) (lf 9076798002144061571222) (lf 3227913)) (node (node (lf 99516339626117) (lf 7822338320538517733428) (lf 99516339626117) (lf 99516339626117)) (node (lf 34638710399019) (lf 855766399552307222) (lf 34638710399019) (lf 34638710399019)) (lf 9371954918370892693662) (lf 3342663)) (node (node (lf 4228128799) (lf 131955086458956) (lf 4228128799) (lf 4228128799)) (node (lf 13758931077) (lf 909818391576526886) (lf 13758931077) (lf 13758931077)) (lf 109412288176133265261609002) (lf 3441023))) (node (node (node (lf 872488965) (lf 8486511165991677591580) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 792710508083281932) (lf 1400875) (lf 1400875)) (lf 15101206735) (lf 17114783959)) (node (node (lf 3288473613) (lf 8633886968994110799916) (lf 3288473613) (lf 3288473613)) (node (lf 3959873587) (lf 972854492306014220) (lf 3959873587) (lf 3959873587)) (lf 15101272277) (lf 3227927)) (node (node (lf 118209782145171) (lf 9371999930721760002100) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094074925) (lf 7010483408616565243930) (lf 4094074925) (lf 4094074925)) (lf 8302034753247350751392) (lf 3490135)) (node (node (lf 14966841503) (lf 128657893703776) (lf 14966841503) (lf 14966841503)) (node (lf 14027382981) (lf 7674755355251759988778) (lf 14027382981) (lf 14027382981)) (lf 16175177963) (lf 14228185172))) (node (node (node (lf 7231862348606289805445) (lf 98964099989544) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 24741897609229) (lf 738665112659066888) (lf 24741897609229) (lf 24741897609229)) (lf 14430150867) (lf 14020074998952721350716)) (node (node (lf 14027202705) (lf 139649520484396) (lf 14027202705) (lf 14027202705)) (node (lf 99517816152213) (lf 936830093333495828) (lf 99517816152213) (lf 99517816152213)) (lf 1810525) (lf 3260711)) (node (node (lf 118757994430600) (lf 918834387595395126) (lf 118757994430600) (lf 118757994430600)) (node (lf 105015911309471) (lf 7969786161343779700768) (lf 105015911309471) (lf 105015911309471)) (lf 15235326117) (lf 3391851)) (node (node (lf 3422904355) (lf 8855392030659290234956) (lf 3422904355) (lf 3422904355)) (node (lf 1663051) (lf 891809490222497840) (lf 1663051) (lf 1663051)) (lf 110620845065368920025317422) (lf 1008923973335646294))) (node (node (node (lf 221195) (lf 15435874344) (lf 221195) (lf 221195)) (node (lf 8707709974640019669132) (lf 6051207673089068548108) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 990910679573217428) (lf 140754603131070)) (node (node (lf 1220629) (lf 1080958476622889004) (lf 1220629) (lf 1220629)) (node (lf 135802505322663) (lf 720658411133599766) (lf 135802505322663) (lf 135802505322663)) (lf 14832738461) (lf 3309881)) (node (node (lf 18143888187405) (lf 128655343566906) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624729795) (lf 747687705076613156) (lf 13624729795) (lf 13624729795)) (lf 135805189808295) (lf 3424633)) (node (node (lf 12148056227) (lf 1144026463994839116) (lf 12148056227) (lf 12148056227)) (node (lf 100344827939109294114947084) (lf 891817187206545470) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 958563) (lf 8264952078723155656732)))) (node (node (node (node (lf 286739) (lf 8265060165114212745244) (lf 286739) (lf 286739)) (node (lf 22542605918217) (lf 1080981566367072342) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449862223) (lf 972888577569128522) (lf 7449862223) (lf 7449862223)) (lf 2023543)) (node (node (lf 1302673) (lf 123153356161064) (lf 1302673) (lf 1302673)) (node (lf 26941055115281) (lf 7305703363693911605260) (lf 26941055115281) (lf 26941055115281)) (lf 1777753) (lf 3244301)) (node (node (lf 7822230220957683957892) (lf 8265096207105371308084) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 94905178115550791936065562) (lf 891795196571336726) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 53332689952801) (lf 3490125)) (node (node (lf 4228112407) (lf 123159530176596) (lf 4228112407) (lf 4228112407)) (node (lf 14295867589) (lf 999890383721447462) (lf 14295867589) (lf 14295867589)) (lf 129207851638955) (lf 1080949681536499740))) (node (node (node (lf 2483134469) (lf 1080949680529866780) (lf 2483134469) (lf 2483134469)) (node (lf 129204361732267) (lf 972868786829590566) (lf 129204361732267) (lf 129204361732267)) (lf 14027432081) (lf 16577650871)) (node (node (lf 3288604689) (lf 7527091331768779194412) (lf 3288604689) (lf 3288604689)) (node (lf 12148170899) (lf 7305604288900155785236) (lf 12148170899) (lf 12148170899)) (lf 14967087307) (lf 3162395)) (node (node (lf 14563860629) (lf 112162400469046) (lf 14563860629) (lf 14563860629)) (node (lf 12685107373) (lf 765696606027989018) (lf 12685107373) (lf 12685107373)) (lf 9445746396616225063072) (lf 3277151)) (node (node (lf 10625756950164884652048) (lf 131956831289446) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14027382921) (lf 972870984980430890) (lf 14027382921) (lf 14027382921)) (lf 1974509) (lf 15435874315))) (node (node (node (lf 581639) (lf 954863182198259752) (lf 581639) (lf 581639)) (node (lf 90673421238059478307602444) (lf 747672311913824264) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 1761491) (lf 1941725)) (node (node (lf 1812111379) (lf 8855355984270085161004) (lf 1812111379) (lf 1812111379)) (node (lf 99517749035156) (lf 81371243282452) (lf 99517749035156) (lf 99517749035156)) (lf 6241820749) (lf 3309867)) (node (node (lf 102815008792731) (lf 8486466144289054965814) (lf 102815008792731) (lf 102815008792731)) (node (lf 860289795624386718) (lf 855771897110446112) (lf 860289795624386718) (lf 860289795624386718)) (lf 15168209060) (lf 3309935)) (node (node (lf 15235063971) (lf 8855401037858544992332) (lf 15235063971) (lf 15235063971)) (node (lf 13758980291) (lf 909823889134665776) (lf 13758980291) (lf 13758980291)) (lf 62129454063665) (lf 1144040758250029158))) (node (node (node (lf 42334217805837) (lf 17046683688) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719399) (lf 675616917301673996) (lf 3288719399) (lf 3288719399)) (lf 1761367) (lf 17249067249)) (node (node (lf 10537312403) (lf 819754096281436212) (lf 10537312403) (lf 10537312403)) (node (lf 1107989974220161174) (lf 747680008495218710) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 12913153249393488019486) (lf 3506491)) (node (node (lf 85837127663781805736230924) (lf 8855392020763685584954) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 15235375299) (lf 792723701350400036) (lf 15235375299) (lf 15235375299)) (lf 1108012517094375590) (lf 3187075)) (node (node (lf 12148056197) (lf 8855446078252865290324) (lf 12148056197) (lf 12148056197)) (node (lf 114912724082829) (lf 936853183077679166) (lf 114912724082829) (lf 114912724082829)) (lf 1007699) (lf 8264961085922410414108)))) (node (node (node (node (lf 1335429) (lf 918820093944234012) (lf 1335429) (lf 1335429)) (node (lf 3288670245) (lf 1080987063925211232) (lf 3288670245) (lf 3288670245)) (node (lf 13893198023) (lf 114356592115792) (lf 13893198023) (lf 13893198023)) (lf 8121147447)) (node (node (lf 1433735) (lf 128650914381864) (lf 1433735) (lf 1433735)) (node (lf 132503030849709) (lf 792710507613519884) (lf 132503030849709) (lf 132503030849709)) (lf 66526963769429) (lf 3244303)) (node (node (lf 10256777044238822162438) (lf 954862085102796852) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 855787295844221082) (lf 909809595080851478) (lf 855787295844221082) (lf 855787295844221082)) (lf 12986944728738600452128) (lf 3342673)) (node (node (lf 10805829783) (lf 14228062292) (lf 10805829783) (lf 10805829783)) (node (lf 12027736546106338197510) (lf 792726999885283370) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1062978719843958954) (lf 12080701492))) (node (node (node (lf 10000343173) (lf 11543085096) (lf 10000343173) (lf 10000343173)) (node (lf 837765199746654370) (lf 96764875882544) (lf 837765199746654370) (lf 837765199746654370)) (lf 16175079633) (lf 13872496543863466164312)) (node (node (lf 10805715085) (lf 112161729380396) (lf 10805715085) (lf 10805715085)) (node (lf 12550824099) (lf 7010555462912068419604) (lf 12550824099) (lf 12550824099)) (lf 14967005339) (lf 3522845)) (node (node (lf 10805747849) (lf 126456051843126) (lf 10805747849) (lf 10805747849)) (node (lf 12684992669) (lf 855768598575562778) (lf 12684992669) (lf 12684992669)) (lf 1925347) (lf 3490145)) (node (node (lf 15100813471) (lf 15704457322) (lf 15100813471) (lf 15100813471)) (node (lf 14564237449) (lf 7305766433879904206896) (lf 14564237449) (lf 14564237449)) (lf 1941677) (lf 1106040))) (node (node (node (lf 1630343) (lf 12482723880) (lf 1630343) (lf 1630343)) (node (lf 97318390243469) (lf 792708308187611144) (lf 97318390243469) (lf 97318390243469)) (lf 1728659) (lf 2089087)) (node (node (lf 12013707411) (lf 8855392013067104190508) (lf 12013707411) (lf 12013707411)) (node (lf 4228309031) (lf 693636813369327638) (lf 4228309031) (lf 4228309031)) (lf 1810645) (lf 3211569)) (node (node (lf 12550643867) (lf 1080963974181027894) (lf 12550643867) (lf 12550643867)) (node (lf 1144019320927797406) (lf 7969903254934091546656) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 61029942616135) (lf 3457393)) (node (node (lf 12013887651) (lf 1008918474770874444) (lf 12013887651) (lf 12013887651)) (node (lf 15772278987) (lf 936845486898937904) (lf 15772278987) (lf 15772278987)) (lf 13577312604388730732592) (lf 918820090991149084))) (node (node (node (lf 112711552868493) (lf 1053954470104891432) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228243499) (lf 7305604284502109274124) (lf 4228243499) (lf 4228243499)) (lf 48934106488855) (lf 3318163)) (node (node (lf 117108525670547) (lf 116560312827956) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691421737) (lf 7010555464011580047382) (lf 3691421737) (lf 3691421737)) (lf 123710025162959) (lf 3350935)) (node (node (lf 6936696433977169445004) (lf 9371999934020294885434) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1459212463387459588) (lf 6494019617145101828134) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 62129454243881) (lf 3416479)) (node (node (lf 56628540153895) (lf 1035944470581657684) (lf 56628540153895) (lf 56628540153895)) (node (lf 8117504253868195217548) (lf 107759522349124) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 679987) (lf 8855274910680699322396)))) (node (node (node (node (lf 1335443) (lf 8634031075386093895708) (lf 1335443) (lf 1335443)) (node (lf 3288670217) (lf 1144040757646000230) (lf 3288670217) (lf 3288670217)) (lf 62128917192783) (lf 7986798679)) (node (node (lf 1695919) (lf 139646433427496) (lf 1695919) (lf 1695919)) (node (lf 1080961229026328720) (lf 7674755338759085572108) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 14564384981) (lf 3195157)) (node (node (lf 14429642899) (lf 8486511179185817124916) (lf 14429642899) (lf 14429642899)) (node (lf 1548349) (lf 972859989864153110) (lf 1548349) (lf 1548349)) (lf 123709890896033) (lf 3473749)) (node (node (lf 12819095707) (lf 128657222615126) (lf 12819095707) (lf 12819095707)) (node (lf 15503843527) (lf 7969849217236121141290) (lf 15503843527) (lf 15503843527)) (lf 7315742765) (lf 98965107179572))) (node (node (node (lf 13221601413) (lf 94566053412904) (lf 13221601413) (lf 13221601413)) (node (lf 1053944579064422562) (lf 7969687068957837836296) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 8855446076609906966672) (lf 1007709)) (node (node (lf 11879456905) (lf 126455380754476) (lf 11879456905) (lf 11879456905)) (node (lf 4094074901) (lf 855765300040679444) (lf 4094074901) (lf 4094074901)) (lf 122060556353690) (lf 3277089)) (node (node (lf 972865490509791368) (lf 139650191573046) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 69823216705567) (lf 972862188887408666) (lf 69823216705567) (lf 69823216705567)) (lf 15504007363) (lf 3457383)) (node (node (lf 1008894837821505680) (lf 17046683768) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 114362498449544) (lf 855780693203468336) (lf 114362498449544) (lf 114362498449544)) (lf 69826572574823) (lf 1008922873824018516))) (node (node (node (lf 1188972292932182022) (lf 13690830888) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 6936768500368374268044) (lf 972852293282758664) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 102762974708232082422267924) (lf 14093884496544365527102)) (node (node (lf 14161207443) (lf 1008900882584829996) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730988573316399126) (lf 7231844335302459260950) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 15101305037) (lf 3424567)) (node (node (lf 1286173) (lf 116560715481146) (lf 1286173) (lf 1286173)) (node (lf 5570650179) (lf 972865487824945184) (lf 5570650179) (lf 5570650179)) (lf 61029808136231) (lf 3506547)) (node (node (lf 29140078370853) (lf 8855491109851092566092) (lf 29140078370853) (lf 29140078370853)) (node (lf 51132727140427) (lf 7969876249829001691198) (lf 51132727140427) (lf 51132727140427)) (lf 1153054011597390000) (lf 94568469331996))) (node (node (node (lf 774704907479523460) (lf 1008922871206674472) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11879702695) (lf 7969714092754625363980) (lf 11879702695) (lf 11879702695)) (lf 122610110881943) (lf 3514795)) (node (node (lf 14295474325) (lf 128654940913716) (lf 14295474325) (lf 14295474325)) (node (lf 171527438237736) (lf 8191147084731138834454) (lf 171527438237736) (lf 171527438237736)) (lf 140202833862815) (lf 3162439)) (node (node (lf 8117414155484147122316) (lf 117661435084876) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13758931139) (lf 7969849215037097885734) (lf 13758931139) (lf 13758931139)) (lf 1621357445551800360) (lf 3539325)) (node (node (lf 127005875298467) (lf 9371999948313946046548) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436465227) (lf 936857581124190278) (lf 5436465227) (lf 5436465227)) (lf 2023603) (lf 117658213859356))))) (node (node (node (node (node (lf 155655) (lf 10469965852) (lf 155655) (lf 155655)) (node (lf 1035927981531652230) (lf 1035945570093285462) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6375989323) (lf 7969930299621600002122) (lf 6375989323) (lf 6375989323)) (lf 991349)) (node (node (lf 253969) (lf 1080981565829988392) (lf 253969) (lf 253969)) (node (lf 1450033) (lf 747674511339733004) (lf 1450033) (lf 1450033)) (lf 9076770979996205891734) (lf 3260681)) (node (node (lf 117108525670533) (lf 8633995059783214399540) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638576115755) (lf 7969876227838769135638) (lf 34638576115755) (lf 34638576115755)) (lf 1843297) (lf 3195211)) (node (node (lf 6375612447) (lf 13691191372) (lf 6375612447) (lf 6375612447)) (node (lf 1745093) (lf 7969930279830390702118) (lf 1745093) (lf 1745093)) (lf 109412288176133265261412394) (lf 3473791))) (node (node (node (lf 2483101701) (lf 8855446047466539712540) (lf 2483101701) (lf 2483101701)) (node (lf 58827831877675) (lf 792710508485935116) (lf 58827831877675) (lf 58827831877675)) (lf 16174948559) (lf 17114783927)) (node (node (lf 5435957261) (lf 8855247897879028072492) (lf 5435957261) (lf 5435957261)) (node (lf 12282405043) (lf 76973196771340) (lf 12282405043) (lf 12282405043)) (lf 15101272277) (lf 3277079)) (node (node (lf 7896026205551422750854) (lf 1080962874669400116) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094074909) (lf 7305631313796454940698) (lf 4094074909) (lf 4094074909)) (lf 9445746397716005191840) (lf 3342681)) (node (node (lf 1318945) (lf 15033368672) (lf 1318945) (lf 1318945)) (node (lf 14564253893) (lf 7969903260431649685546) (lf 14564253893) (lf 14564253893)) (lf 1941739) (lf 14362402902))) (node (node (node (lf 73735) (lf 837769590141796392) (lf 73735) (lf 73735)) (node (lf 26941055082509) (lf 6494001586253917896712) (lf 26941055082509) (lf 26941055082509)) (lf 1745107) (lf 2105581)) (node (node (lf 7674638256168252833928) (lf 7822338316140471222316) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 103915996881045) (lf 936830093736149012) (lf 103915996881045) (lf 103915996881045)) (lf 6510321749) (lf 3309863)) (node (node (lf 1269787) (lf 8265096208204882935862) (lf 1269787) (lf 1269787)) (node (lf 140200551866551) (lf 792721502327144480) (lf 140200551866551) (lf 140200551866551)) (lf 15906414757) (lf 3441003)) (node (node (lf 11208532131) (lf 954875279242330188) (lf 11208532131) (lf 11208532131)) (node (lf 12175202411205714526218) (lf 891809490625151024) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 62129856913489) (lf 1080981567373705302))) (node (node (node (lf 352267) (lf 15704342568) (lf 352267) (lf 352267)) (node (lf 8707709976289488437388) (lf 6272568601973985820684) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 972894631594852500) (lf 1153061708849987774)) (node (node (lf 46732801187861) (lf 1144008871808794668) (lf 46732801187861) (lf 46732801187861)) (node (lf 135801968320663) (lf 6272631657866327261206) (lf 135801968320663) (lf 135801968320663)) (lf 1826911) (lf 3359035)) (node (node (lf 33537319477269) (lf 131953878499386) (lf 33537319477269) (lf 33537319477269)) (node (lf 14161600707) (lf 7010528450110397169700) (lf 14161600707) (lf 14161600707)) (lf 135255434215622) (lf 3449251)) (node (node (lf 99517413499013) (lf 8486466160781729382484) (lf 99517413499013) (lf 99517413499013)) (node (lf 100344827939107644646129676) (lf 7674755366246876266558) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1007735) (lf 100066027552796)))) (node (node (node (node (lf 548883) (lf 8486421093999130017820) (lf 548883) (lf 548883)) (node (lf 3288670247) (lf 1035951067651424352) (lf 3288670247) (lf 3288670247)) (node (lf 14027448523) (lf 111058057232458) (lf 14027448523) (lf 14027448523)) (lf 8523817079)) (node (node (lf 1433745) (lf 1080990361923141672) (lf 1433745) (lf 1433745)) (node (lf 62125695672361) (lf 7453277316283856453644) (lf 62125695672361) (lf 62125695672361)) (lf 53332287348821) (lf 3260685)) (node (node (lf 1237015) (lf 8486457135990288580660) (lf 1237015) (lf 1237015)) (node (lf 105015911276699) (lf 891795196973989910) (lf 105015911276699) (lf 105015911276699)) (lf 53332287299617) (lf 3178833)) (node (node (lf 6375596055) (lf 126458065109076) (lf 6375596055) (lf 6375596055)) (node (lf 13758931077) (lf 91266847932454) (lf 13758931077) (lf 13758931077)) (lf 129758144512202) (lf 1105960))) (node (node (node (lf 4630618117) (lf 810742494416699432) (lf 4630618117) (lf 4630618117)) (node (lf 102815948431523) (lf 972868787232243750) (lf 102815948431523) (lf 102815948431523)) (lf 132506252353741) (lf 8121147497)) (node (node (lf 5436088337) (lf 819749698234925100) (lf 5436088337) (lf 5436088337)) (node (lf 12550856883) (lf 6125039689778361270292) (lf 12550856883) (lf 12550856883)) (lf 14967087259) (lf 3195163)) (node (node (lf 10805764233) (lf 116560447045686) (lf 10805764233) (lf 10805764233)) (node (lf 12685107357) (lf 792718203792261146) (lf 12685107357) (lf 12685107357)) (lf 1859683) (lf 3293535)) (node (node (lf 1297089471455674384) (lf 15436021862) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 14564253833) (lf 972870985383084074) (lf 14564253833) (lf 14564253833)) (lf 16175177933) (lf 15704580202))) (node (node (node (lf 1122439) (lf 1008906378532012072) (lf 1122439) (lf 1122439)) (node (lf 97318390292645) (lf 7969759126551875895304) (lf 97318390292645) (lf 97318390292645)) (lf 14430134467) (lf 1941693)) (node (node (lf 1812127763) (lf 918828890037256236) (lf 1812127763) (lf 1812127763)) (node (lf 846776247694688404) (lf 5903651740395191353366) (lf 846776247694688404) (lf 846776247694688404)) (lf 6241820701) (lf 3375405)) (node (node (lf 10671595675) (lf 8855401025763917086774) (lf 10671595675) (lf 10671595675)) (node (lf 1144019321196298414) (lf 7969885240535582031904) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 129757540286628) (lf 3375473)) (node (node (lf 11476983971) (lf 8486511192379956658252) (lf 11476983971) (lf 11476983971)) (node (lf 129206375243971) (lf 7969930285327948841008) (lf 129206375243971) (lf 129206375243971)) (lf 13577312605488510992464) (lf 1144046255808168048))) (node (node (node (lf 80999653353768227677749252) (lf 954875276826345512) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228259887) (lf 6125012663782550487052) (lf 4228259887) (lf 4228259887)) (lf 52232775721043) (lf 17249067233)) (node (node (lf 12147925139) (lf 102266661453876) (lf 12147925139) (lf 12147925139)) (node (lf 1107986125593821334) (lf 6494019608349008805910) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 15101321431) (lf 3244351)) (node (node (lf 88521223397525) (lf 9371900854828492554298) (lf 88521223397525) (lf 88521223397525)) (node (lf 8338874188302428700867) (lf 7969849213937586257956) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 135255433986214) (lf 3219847)) (node (node (lf 810742502000967812) (lf 1008922872817385556) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 112713566560397) (lf 972881980096708670) (lf 112713566560397) (lf 112713566560397)) (lf 1007667) (lf 8855256896282189807644)))) (node (node (node (node (lf 1597573) (lf 9371864809538799108124) (lf 1597573) (lf 1597573)) (node (lf 26940786647049) (lf 8855491124144743727206) (lf 26940786647049) (lf 26940786647049)) (node (lf 14966972619) (lf 118754638626904) (lf 14966972619) (lf 14966972619)) (lf 8523800679)) (node (node (lf 1695879) (lf 1144042956669141032) (lf 1695879) (lf 1695879)) (node (lf 132503030833297) (lf 7674701295563557027852) (lf 132503030833297) (lf 132503030833297)) (lf 1549304248956297302) (lf 3260687)) (node (node (lf 10256777044239291965446) (lf 9371900851529957670964) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 855787295844155546) (lf 909809595483504662) (lf 855787295844155546) (lf 855787295844155546)) (lf 12986944727638820388896) (lf 3375445)) (node (node (lf 12819112095) (lf 139652204838996) (lf 12819112095) (lf 12819112095)) (node (lf 12027736550504854511622) (lf 792727000287936554) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 1941613) (lf 12080021515))) (node (node (node (lf 11074084997) (lf 918828887084204072) (lf 11074084997) (lf 11074084997)) (node (lf 1053937981860438178) (lf 936853183950094398) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 15101206673) (lf 1040507)) (node (node (lf 11879456909) (lf 116559775957036) (lf 11879456909) (lf 11879456909)) (node (lf 12550824083) (lf 7674638249566820237332) (lf 12550824083) (lf 12550824083)) (lf 14966939803) (lf 3178785)) (node (node (lf 14563844233) (lf 128655075131446) (lf 14563844233) (lf 14563844233)) (node (lf 1564735) (lf 891797395594592282) (lf 1564735) (lf 1564735)) (lf 1859779) (lf 3514795)) (node (node (lf 10805813393) (lf 139653681234026) (lf 10805813393) (lf 10805813393)) (node (lf 14564335753) (lf 7674701315354766327856) (lf 14564335753) (lf 14564335753)) (lf 15906480301) (lf 17046757502))) (node (node (node (lf 1122313) (lf 954865381221548072) (lf 1122313) (lf 1122313)) (node (lf 130304007577765) (lf 7969849198544423469064) (lf 130304007577765) (lf 130304007577765)) (lf 48933972254741) (lf 14093884496544902529118)) (node (node (lf 14161191059) (lf 954857687056285740) (lf 14161191059) (lf 14161191059)) (node (lf 4228309015) (lf 6272613643467817746454) (lf 4228309015) (lf 4228309015)) (lf 1810637) (lf 3309873)) (node (node (lf 12550660251) (lf 9372026953419035902006) (lf 12550660251) (lf 12550660251)) (node (lf 1597507) (lf 936836690403262496) (lf 1597507) (lf 1597507)) (lf 61029942616103) (lf 3482023)) (node (node (lf 15235113123) (lf 8634112166567665778764) (lf 15235113123) (lf 15235113123)) (node (lf 15772246211) (lf 972874283515314224) (lf 15772246211) (lf 15772246211)) (lf 140753663525072) (lf 954848888546983964))) (node (node (node (lf 95118293049477) (lf 1080976068271767592) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228243495) (lf 693631315408535564) (lf 4228243495) (lf 4228243495)) (lf 52232641372183) (lf 3350935)) (node (node (lf 117110136283283) (lf 117659824472116) (lf 117110136283283) (lf 117110136283283)) (node (lf 8120623157) (lf 7305703369191469744150) (lf 8120623157) (lf 8120623157)) (lf 140202833862871) (lf 3547567)) (node (node (lf 8117288054694580748428) (lf 1080966173204283450) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 13758931139) (lf 7969759143044550311974) (lf 13758931139) (lf 13758931139)) (lf 66527500754985) (lf 3441021)) (node (node (lf 88858040197222780681601030) (lf 9371981933915436531796) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8707800064226900869260) (lf 7969903275824812474438) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 111830139851395718072385586) (lf 9371783744745506291740)))) (node (node (node (node (lf 1597587) (lf 8855392004271011168284) (lf 1597587) (lf 1597587)) (node (lf 7046832169) (lf 1080992561483350122) (lf 7046832169) (lf 7046832169)) (lf 62128917192781) (lf 7986798647)) (node (node (lf 927837191354318982) (lf 98967589650476) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 131953275027600) (lf 7969930265536739541004) (lf 131953275027600) (lf 131953275027600)) (lf 15101272279) (lf 3227925)) (node (node (lf 12282224791) (lf 1008905280631341108) (lf 12282224791) (lf 12282224791)) (node (lf 4094124085) (lf 972859990266806294) (lf 4094124085) (lf 4094124085)) (lf 141302345441489) (lf 3490133)) (node (node (lf 14966579355) (lf 131955757547606) (lf 14966579355) (lf 14966579355)) (node (lf 15503909063) (lf 855777395071238186) (lf 15503909063) (lf 15503909063)) (lf 7584194637) (lf 1144013270459334708))) (node (node (node (lf 11074183301) (lf 1144008871808172072) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 7969714090555602108424) (lf 1417261) (lf 1417261)) (lf 1728595) (lf 893021)) (node (node (lf 14026940553) (lf 128654404042796) (lf 14026940553) (lf 14026940553)) (node (lf 3557072917) (lf 7674737328758622568468) (lf 3557072917) (lf 3557072917)) (lf 122060556288154) (lf 3195173)) (node (node (lf 118757994446996) (lf 7822338321638029361206) (lf 118757994446996) (lf 118757994446996)) (node (lf 69823216672799) (lf 84669778165786) (lf 69823216672799) (lf 69823216672799)) (lf 15504007331) (lf 3228009)) (node (node (lf 2617548835) (lf 8265096220299510841420) (lf 2617548835) (lf 2617548835)) (node (lf 118760544960648) (lf 855780693606121520) (lf 118760544960648) (lf 118760544960648)) (lf 69826438324327) (lf 1053958870097805396))) (node (node (node (lf 1122437) (lf 14227767336) (lf 1122437) (lf 1122437)) (node (lf 8707709976289488486564) (lf 6124985642184786214924) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 102762974726246480931749908) (lf 141304358756543)) (node (node (lf 12013756563) (lf 1035922480349102124) (lf 12013756563) (lf 12013756563)) (node (lf 105015642841255) (lf 7305631311597431685142) (lf 105015642841255) (lf 105015642841255)) (lf 15101304989) (lf 3178809)) (node (node (lf 18143888236565) (lf 117660227125306) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624713411) (lf 87968313049120) (lf 13624713411) (lf 13624713411)) (lf 108203214782563847118798918) (lf 3252619)) (node (node (lf 88253503491431971867082756) (lf 1053954471044661324) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535388921869) (lf 7453376422963449479230) (lf 44535388921869) (lf 44535388921869)) (lf 140753663295664) (lf 98966515908636))) (node (node (node (lf 918820095555379332) (lf 1035944469373550632) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12819243183) (lf 720652913172807692) (lf 12819243183) (lf 12819243183)) (lf 122609976533143) (lf 3383707)) (node (node (lf 12147925125) (lf 131953475846196) (lf 12147925125) (lf 12147925125)) (node (lf 171531867439156) (lf 792716004769005590) (lf 171531867439156) (lf 171531867439156)) (lf 14967038159) (lf 3227975)) (node (node (lf 8117414157133615890572) (lf 123158993305676) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14295802051) (lf 855775195645329446) (lf 14295802051) (lf 14295802051)) (lf 1925227) (lf 3359103)) (node (node (lf 127005875364007) (lf 1080980466855444564) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436465223) (lf 936857581526843462) (lf 5436465223) (lf 5436465223)) (lf 1859795) (lf 123155772080156))))) (node (node (node (node (node (lf 155659) (lf 139648446742556) (lf 155659) (lf 155659)) (node (lf 8486322024707295297670) (lf 9371981935014948159574) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6375989319) (lf 936859780147445834) (lf 6375989319) (lf 6375989319)) (lf 958549)) (node (node (lf 81605370723245044590002182) (lf 117655797940264) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 62125695688749) (lf 6494019602851450667020) (lf 62125695688749) (lf 62125695688749)) (lf 9076798002144061472918) (lf 3293449)) (node (node (lf 117110136348821) (lf 8855355988668131672116) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638576050203) (lf 882787997316579350) (lf 34638576050203) (lf 34638576050203)) (lf 53332690051161) (lf 3391821)) (node (node (lf 2080595991) (lf 139651667968076) (lf 2080595991) (lf 2080595991)) (node (lf 14295801989) (lf 936839989340799014) (lf 14295801989) (lf 14295801989)) (lf 109412288167125515646877738) (lf 3506559))) (node (node (node (lf 4630585349) (lf 1008892086491807772) (lf 4630585349) (lf 4630585349)) (node (lf 90067113590792198824411146) (lf 792714906532446228) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 15101206733) (lf 16577781975)) (node (node (lf 2214731785) (lf 810742498980167724) (lf 2214731785) (lf 2214731785)) (node (lf 12550840499) (lf 7674521155976508391444) (lf 12550840499) (lf 12550840499)) (lf 1777877) (lf 3293463)) (node (node (lf 10805764245) (lf 102266795671606) (lf 10805764245) (lf 10805764245)) (node (lf 4094009373) (lf 720660609754202138) (lf 4094009373) (lf 4094009373)) (lf 9445746397716005126304) (lf 3211615)) (node (node (lf 53328528777233) (lf 139653010145376) (lf 53328528777233) (lf 53328528777233)) (node (lf 13356277897) (lf 909820590197129258) (lf 13356277897) (lf 13356277897)) (lf 15906726093) (lf 15033491552))) (node (node (node (lf 188423) (lf 12214255656) (lf 188423) (lf 188423)) (node (lf 90673421238059478307651620) (lf 7010510420318724866056) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 14295916739) (lf 2105565)) (node (node (lf 1204243) (lf 8265060173910305767468) (lf 1204243) (lf 1204243)) (node (lf 103366241173668) (lf 972858890352525332) (lf 103366241173668) (lf 103366241173668)) (lf 6510321741) (lf 3408169)) (node (node (lf 85231410240267290920763402) (lf 8634031089679745056822) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 140200551833775) (lf 792721502729797664) (lf 140200551833775) (lf 140200551833775)) (lf 15839543492) (lf 3457387)) (node (node (lf 11476967587) (lf 9371900864724097204300) (lf 11476967587) (lf 11476967587)) (node (lf 12175328513094792527882) (lf 7674755358550294872112) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 62129856913457) (lf 1080987064931844192))) (node (node (node (lf 614411) (lf 16107044904) (lf 614411) (lf 614411)) (node (lf 1433647) (lf 6493929530858903093260) (lf 1433647) (lf 1433647)) (lf 990909030104334484) (lf 140754602934462)) (node (node (lf 10182836931262867980292) (lf 100067638165556) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 855784546461073558) (lf 6493992586751244533782) (lf 855784546461073558) (lf 855784546461073558)) (lf 69825498701911) (lf 3391803)) (node (node (lf 85837127663781805736280084) (lf 12483231802) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15235342531) (lf 7010555471708161441828) (lf 15235342531) (lf 15235342531)) (lf 135255434215590) (lf 3473785)) (node (node (lf 12148121765) (lf 8855401042256591503444) (lf 12148121765) (lf 12148121765)) (node (lf 100344827939109294114897932) (lf 7969903271426765963326) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 974947) (lf 7527091322972686172188)))) (node (node (node (node (lf 1106053) (lf 8633995046589074866204) (lf 1106053) (lf 1106053)) (node (lf 2751782921) (lf 9371981940512506298464) (lf 2751782921) (lf 2751782921)) (node (lf 14027448519) (lf 972891875701358672) (lf 14027448519) (lf 14027448519)) (lf 8121147495)) (node (node (lf 1695889) (lf 126451891093544) (lf 1695889) (lf 1695889)) (node (lf 11215841098488869093392) (lf 7969786150348663422988) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 66526426882133) (lf 3293453)) (node (node (lf 10256632915856606773254) (lf 8634031088580233429044) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015911211163) (lf 7674755344256643710998) (lf 105015911211163) (lf 105015911211163)) (lf 12986944728738600517712) (lf 3211601)) (node (node (lf 6375858207) (lf 128657088397396) (lf 6375858207) (lf 6375858207)) (node (lf 14295801989) (lf 7010555475006696325162) (lf 14295801989) (lf 14295801989)) (lf 129758144512170) (lf 327691))) (node (node (node (lf 4630683653) (lf 819749693805658152) (lf 4630683653) (lf 4630683653)) (node (lf 129205167038635) (lf 936845487771353136) (lf 129205167038635) (lf 129205167038635)) (lf 123709085556881) (lf 8121147481)) (node (node (lf 5436219409) (lf 102266124582956) (lf 5436219409) (lf 5436219409)) (node (lf 12282388643) (lf 7305631310497920057364) (lf 12282388643) (lf 12282388643)) (lf 14832722075) (lf 3440925)) (node (node (lf 14563942551) (lf 117659958689846) (lf 14563942551) (lf 14563942551)) (node (lf 12685058221) (lf 792718204194914330) (lf 12685058221) (lf 12685058221)) (lf 7181492323) (lf 3318163)) (node (node (lf 10805829789) (lf 139653412798566) (lf 10805829789) (lf 10805829789)) (node (lf 14564335813) (lf 93465871188010) (lf 14564335813) (lf 14564335813)) (lf 16175177901) (lf 16107233392))) (node (node (node (lf 1237127) (lf 1053942375476805672) (lf 1237127) (lf 1237127)) (node (lf 103915460059301) (lf 7010555456314998652936) (lf 103915460059301) (lf 103915460059301)) (lf 14430134419) (lf 1810621)) (node (node (lf 10134659219) (lf 8486457131592242069548) (lf 10134659219) (lf 10134659219)) (node (lf 103366241058964) (lf 7010456384819777716246) (lf 103366241058964) (lf 103366241058964)) (lf 6241755165) (lf 3457325)) (node (node (lf 102814874558611) (lf 963870383869182006) (lf 102814874558611) (lf 102814874558611)) (node (lf 1144019321196298398) (lf 891800694129475616) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 15839297700) (lf 3408241)) (node (node (lf 12013854883) (lf 8634085144969901506636) (lf 12013854883) (lf 12013854883)) (node (lf 15772262603) (lf 8191291214212866113584) (lf 15772262603) (lf 15772262603)) (lf 13577312605488510992432) (lf 819740897712603164))) (node (node (node (lf 81000833945388945089052676) (lf 1008918473160097832) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449485359) (lf 6272586616372495335436) (lf 7449485359) (lf 7449485359)) (lf 52232775721031) (lf 17248952545)) (node (node (lf 14295408787) (lf 8633913994989921583156) (lf 14295408787) (lf 14295408787)) (node (lf 1107989974220062870) (lf 7674611229068567592982) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 15101321423) (lf 3277119)) (node (node (lf 88521223397517) (lf 1035930176930496570) (lf 88521223397517) (lf 88521223397517)) (node (lf 1613893) (lf 855774096133701668) (lf 1613893) (lf 1613893)) (lf 1108012517094375590) (lf 3375485)) (node (node (lf 1368103) (lf 8634112170965712289876) (lf 1368103) (lf 1368103)) (node (lf 114912724033677) (lf 972881980499361854) (lf 114912724033677) (lf 114912724033677)) (lf 811091) (lf 102265050841116)))) (node (node (node (node (lf 1204359) (lf 8265096193911231774748) (lf 1204359) (lf 1204359)) (node (lf 2751766537) (lf 1053968764695822438) (lf 2751766537) (lf 2751766537)) (node (lf 1712209) (lf 122053173510238) (lf 1712209) (lf 1712209)) (lf 8523800663)) (node (node (lf 1433759) (lf 131949449314344) (lf 1433759) (lf 1433759)) (node (lf 97318457409680) (lf 7969849200743446724620) (lf 97318457409680) (lf 97318457409680)) (lf 123709622509781) (lf 3293455)) (node (node (lf 84023517546408279781031942) (lf 8265105214304626065460) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 846779546229620890) (lf 936831192845123606) (lf 846779546229620890) (lf 846779546229620890)) (lf 123710025113761) (lf 3391829)) (node (node (lf 14966595743) (lf 123159664394326) (lf 14966595743) (lf 14966595743)) (node (lf 14430036163) (lf 7305766430581369323562) (lf 14430036163) (lf 14430036163)) (lf 7584194667) (lf 1053941277911760948))) (node (node (node (lf 10000375941) (lf 954857684640038952) (lf 10000375941) (lf 10000375941)) (node (lf 1053944579064430763) (lf 118755511042136) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 16174948497) (lf 1007723)) (node (node (lf 14026940557) (lf 117659287601196) (lf 14026940557) (lf 14026940557)) (node (lf 1482805) (lf 792714905257377812) (lf 1482805) (lf 1482805)) (lf 14161633435) (lf 3211553)) (node (node (lf 14563942537) (lf 131953610063926) (lf 14563942537) (lf 14563942537)) (node (lf 69823216705591) (lf 7674755346455666966554) (lf 69823216705591) (lf 69823216705591)) (lf 1859747) (lf 3408231)) (node (node (lf 15100813469) (lf 16107110512) (lf 15100813469) (lf 15100813469)) (node (lf 118761216065732) (lf 7969849220534656024624) (lf 118761216065732) (lf 118761216065732)) (lf 62129856929895) (lf 954875280248963148))) (node (node (node (lf 9740061023700435124228) (lf 102262634922024) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 103915728511117) (lf 855758702970912776) (lf 103915728511117) (lf 103915728511117)) (lf 102762974726248130400632900) (lf 14093884496544902529086)) (node (node (lf 10403111059) (lf 963864886311043116) (lf 10403111059) (lf 10403111059)) (node (lf 3691307031) (lf 6493974572352735019030) (lf 3691307031) (lf 3691307031)) (lf 1810589) (lf 3424565)) (node (node (lf 12550627475) (lf 1144014369366933558) (lf 12550627475) (lf 12550627475)) (node (lf 4765294659) (lf 936836690805915680) (lf 4765294659) (lf 4765294659)) (lf 57731273252903) (lf 3359091)) (node (node (lf 8338730055520019054755) (lf 8855473095452583051340) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1053955576194228418) (lf 972874283917967408) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 140753663525040) (lf 1008892084880736284))) (node (node (node (lf 112711552835717) (lf 112158239719464) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449600047) (lf 6125039685380314759180) (lf 7449600047) (lf 7449600047)) (lf 103367511432038939215151174) (lf 3449251)) (node (node (lf 10537312389) (lf 123157382692916) (lf 10537312389) (lf 10537312389)) (node (lf 8120623145) (lf 7674638250666331865110) (lf 8120623145) (lf 8120623145)) (lf 123710025162911) (lf 3195205)) (node (node (lf 8117414157133615939732) (lf 1144016568390189114) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14295802051) (lf 7969786164642314584102) (lf 14295802051) (lf 14295802051)) (lf 66528037642281) (lf 3473789)) (node (node (lf 88859811120685952352403462) (lf 8855491114249139077204) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8707854107422429315212) (lf 909835983359918150) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2023651) (lf 112160655638556)))) (node (node (node (node (lf 1597603) (lf 954848890963263516) (lf 1597603) (lf 1597603)) (node (lf 7046766601) (lf 1144042956669255786) (lf 7046766601) (lf 7046766601)) (lf 62127843418129) (lf 7986667575)) (node (node (lf 1140957193) (lf 7527082324569524437036) (lf 1140957193) (lf 1140957193)) (node (lf 131953275011216) (lf 936825695286984716) (lf 131953275011216) (lf 131953275011216)) (lf 15101272279) (lf 3162391)) (node (node (lf 14429708439) (lf 8855473082258443518004) (lf 14429708439) (lf 14429708439)) (node (lf 4094124077) (lf 82470754910230) (lf 4094124077) (lf 4094124077)) (lf 141302345375905) (lf 3539285)) (node (node (lf 12819095703) (lf 14362280022) (lf 12819095703) (lf 12819095703)) (node (lf 127008023044291) (lf 7969885246033140170794) (lf 127008023044291) (lf 127008023044291)) (lf 7584194605) (lf 12214255623))) (node (node (node (lf 13221666949) (lf 837768490630152232) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131685) (lf 6125057697579801018376) (lf 26941055131685) (lf 26941055131685)) (lf 5839167571) (lf 892989)) (node (node (lf 11879587985) (lf 131952938975276) (lf 11879587985) (lf 11879587985)) (node (lf 93091568025196665124454420) (lf 891794097059708948) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 120960373571738) (lf 3309861)) (node (node (lf 118757323341960) (lf 8265060179407863906358) (lf 118757323341960) (lf 118757323341960)) (node (lf 11732412989545260630046) (lf 7969741125347505913888) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 15772442819) (lf 3309929)) (node (node (lf 2885984291) (lf 8486457149184428113996) (lf 2885984291) (lf 2885984291)) (node (lf 118761216065672) (lf 7674737344151785357360) (lf 118761216065672) (lf 118761216065672)) (lf 69826438324303) (lf 1080980467862077524))) (node (node (node (lf 1187977) (lf 14362001448) (lf 1187977) (lf 1187977)) (node (lf 8707655931444491223180) (lf 7305577262904345001996) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 102762974726248130400518164) (lf 140204310257855)) (node (node (lf 14161240211) (lf 8855491092258906521644) (lf 14161240211) (lf 14161240211)) (node (lf 100617327796375) (lf 7969714098252183502870) (lf 100617327796375) (lf 100617327796375)) (lf 14832804045) (lf 3227961)) (node (node (lf 18143888236557) (lf 123157785346106) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161584323) (lf 6494001601647080685604) (lf 14161584323) (lf 14161584323)) (lf 108203214782563847118798886) (lf 3375481)) (node (node (lf 99517413499043) (lf 9371999943915899535436) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535388872717) (lf 7969885257028256448574) (lf 44535388872717) (lf 44535388872717)) (lf 1153054011597390000) (lf 7527082315773431414812))) (node (node (node (lf 918828891648401540) (lf 116556286296104) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11745452199) (lf 7010501415318493364236) (lf 11745452199) (lf 11745452199)) (lf 9076798002144061571270) (lf 3178761)) (node (node (lf 14295408773) (lf 12080578612) (lf 14295408773) (lf 14295408773)) (node (lf 171531867439144) (lf 792716005171658774) (lf 171531867439144) (lf 171531867439144)) (lf 17114587351) (lf 3260743)) (node (node (lf 2214846491) (lf 126457528238156) (lf 2214846491) (lf 2214846491)) (node (lf 14295867589) (lf 7453376409769309945894) (lf 14295867589) (lf 14295867589)) (lf 61030076604459) (lf 3383707)) (node (node (lf 819750800901554310) (lf 9372026969911710318676) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6376005711) (lf 972886378143219782) (lf 6376005711) (lf 6376005711)) (lf 1859763) (lf 126454307012636))))))
set_option maxRecDepth 524288 in
private def p20449 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x492073c06d01ce1a74345476b8b46164a12fc25f11311d961ef806e8dc314340d546c3869a188c330425f8d861b8417d425b84be193412d475d8852177a1b0c0b719350d7e1b0835f0c051d56336862309ea1982377c7770e66143a147c0a30056091414742ef847a07b2173c2e70bf60bba17fc63105fd1b2636486ef067d0a3e030828e8e9718d4652448781fa121a113c065044d0f1e03383c68e9318d4651409f80c2027a3a3c635183d015e31a8c5e808b011402b45898c6e16222c2c6370b09161e31b85868b0718dc2c145818c6e16020a3c063028d052603181488727012c1c9406d80c201b21c8c04b07210e56025839483ef01240fb4117808e045a088c0470221044e0238112822b011c08a410f808e043a1e2c067078901be030806e87c310741f042bf8c120afa22dc60708b5117e303845e88bb181c22e44598c0e116232ac6350ca90c2631c8308861718e418544578c0e115a32bc6350cad196e31a865a8e7b306c40147398eca1ce236dc7650db51cd63b987708e0f1dcc38346f58eba1cf236fc75d0dbd1a763ae869c80b71dac02d46d98dea1b62368c6f50da11ace37a86b28e671cd439947238e6a1c8a38ec7350e391c2e39a870a8d631cd435847418eaa1d1a39dc7550e751c263aa87088e4b1dfc3a046f38de61c92389c6f30e251cbe397874a8e7f1cbc39f46e38e5e1b8a35fc72f0d7d1cae3a4872a8dc31d2437046bb8e921aea37bc76d0ded1af63b686bc8c871dec32147778ef2190a3b8c7710c851dbe3b786428eeb1ddc321475b8eea190a2fac75b0be91d663ac85f49133012444c4c89819a011c6444cab80a232aa32cc6350cb131561948c5483ff01440ff420380a2080a100c051040108160288204824b013c092420780a2081a665c66d0ca11b3e29f802082eb1d54367417382ea193c0b94cc9865e16d412e46cb8d9606a21d0c0530741331e281844b097d1bc639786f08007061c16b80028d571dac3554cbf833a32fa0c9c193013933161ce84848d2b0d6464c40878d2a021a661c2f712cd3306254852a997f030c208809c997b10cc29546fb8df619fa648c0b70101320e05b807a98f71b2c0d643c786b20f1a44cc27118f51c163b68704912309e404e488d852a0272362c03b00f91a660438c9102211a4644688910b7a2262344c0390105142e34c8086878f15fc1e341f58a16147a02dc691010d0166022805a8017011402c4003808a1a2439786c503ea002c0018c828d13011434386a70d111bbe3a486ee98f3021c63c81ac8df31d7437c47038de61c0a65dc1c703d9147e04384210a3e1a4265cc03d196b07140f6409f808a027c65a4cb781160a5a65ac06d00b21a0e341868a844f0c1c1134c7380a231ca659c065044d32c613d82968dcf1e043b986e68d971a8c35c468f8d961cbc3474caf81ca263a64fc0b504a6327a656c1cd04fe08ea655c27b03fd32a632187610ee61dc233dc67b0e3931ce13d8c728ec71d943b146978d2e021a653c7230e6a1e1a38bc7730e2d196630b84e70cb105c6059817099370fbc03f477d8efe1df46334c2f8162326a360c75d0d811a0e3ae86828dcb1dfc37247578bea190c6178756994b328432c4ca38c0a319c650c643185e1df264fc03900f5327601d807e993700c403d46758e06021c33a86988d271a4c0434c99810e0e4c34986fd8eba1bf2369c28104751a2602b8001021d0a3e036828f0d121db43694c97832a0d4264acc91010d1b5636a80868d471d743514c938b7a26aa648c6a30eba1a4a647c5c913391b5634a86a5021d19ce33986d482e305c463b469f8ed61a7a646c19b06a1322e14083509913061c08746ad8eda1ab237dc76b0df5321e13e8350990b06a40438c7998f21ad2641c10f00ae1a7c3b5867e8d6f06a407386b70d371db434d4c8185060bb263fc7810e871dcc3a14c7d850208da63dc1c103e931e63b5869098ef00dc03d4c7580a20a0c639c1c503fd31c60288283038a08023a9c7850b9e19e633c8752983f183432b874d983e18ca33ec015003e07b233bc77d0f0619f433b874d0e72173c106855e869f02ec14d434d869e025c1a64c6f8cd6198a636c37f18d7137c23041d1839e0744301467b8cf61da2634c12105d9319e3068c5898cb0cc407c8c63854a0b22630c1cb0041317e30c865898bb110c24d8c5b89c203ec2314c598c6a196262bc4170ba93156153810105911abe35787198eca1c62629c0bf052d314623b87150e431dfc3904c4f86260c5415982348daf1d9436b4c4d850208ca625c27f046931262d384d5079e0fc20e4c1c9038e0c5a623c313062e071c622c2810469310e195831698831bfc352c7490d4930fe19482a7058d30f604a8020839707240e58602987717dc2fe84829873136c1fc4c37811202440dd470d812e06ea28fc76b0e19121e07681df0041120624385f90901146e28f851b0ca130d60f581e3004130ce2da84e306661942618c4e30ca130be3bf876e985b07341194c2b848e30a632186cf0eaa1dda613c5b5184b136c3284c2381aa037c0bb4c21884610d404e4c1f8ebe30763bf877c940717f42fc856493cf279c4f5848f1405279e248849313cd306e19388be8893111c2248020840f073413f820687c3167426383e09833306417b892f092224c260cc85f09222182319c6050c65) (ReplayFast.packedGroup 6 0x6360c68afa8ebb0cb468243c78b5a1d72037c0a500dd089e1398226813f100c1e340238046027a679c4d919e5138e2718db4845716a41154d5b8b2e361a14dc0bb0535349e1988d269a6313146984d4f816e356a28bc4d71a9d065e0cb85169bbb0a9c6ee4df98b4a33b26fbc66b1b3130b613f8c2c9bd337a46fa807e99cb0f5c00f836919ca08e26fac013002a37ce11a8df181360f5a187c64b0c8a198433385f9061e12ea6f7c64d0c9637b60a98deb8976180418b4de9811a023c11a801f07ad379e22280fb08cd379620e850e9bc7129c2304de1855a0ba26efc4a1090137761948310840b09ec10240e988aa03a212bc27b016a095a6edc1c50405376629985a50a91375e30082ec996b00d465a476d854e0ca418941f78eda050a0e0c1c103ed3756311844b09fe11fa6e9c4ff1a45374633686649b9f00f40854dcd92b60c843fc4dcb89b2118a6e4c61b0c22185c50d4dc78c52371629885649b8702ec14e4dc181ca34a2365c0cd02be02843654cd1816233426dec53d00411d36306874d0ca9312e0e68c4a994b029c02246cb83021b2c6524d11865e344229fc5a70a7e0f342c64d4789ba0ccc3378dbc8f8702bc2e5851e8f731f0c3dd84910f711f0e249848f0f8505be0b7807c8a2b351c28a468d81421a326dfc66b0ca1095e12b82969b7b16bc3284dbb830206b2592c153055a0c4a003c6ff0dfa1a943498007022129e629885488adb17f42fb84848ad315b42fb856894e729cc592816114f129ce0b1815d14e536e630686549b6f0f3c2c64db58b6a01e41fc4db386b20f12105c187041536c62d585469b5f10fc22b400b86ae002a618c331186136b612682969a2316cc0f38d11058d36ae298856a9b53162c2b24da7847608d41568da586560c4a6d1c66b0cc132160c18c849b4318943314d9f843a0a426cec32d186117760c580c9194909c61b5860283ef09c40fb45d98bb219142ee4d9b80a202726ccc6210cc1365e30786329b2b18ac3014d45832a35126c9c60d0c6534a62628d2887cf0c9c1f34d918c9a192c0bc8177006e01fa6c7c3cf07ed36362988546845714cc115858e87cf168403587750e120f9a6c5c62b08fd362615580f50599361e2db852f0b0136161bc83890041360e01d80829b03131430382a3066e1b926bfc41d0ddd0a16142824a9afb351c2884d7b9a1e34c22fac71d0be935e626c849719ed1ace397869682d3190c35981689513090c11f8a8894ff29fc1208b669aef18e4687471f8db21c7a289c7870e66144a6bac7750cf217326b9c7410dd135c665086568dcb18e418f86e49adf2cc45a4815f152d19ee33d84589adb19e43ba4cdf99be1d6a6b5cd0f08ad35a613f81cd0401359e05f8cb09acb09ec6b1c1c50401358631a859b0b7a1cd43c08d568dcb166c112876f0dca0c226afc1d303aa180a6aec06504d21a5a6adcd13066601f2105c0cd0d3106f610581bd03b935660cd830f02b1355e30a86569aab02fc0ca809c9aa709e41268d51838e08ca529cd5114a6083c5bc4d51843a083410d8a4a8efb1df43af4d4f889633926a6c5cf1a9719e43b34d498e321d126a3c7330eed3516140809c9a87169c2c74699808e1a626a0c041004134fe336866089eb13d41a64d3d8a7634ee31486029a7310242a983928333066406b8124992b060464a81149a6f0a9419882c88697066c187828106950a6e13d829a853f160c19a822306210a6614f808d05312e7611285b9173934d63208d3109ce1c5460e86549a67135c3284ae985aa2ba2698c43f091a1162694c43f1a5134be320848d09ce1964696c5111a571ccc3c34d29891a196422c87190f05349e07c82c89a4b13642304d23889612ea690c0d102b1347e2dc86569a3b0dbc22b4d1b85020d4a68cc44508c1345e2d585de9a2b1dd433c85d29a2702dc03f4d118bfe1532687c71d0eed34362698cfa8b0b165c2c24d0b888a119a684c1e70599341e15382c89a0b135403c815302f5340e0908d018c56122267fc62b05d533f6221846499f70e142344cbd8cde32f267cc7750e82161a67bc44308c533d615282ca99e7128c230438b87161532678c62b02420baa677c1e7187d16162dc858499db14cc2c64ceb89aa0f3c25c4ce989ae3392673c62b024212842414ce582a612ea671c5370041338632686490ba9337e38c8458993714dc64d4cdd8e4a1dba446c2931119336e195865099b308bc2c7430b8ede0a84372830a995332a43194cd785420c2a66ac1c70469334e3b187448cbf197c1894bb9802207b2579c4d5097d1d662af873b0eb1145e0608516831b063c0c68af295f72ee40c58afa8df714e42c6402789ba05f2005c02707261bec0054cd1806201f227ec4fd089612e2667c19901ae0562666c5c50aa6170a652c2d5021d14a625485238a52191c2914ca38c06072c64dc5350041317e22584d109da12e223dc12508f6050a0b6c0d1032205b40ac4c1f85520b22367c15901be12e22a0c5410d9d0d9e1b383650c05306e19882c6876b0ed409e4899854a0b1a341c04f033e02721efc6230cda13d4332406f80460f7c005868300dd1dfe2d385928ef714cc2a347798b4616423b8c35106a60cb43b84193809e064a28bc51703751dce0d1834a828f0c1c0c481468ee30ab418b42ef856e0bba346c06d0d1a1aec0d4476d819e)) (q (ReplayFast.packedGroup 6 0x23fa3dcc44f00411ed62b88d968f5f17f42fb847e8f5b0e046c647a985ea24da2f8c5f1057e11740ec87a786de15323d2c32510091e8e6da88fa8f3b14bc67c479b8c2a16ec32a47898f1227da3ccc0c305391e2e19288028f1316ec4f74769864a201a3aec5b90b7a27c22c4c5b90b7a247a2c2c44f0c0515be22781231a01145e195866f0ca1138e17b886480f319bc293401780f2005a0a6c2f7124d01e61e583c909aa01e4271814d066605ec0bc84bb08a6145c13281c7007a161228bc517017e06bc448414d89c613541e483cb02a205342b741f783ee05022b7c079066616242b782648b13071c0f485848adf145c03c88910186251a28bc019012608ea271c4e300f20ccc26a83c907960f0c0a9822d0eba145c0bc84bb01c603542fc85fd0c0236942c4805100a606dc2b787a30f5a1e9c3d287691a9234c23b4c7af1ab61ea22c4c02115f600f413244e387920f2c271819500f20ccc26a817b02f212ec06a80f7066616140d7858889c70f2c1e4819500f20ccc0a8814d0b1208ec2c2827904ca010421484e28b1300640e3888d04c9065603c833309aa08a40a9822d0eba05e425d80d5024e17e43008c33086236943358d45032a0144357430b8b6e27d200bc01706150e0e29785bd0b110c2e1e584d5097617f4185845307051d1e0e385488dd31c743b48d928707093c1c185858476024c010442f8e2a307470d4383838e3252185c4d50976114c30085fd0bf210f46918223065608b46d28651085e1614337866d07960f0c374838306151bae2dc87468707182470283830f691ba63d6830a8b0b08b411482230dd21e24375832510020f0c3fe8335100e200c3fd865918fe1612375c6e90f1218241e583c30f161e6412780210f7e1bac3e047998f7a0c2a3c5c6e90f1218241e583c30f32093c085802100a2014c2b7879b0f161f1a3cdc5970dd633e429787ca8f33268c19a8801133637044da4789868a1e2419288050f2f0bd43f2478987961e2412787c88f130d141e58db5049e00843d987b90f1218dc30480e508b21c743bb85970f5d1ba633583c90796135419584310d060c2c02880910d5f0bb41a9442f89aa12ec11684530bfa0f2c217447b8216385c010442f8f260c2e127802082cb23dc3ee88f51a520594697424f871a059e0f4854c80e710a41c083ba802f0f2411183c3028a1fcc00b866f0cda01cc6678e010f9a059c3048dfb049e10bc2cb86eb061625a2217c3c9199e38043e68cad136e0bd41738936849f32b44d982f505ce24d20b3c9230786088c23d4073802e19241e483cb00e6059c11681570792005c336866f09aa0f2c1e1824f0c12088c3da87ad07071bac3d74167802e19b4337864907920f2c0b380739c0a25b40398e1482cf08b40ab84d507920f2c11183c302ce093e4b68021085e01cc1c141678f2e1e6c3ce87990c0a1baa00bc8ef1ab213541118ccf195a0f2400b8e010f9a1944127831b096e0f2c3f681670dd217dc17383c30c121bac0a2854d06de0fa42908527091606943e286af0fe91bae31a8cdc8dd3380c304814504460f0c6af823b0126008406e86030a5a33e42cb853112ca335c3748741192616220b3c4d50446194418d8801131e051426a80e512c6335c37586b102ce069421385268fdb1354328824f06360f2470087cd0cce005c6568ccf096e05141e58223078626d471085f70a9a0dbc1f485210a4e122c0d282e712aa1fb42cb86af0fe1388611189b51c0618241e18d5f0476024c01080dd0c0614b467c8597137125564aa82f5144110c6044807308620082477c4d50792088c1e18d591c0223bc3e68667002e11ee23d88fa9c3f1814303891288f723cc303847a9c3716ec6ab40179c0210b4293819102b2005c44885da9c2b08b40ab84d51c2a0e0c010443188620a541fc804104c937fe19287fc992b0e042a64ac9808e32523f9cac91bfe1fcc1e48e010f9a27e41f484291c3619c270ec5bb0e9933e631b8cf89c3719a42fb854688f723f42cb847a9c3318d439a87611b25385e02681389c2b08b40ab896d0042030c0f482648fe705544fc83c9085625b400787f3009e01340dd81389c270be43e84e119366383e17c886499bb16142cb8cdc9c1b0c944004e0b8b6e3042704c8ed06421f726fecdfd02791abe072845f0d5e059a703c8f3064a1fe2702c793064a1e226ffcdff07d21354328824f0a9d380e00980110476025c0ac4e01811a022c11d801b02b137fe56489f989aa251e1c083f88fdb1fd43f689f905ea251a3f9c0d102151fc630487f306161fc26fec3b30271356626a8cda87070e0c1fc4ac984a20fb42a7496d8452055404e47ed8b2e1fb23fac94905ea27f23f6c6370c121dbc185872512da16144b547cd850235640cd801701391f263d180208f8b1fb417a882a8f171e2c3e487cd0f8a03942de84e715911fce31b830b0ede1fcc3fa87250b090c2e31c830a9bf70c7419287ee82d3181c19280e502d136d64d98d9f85ea24d223dc7dd120223b447e832108f523be31c863711dd363e249848d1231361e0c881ba924718d431b892288f733742c243e7899e0f9a0d0c1a108f5000e107800281d300bc0744a8984da367a53fca8914fd339e2258ce69a6b185c69a4ccd881233326aac64d19d9341626a8d8e837b00940de4765814a1d9257dc27d1aa9) (q (ReplayFast.packedGroup 6 0xe0421483f90a8e30bc2ff807300a617c2385c44b1b1517c61c083f90a8e153c2fe85f70072328a2c3c6071ad515be19187da88ff13143fe407180e206d40bc442d8c56048424143e5885a14821b4c627073a11fa142c5f1120105166258de0802f005c3358368802f051400b828502d21ef21b4c7bf0b0d0a160b487a2828b005c0b481450ff205144c7814502aa003c1e186370f7e0f5c206896d132a0a14304832506d2166c3ba8741102e26321b4c637118a233c2cc89bc850b18dc450880b121a387c19389bc828b005c0b481451002003c00b8169028a1f740aa87bf07ae10344b686370c0e0f0c3ed83230b361dd43a08807102e1ffa0b4c4d7065a37b20a2c017001e0f9414287bf07ae26d431a88bd0ade2a844c081450b4201ac0b4427186d209c2142c6071246241445185a105090f9600b8155001e0f943df870b07ad278e0f98a848e1710344b683250c6e181c1e1870b13c616643ba874115f6239440b88dc93c718dc46689e313b2166c4dec7750e82205a385c40d12da0c9431b86070e16166c3ba8741137a2bee0358169028a1754550c6470c9237aa4dec3c3130e205c4bf496d94f215a42ec8dc718e51c2e19286370c0e0f0c46188b30b321dd43a0881705ea22a46e388ba87cb003c40586370c0e2274142c3270c861ddc368870b064e0f0c478806b07ca0f8c1b784170a9e076414285d8902f14bc2de85809017166c2cc889e8d5f030c14b4517886617521e8c3271139005e0078517002d074e28b8df51bd2312c672832d02a605e404d809907a230f425d817b189e074c2fc81270d5d1eee19188b4849330a41244517803600746f9419580d61ddc38583e4802f37d43df83d70e8e30f2007c00f09860cac00b8deb02a6145c0ca84318f76262a0cac4c3098a133428b87fc802f005c1e483cb001e065440b84310f7713243fc4431902e005c00784c3065625541e5822d0862202c11683c9079625543dd802112da12ec2fe824e902f003c26684c5002e0cac1e583c9032a1ff4405c66f184d202640589bd1012131c40b49bd8992133c4de480b89961314266880a923700e403e4017802e003c473c7a30f791fc640f84cf13891ef64bc84cf0ff11e8e26584cd0fed1e5e4c987638f9223ca007c00f0e8b23cc4c984af85f22172114c7970fb9003e0078229065619ac66d84af062e17ec6d146d9881a1482007c91b001e12de47b89a505f22182007c00f02cb384447d400f801e005c28281650f7a20120b2c6370452181c0078155002e05944c288ff10d2166407283250c861ddc36c871d1a62267c22584b70916362c1798938896f117c22c836f0be60afc0ec854e82cb18dc303849302ca039419289f10b321ddc17c82f50e3a211c698845910be10f46814165920221040b282f711cd0596478859909260cac156874518861e0c25b876302ca364c3cec57511f11d1647885990c1a0cac1568c43062212dc19a81650cae17c62de88f88bdf02dc03e448985ea24ea0b2c2ad06220cd424488f502ca139c3a444898c52122417085688453088c0078017078608a46fb85ef131e381c3a28609131a1e744bc45ef8cd6247c3d18223078617c447f88050bde16644c245f18be21ef670987dc8be319ac48f8223078617c42f785990f6f0bd449545f18cd6247c1c1c8e705ee2102114c00f002e08a41c1898f045a17c411187b7003a161a1c1c00f045a08a411180170c8e255455087b70f7a0e0a3dbce0707861d1430483c30f6e1e744c647b78f6e0e0a3a2ce1f12061e74486458787ae15be20685d4845308a44d982291c1e23ea1c1cd850a8e153c1b581e9004108a600780170ade161c66d84af04520f0c11185990bde0e0c40245f1954229e400e824d0bb60f5a1c1c3c3044616642f78e12845308b411483c30fe2093453c898512fe088c30789870b7a0e0c3a0878505ea195c19a8da71255161e48d822d0446005c1e1864712aa2a8457d85990bde20143ff85990c0e1e7429787691bfe161c24987450ec6364c2ba87d08bdf181c19280e519f217bc2f84afb93e22612550c5310a92151c0f4835d187a0f5a4f8c2f910b51fc62ed87bf07ad15be1e1800f02aa088c114822d12362a843f8801715f6336c2578901045a08a4111815513e2007415a83d71b4a026419a83530ade059257dc91b045a088c323895513e12a8600788f0923719bc2688cda8bb710342ed47f18b32181c3ce891b0fe207fc2b449f19c0a240447f88f709262a844f888f895430f0c1c187450ec6365c2ba884092371664303879d1b8e1fc631b86070eee1c7467c85ef1242246c2498d1d0fe127c629889ef9b0a151a4aac45302ae12ea4a3c40d07ad247e1a286250cc91e762cc879c911b343c22f447b8c4e15920aac36308260f5a00bc32b09ae054c25d8deb08a60da411683d7187a01d407b817a801f0cac26a80171bda135428b832b09aa005c6f581570796055400c800f009e30dc23d4155802e0cac1e484d51bd60554446826107d61762477caa11526172c552489189be0fa468c47f5824e12023f9c6230c051fc63028cf90a5b14b42a347ed9a56143a3e6ce0d11f517c631b86070eb633e436b87190a5a17c23e5c2f910d51f2617a892c8f8f04846ef41af835e02723e2cdfb1c111f06313847e8f7f0dac1ae85468e8f07543a347a58f4a) (ReplayFast.packedGroup 6 0x4ea6f9c44b1afd37ae15880209bd30cdc4294de78caa18544d64de5820e36226dec967066e24e26c4cd89059a0aa40104285850a23ea3e5c7cb1201367e315844f0562180a6c8c12105cd362e07c82ce94a718041744783836e148a36dc6db0f052916529821f043a084452241b581a6035430141af836a06ba011ca5b00462a8a6bfc4d7097135ae06c848481230be4433404f809e02441a882e69a9b114c25d4d2d8b3a2a12503c60f140d0bce1c182f311fd0e0e6b583829a37054c25f4c7f98fe23ea67bc61514093396046808b06a5331e0db852a997b09f41a94ca78c52159a649c6350c6e27ea634c5b91a9a364a633c4a91979313e2788ce89867185c4e88654984f189c30189db8a7636f229ec53d004127466538478939f126467b448989122402395c62b18d1021e043872b09d505161568144937334b462c4515883a14524aac52f0c3a16dc491c1f30abd24561b383a092230dbc6d8401980320cb43dbc153054e1eda487c5970b3622fa467c2f71151232e146885c918f11343f947c9854e349a3b8c7310ee11efe14685ce8f7b10f44aa47bb889a180a3c3c7190f0e11623dbcc47187d1ea608181eb05991e1e07182c88ee3139c4674749862e346c18945138712152a20ac1d906de153a187c4cb13a10ace2dd85ce812b0e041f84019856623fc66b832d02a61efc20a82b31b16135c3a480191ba6144c4798493012a139447e88f1083a143c47a8731087e1c5c22c845701c60dbc6e0817b0072152a04ac32d02a6135c6f584bd19ca0c3c04a87bc8a27131c262890280331d2466b81530f7e105415984d70032139470f832d119219c43288771034a1e1c320890111f623c447e841d0a26336a3c3c9230f0e13142498d7c8ee30cb44ed81791b2202340478c4f0ee237a466347879246240c48789151222131c6f94749856623da2f8c5b90c32195218ac7350f021952159c60919ae1efc20a815309ae0c544ee8c270be20acc6e98993098a26dc4d98985133e18dc20e848d0e6a1cc40a984d7065a145428781a509ca05e46f58de909790ace3df89dd19ae105426b832d003219c427286511326131439987350f0226ec4d989b70b72196c19a82b28e6718d431b8a1e8be30c544d2441582a6135c19689ce879310541eb431582a6135c3df8cd7065a0c546e98cf907c61ccc3e483c90926131446486090f521edc20e82f51b3e18dc28a81a502ee22a407185f08e670cb418a81531bcd0c56304832d02a6135c3df8cd7003213944e786710ca2231c46482b3066a0c5426284930e66232c4da8987137218dc6bf47338e92319c1918787116622fc3998de4862b23243dd8e010e922652159c32d09ae054c4e789db062a0c4c30082b3056a313c25f8093011a026c0aa8df51b0a10ec6c885030942370409983b8918f37fc4be84cb134e30cc4638153065a1d2419a8313055a324a4e7cd8b0b5636c44e7838906f2180415982b5187a0f5c25f401982a6135c00c84bc9c03131c4bc4dff99ae262a6a5cca31a961ed26fbc7670e76157a6f1c5311bc537ce2dc876f183a36e23dec9cf0f7a0acc15a8d849bdf10942ea48d18c4e23421e4c323079137b6298854a9bcf0f8c6494de3873a11ea482c5ab14f123461ce856a8e131c2438d48a3914616842cc88d0914727042cd88c49017202c48288a29b8305dc0bd80b300fd34ee2f48586939f362c623854891b314c469d48c791b216642cd88c691b3273c2d088d89b7f0dec2a64db5984e23fa6d3c28d048d1efe1c087be9b1717fc29b8aa09af735ac179c93905e621a26b5c2f905ea211a3dfc5b10f7d347668e83109ab314d42a34cd7870a335a6abc52f0b6e160a6a4c6450a8d35161cc8568920b16844824d2f88861fca68ec2b3056a0082687c1b502fa02c409d4d03855a0d1431281449a0319143314cf98b5636fa671c4c71afd33761ae83d699b716e46dc48cb8646230a464c8c90b32166c2cb88ca853f14bc2de829f1aad237e46f859b0b2e238a4eec9dd0b32166c46649dd91c216844ee4cd789c2379a45ec8bd195316642cd88b2917b22f42d089808f7b151c3de854e994716ec2b885cc992b2694649c2f51261276e04b81a3189d1eb62d887ac8bcf16e42c085e70cad0f8e15683450625074e1568345062105a620e806b07c5006626b816903a616c400c48df943a167c47048c99192276c2d088de919316742cf88c898ff0c8c45e4c578b5e336a007c00f088b0e142224c458b56153a222c44509a6378a61bc323117530ce19188b8828b05141884c278646230229ec6290a7a180a57dc037016a01ea550c317188a0c4a542c6051951243648689a4937b16ac6c649558c4e180a486c4c910091ff63fe8813098e209a3fec4cf0992274a3fbc7f712fa133c3fe47f7898e13243fb47dd8bf617fc2b243d187a21f722b7c3250add233e62b850e8f971f2c4dd48a18b7a185432a473f85721d5a1f2c4db07c9003e2d5800e861f0c3c6f747018e7e1c022f9c5f3057d0fb6273865487930bd44544071898a1faa029c66f0ba9005e2a78549071a338a007c00f002e13544aa805280330cb426a83c902a605a425d85fd0c02311c189854d05020fb411a817900e200646a2405389aa0e0402987bf8a8e153c19681530f7b17fc62347a38c520bb22f8c607126a24bc2cd8d7a80a7)))) (q (q (ReplayFast.packedGroup 6 0x39a62d18e2b0bad399e59c8beb162e2d543658a9e9ccb133426789be9c1b14c43108e0d0ac939761d1854698cf13740db8c6694a70e045294515898e145215cc43f0571393e21f848f08b133ee1c28dec894713642518cfa9c6b16642c34e0d8cd626f42d583a30ba91c9613983f48d9b091c11287250d9929de0b08a769bef0d646874a738bfe152252fca7314bd356e26884be8357057c0d54d0f8096029464c4cdd8dfa0e4a659c7030a15005e2d88016988710a432786490c9a0e041fc854f193e0f1a579c5b10a8d209e31b8599099e1cd2394c01d08a22bcc39484b8903f200c4038e1b0ffd0ad640f84c5104d08be11782b502ae310a0b3c5b3071e059a651c263194302d403e4c69864e132439a4c5191ea3136706899e97ef0324089411183160442029c43300a52e0e21b85de970306e429546198c3218d419b83211ae12dfe2d48b6a924718744914205840a175a5b5c5390b1d2d7e0da8020848f0c7c1234b2b85520b1a567c5b303ce29e22c2c5b30a91068e2c28020833b06740d14aaf8c42159a4e8c61713a23162018c0311c9d2ab601c8d12955736bc21f8c5094db0cdc151830894a716c42a749af89c2119a3c2c16302ba29b22f3c5f914a5018e03280631655178e4d78961066e24ca2f0c1c505c20a0c0ff450b830602b428545818c6e165c2f087410b02179c2f18ca08bc31e143ba85e10cad2aa6554821d043208445af4aa9955208241098b7895532dac1068b6294df137c234455b8c0e133439a45558aaa2e045fb855b181915562aa8b7f0aa62e0a2aac5570aaa2fe252fcaa914bd29765378a5c95532abc0af8aaa94df2aa40af8aac808b009402248f19abe313210ac183159d011610a80448eb3036c092472d881a3372394c19d02b11c9e032806314dd1bc60c08c7b021d1b8601a81ed0b66151a36cc0ad0dc107360e6827f03fd104e209836307410f261ae83c88817102c200850e8d93169472e4677879e2bca2aec4d109e212ea277c4ef0db212e2284c92b05ea23c2283c121028113ae322854888df37d401080ed059111b619482cc880b10fc24786e908b10f6e1528e351c410f1608084a708c90dae2fe84bb097e0dac1e4435b8c460c1627f866086070cc407c8d0e85130f5425c41f1889e12120e1c4a90f05063e29785b90c1a18dc30282f70cee31a468f8cdb031e070c2e7874f0ea21d0c39c8d5b0b0615742af827308de07c41818225067e0a24376430384e6063c182873506061b22182c46f080a141c275872905131bf411b41c38c1a16e429786771a3e336c0c78c6905ee18dc302828d051208342af87370e721d0c3a88d5b0b06328c202850903861d64236835b09d61c9c39686f10e0a0cfc1e2830307b61cd20e1c30503861b263648cb298d314bc2dc860d18d218cc1068df69be7010471346558e621e0428785c50ca91c2627f8df287c3132c24683e10e1236ba439c59d10e5398e0c881589cc307441014e5f838a07fa11bc40306b20e420eac237046607542c64e5d8a66163a674c3fd07e9197e2fd85f902a633a4196865e8883032422084788627054c19683129a1b129c6864e45887e11da719c3851b61362e266845e8cf719ec3194cd98cd63682480c5a919b11da63b489009a370cc46c547a989ae346a2b7c3310f510f462b783d0849f16d4127438b8b620e2a682c5a71a0935362688e329a33135c6a64d078b663912544c3291a0d25ce31a89728dab134c68c43f5808e1b52003c047000d0fce1fa864b07e51a5e13686970ce62a22105c0630415396e01a8c609cb3143c6958c589caf0e7425083be8a4f19b426885269b9718843314d2d894a372a296c5711a59149e278852685731d6c38c84590b0e0ae41b7852d0ead1df63be8d929cab048c17645859bd61612729c11905d910b6090842d0c0233fa728c5f90bf60382727c0b100fd393629a837d0a8d325664a88f69c9717fc2fb82ea99ef183467b4e4989ca1492723cc97027115ae314856a9bcb0e3c6f24e458a6e07842a44e43987a0082720c5371c5d38fe226836c9b930ab439547bb8c561eea503cdc9140d0a4e1318265052608ea71ec4e70ddd38ee07d81b7094a14940b984b308c5381e0f58e069c7327c44784e3783da38d60e2872a9a7b0a9469e4247844a091a719c4ed1a45176e04785da92e718e431b89729c630df4223846693a719240be49c593a627b426389c493a7131426589d29c5f16ac2a441a383460c4a700cdeb1b2922e645a84c51171104620885028127131470040898112024c14b4d4d82a23532716c279046d36562258d94811f026c0474e2b84f2163a65bc097196d38a613e8296811f023c14b4765805a1d925dcc01b1771389e1ae8020822303240884e258c020b2270fc6091c3d33de6e48cf69c0f0cc47034e238bfe349a710c1210e5633fc70bc283040138561e583f09aff0f546fc4c3d89ae114c0a88c3d079212fa61ec4d71afe12ec1eb81511879381e61a8df51c0d384e3148deb0c051c9639285829c2337a442341a1834204e2150c2a10dc9383e47a8e0d85f2217a257c4af11e538265db8b6d047e2e6a703c0f10591161631585849c0b15242ff82c69c0715242ff85350a6e0b346ffc0f1004137d615482ab00413796198837d1bc937ae1578dea809f0144049804e86c300ec1b0413b8232) (q (ReplayFast.packedGroup 6 0x6265e78475177d061e0c481870302062c5914189842a05fc0c48ad8842b085456647af8bfa1ebc0aa84b899a730b463e82e8995b0144010820103fe114c46c40c38c9233842eb80c3196107d60e68d690c5237ac6d48cad03ea29be0ab8390861b066c1868e6a8f6b1ed46698a6e9d132c6c2868b169a6f0b5c5814b5f809a00cc5af48138896120a3f8ca8918c60d32349c7f1099a132c40941619822171c5e640e781960584073425998c634dc12c8c2e86eb0dd470a426980ca09a43494cc7909a2144249884a9437192c3228cc6942f285c50d4cff8b6633fc6838d849cb717ec2ff856698db19243268516871731b42fe838a86ff129c1bf4e018b32223235ec3810e4d077635e81dc8bbf192432685de9ba727dc2cc89c29b670e0469e4cff99fe151a5abc62b16ad349649d82f710d533fe64d81e90a9d27be68389ee99031f442bb880296af1214141ce850506375a5a0cdeb16ad1b0e5a087ee89eb13d43614b419682201a5abc62b190233fa5a0c3370fc91f8e2218d2488ff13143f1443188622d042e38b568863172c2e28b46847710c4266847e809f0cac11d8db30c56112c32684a1024212141cb804e94e717fc15889ee809f0484315844b009e374c7478a729ba723640e84db38c920d6a05bc381016d367608d856c87cb13b41f2471f889613fc6e98623199e120a30ac5091309013e315844b009e38046f5853103a1081e10386c8857f1c7c15f423b865e0bca07fc5fb0c0208ea077c0ef01fe00820d5c17f0355157e30a855e9abf357c6ce4cc58c4e3312003c0ad000d0fb630b83ec8e530f2c39442478b36091a277c4d109dd30f600d8c3c8807100c6d94cf7886a3a22557c27b040114ee313853a8ef714e455746538ca633da27cc66d09f11c9e2d2877a80c30184393452d8c1e14b2701c04d1cb5379e1988e029b7336e46f342938b5e0a4a0b4c4c902d138663028e18987b004461e4e3b89ba38ea70ac4d51c29281e3068a069bdf19ac6f740b381661b120b7c0b302dd318601e8c60835702840d54ea784060804168826707e9375e2fc8dd692db10942d5839b12d9136e26d85b1084e02521f2c66f07c93a9608089ce9d3b131469d8e98922310f42fe891108ad367600c85b51b393a5e2eb85d518e60e8c2b44b838b562e0a2e6c59d0b99369e0fd81d699bf181c66f4ccb81f6050a62dc4a518b51cbe26d8cca8b871cbc2e14d8b8b3e369a510c0e51b15287e47e893705ea26da50bca17143216f450e4a178b7216ec50b4a1b943628842db8a1e9c6f189c2424dcf88de03f4631455f8a5e16f42af4c29864e01ac2678c290495370619684d702a63702532c5a118d109161c08db0847f091411f8a649b132ee46e749558ae62552550c32d02a62a820e8c2eb05da0a0c0e84d7383360d4a32dc5bb0cb5357e2d38d9c9a7b16946af4ce7824219f47478deb1c6d2e1627f8ce696cf13fc2258cea92471d4439c892295db012c74b4a43981e08445c2476b8a821daa3a9ce9d1485196e3a9865a95cb17fc15882af1b0a36c205bc5331a8616c46af8d05038e00e412880b689f3188427c86608fb71f6c18f87ee911b181c446424580d208fc572824515d9293e5b38217149d1dce1418772810302cc040417b807a00e40bd4583844a29ba184c5831ae60c2229ec2a51a7a14f25a8cc9b03ce27b22f7c32f03ce362201bc0370bdd2a6e5a88b3702be2a6a03ec03700f93a8e229845118693a866fa8602998b12846624e9f8c4631ba4abcdbd12ad3a761088a3e948728fc1078209148536de2d38db69d37007c29f82388ef30f3c3bc4e9989262a1274bce75081219d22e6c41d0b9930962d6866f18493a561978df505993a4e2a5854f0bfe193416645138a62144a748c2a501fa0b2a29dc53b073e1592747c03d006a04fa746c5490c9a2262745c39d1b5534261978d089d1306e42944e87884e30e2742c5f90c020baa6abc051131103c619782ab01e234220cac3270b420652124c3270b4201ac267824894df165c6ab437f86fe29ba4f6c5b30a9908d62d282311b0a1dea05bc07b011a02dc6248234856b0ad426684c913d936b6323864507e2320c1fb49d38bfe17dc17446cd8b3e16dc29786cc801302ac00443eb8c8e274a00ac3eb1a2600544a34da589aa0fe2236c2a708d926260e2835e8d831244249898883831b040e04cdd84f236b235fc6bf0d0d07460e882008d330d6466e400984de1a4a003c3fd030211cc00380090d31001e0c08473000d357e299854c8723114c0704117822e310411b41f58562035c1708da518960c620c2c18503e9001e00383908477357c11d404581520112741c6a90e060e52740c1a5021a04e273fc19f024935060c5872c87270d641c941f587fe07d2396c06504e61a4a1afc35f1a811bce0c586748af715ec1c944958d5218c437984948e0302bc2e584208af71c042bd43e987d21cb273ece77113a39dc18f88ec95cf22a445783371185298e6de89ba847f298c121823f14cd298e531824115cd39ee4c9880501ca23fa67fcdeb19fd39e603e825a9cef0c8c18e88ae9ceb0d5c69c4e73891a264a738c47302291c9603287249b4713e46d14b63823204fa34cc699000e00341c84a3f9ce22d8c10f8a3e9ce3085c10c8a4a836706cc2914e6f83661492736c4c509921f52735c0dd02b1) (ReplayFast.packedGroup 6 0xb4455c8ac50316154c2048e83022900160e2804d001a00d405c8d8501ba0e042a28543000a00b41d983a70762017c09e816f03220bcc1688063155e35a41008e1704c2026c11582eb0bb2033c19986250376141406f80e918222ea406b8c0481d3032c239849517ed037e5778b19161e035e2bf8164819702c45fe40b983ce00160e2804d001a0e040188cb5006a0de42a28543005a0ecc1d8805f1962001409e8dcf18ca361c324864f0bbe0ca429084f100c630b425a8ced01720874434863117522a74120883281732f345e980b18c62285a002c05f19620714026800d1b0a037c0638381006232d401a8379070a15142a1802d07660e9c1d881cd03fe31d46ed8ddd01363a842ec858f019e182c31088c908de0c6c32784b909ca02c45da8af7179a2efc5e3818b05aa0012058c21d016202e4064c84710a60cdc43540b9952a09045cc40b191662b9c41b883d099628d43a5402d838a013405c400d87620714026800d019200b458b80b1167202e606b8d8481630ec401a812d16aa17845f58183158607140ae80b9153e02c406586ab0d6a06a40558bd104a632c2065c15d0196060c0a440b982ba032c05080290d6e0bbc346402d817203a406483b30762071402685d902c600b46b48543070a1b246c28d9f02322c6c5898afd163e2bc42bf85c9143a282424789f682c702e407483a70766003406481c5006a01340e681ff18ea376c501808d0fba058c324864f1b960bcc5448d27065e01ec6c281f5025a2bf45788b0314d2090457341f5827a035c25f4163874e1f7416482f28223019c659839281d3071407481cd03fe026c067c35d019d03a61ae81c5005a35a4100809b019f0e0436483d68173071401a804d017631cc13d8cb104aa0de405c40c9801a0ecc1d383b1021a058c0e68c7318ea376c5018e37019e2fec55f8c0317862e845f080c9080202bc0c582d50e49033e2ec8551008e07d41fe80e9046e11cc1ca86fd02222ac455b80cf157504465fb811117e22eec2e48a0b05ee221211bcac70bba2fb2074c3fd0d521a8c38180e908e60e520facac3181e2fac6098473022210247414163801a0ecc1d383b1006a071402682d102c62b0c6078bfb08e62fdc354837907021c0c11b8c071c4e07d46e386c91be208020b1c2d107660e9c0e2804d005a2abc6b482011c2e026c1bc83810d9236141eb80c702c6300c5e18ba117c2100405781ab83161c920b1c1630226043c239818b17d9058e1fe80470d521a8c38180e908e608dc5d38bc9019e2fa2074c04717aa2eac5f680cf815e350205cca731959018e1bc8d8501be384a016c3a71b8d00361d881c5026600b405c810d019e0ac4068800d01d604dc70b838119a2399a006c0cf01a2031c00680b9030200b416883b3074e043c35186b900c62ffc59a850d0db206ac0ad8a9901620e0403e4063818e060405680d1056207141fe81371ad2018c75340cf809a07146c240b9805a00341d983a7038a013405c80e9019e3612074c0e903060cd41d881c5009a2c5c5858e8915fa0ff40568d650aa218a472581b51be606b458986990d7103a60e2804d01d102e601681c5009a02e4074c0e91606385c17182dd06be04de06a88d881d3013407440b9805a013405c80e9819e0b7c172898881730e9c58583b1162e00341368183015600b41d981c5009a012c1fe80b901d218a46b140e9866a392c0da8d84817309fc0948af11d12019463c402d801a0ecc1d383b1038a073463981ff18ea376c0948a0304ce33140168b1f162e2c2c5818e8915fa2bc420080ad0b92012c0c180650a3d00b62ec802d18062fec5e180e917c100be16a8936805b176401780b9005a11cc60a8c0f01d30b542e4893681732f440038bd4805f2fac0038bec801b04cc1d983a7169e2d640948ae108e6003463a8ddb14062d2c662802d85aa24ba006c3b302662d641d38b4f02522b8423983b116aa0ff40e2804d001a2abc1008b4516ae2d742ec8c8e801b0b442a883950dfe1a9408980c71b090016239811680033384017813316ba2fc40008c03000a04a458f400583060b540028bf307620ecc6098c15015a143463d8e70800b32d415b803506ae017c09a80f9182a01ec7388aa50d421a9c35180a10dee1b8c35c82fd1b76124c016837280032fc40c183ab074e0eb46098bf30e4e30540568ad9189614345d781ad00ca1ae435a86f902522c7c16a86f100020014006805b06e20fec1ec8155181900be5f880b916ba060c65a82b7159604dc1d583a7075a304c5f98c15015a00bc2868455035a1ae434e86f901d200341b94137980632d45448c2d175e09cc0328acb01722d7415b804d026e2fcc0178163154a00c412c87ad1bb5058e025827300ca060c0508163190a1a3435b83fd080e09040658c13182e2f6459e827b197d04de02583b10702304c01880ad07fa2a940b18c84817332d415b8d67025a02e40998bd9163e04dc5658a8904da0b540c58c150192177461686a1175e1a6c03280e917e60ec41c083a7193a304c6018aa5014a33a2631cc630c9a151a670cc7505ba071470b88d9196a01347514ca5854a18a46e3853106ce2d7a5e7c035009a0cac68e801d0a6a16cc4f74b23842e329256cc27504e62e346258bae959b132c247852c92ef06e406244758c6a18e44bb421593ce284c505848d13f9))) (q (ReplayFast.packedGroup 6 0x36663a812501b215dc06b40d980ca036416a8956805f045c01b8005137a07140a3800d01da013401a80210732001c086809f03ce31d414d899d029200bc06c4149828e013401a81c5000e04340ff8005137a00dc0998d8d0f5a00340768021073231d40f380f919a216946258ddd012e3484030818706aa099c2a88867117e0874000828b02de24dc16a8be0828f00140e2800d194a00da092cb451522057c5964117826a00da088c5030981039e1958310818f18ac242856d0c02031a01bc0371bb6071470b8007021a0442052c0a5015a29ea06ccbb708e62eca063c7bb03450196497899f05ee217a01bc005038a00d402680650019001e00281c5006a013401b8129018e003400380d9054a0b040ff846f012e14ec09240c78252071401a804d1bb6046464d80c6806f00140e280e7006e2abc6ed8d690402385c0588097022e04d472586e118ca033c6908625028e2c7458f806315fd051e0a38b0315e22b44183896112ca16ec4b441478e4e285c089863115f1045e01b8ddb038a385c088c0050221044e2e389ab035226da088ce4b018f318c3704037800a071401a804d001a00dc0998065800e1f741cc8df4806f013401a81c5000a003408b811103fe027c06382670136025c0e68ddd18e6044c2a880e700be051c1db816301da03e46908021030e0d540a48427006e0604032818515c50196030818900ca05bc57a418995a629ac0af802c82c7044c09e40658156058c2e38b0716162bc41ab806502dd058e3d889b7133a26442478162830b2b8456a8add15b60194576418183022b5c0518a60830302ac0508a6682df012c2048c9882c72c6c5848aed160905263d6843a828f071408985630ac20e645af813c822f0714002800d006a013463a82dd000e0b146e3839908dd044e0e28005001a0eb409a87dd000d044631480ce81cf00144de8005038a376c06fce171c9636c206ac0ef08c9033e15282ea8197265c247898a818f11241e240b98cda372a057c603010b114c042409f998a11343dc408588a20082033c321124e330c429402d8fa21f9417b8804805300a4073400d8a621b82003c2c90c9a3632002c00d07660e9c1d88035038a013401680b9155e376c6b482011c2e0b4404d8267019e150c1bc8381070a36146cf8deb018e001c09982eb0c4a0014728814902de019c2e285cb11de2e5457f8bbd014a06aa033c149018e019c0c08085013e062c05783f5014a2a3a04fc14917de2edc5ef85530309021658e8b0915f2154c0c640678292031c2ec86c9042a141404f8067010a1084388870f0dfa1b7c38280d50196037c57a821d05fd037e1ac84031a720f7453540d58226062c2398be317ba2e5c2bf89b080cf043c03340b1838a385c6b480351bba2f3c0f640678292032c03380b11619032e0588b1480cf012c03387c306b2019c57f8a670aa6343a04fc1490d421aa438287130e0210840528a8d150e2a4c04f8a8a800f0714026800d0172376c1d88aaf0bb2361401a83791bd6150c70b8201013635a41c28381019e099c04b802d07660e9c0c880070722061c0638d9f0d920b4407680eb036a035406f8cd10c4a356c08785030d421ab40888161019611cc08b8a9b028d04464ce81630311001e6cf83b10bb20ecc1d380071bfa06d406a86251ab626dc10a8111035315d4433419181a204f20a3cb3717ca051c5d14163843a219a0aec48f0926220205cc3a71b8e0e9c01683b3038a01345018e3703fe099c04d809718ea31cc0e68551001a00d42a183811b0a033c2b280c70c4202e40a4815d02c6171408881331ca205bc0c0818515f22edc5c88a8f03160b540528724830b06340578bdf030a2f9a0c6cb11161206161ac821d0af506060328067174902be0c58047015e1a5a0b1c14917de2c745d68c0118162f5c0c5804700ca0e4c057867482bb0e9c06781490a86159431086c9070a0e041bc83b10bb20ecc71b855102ba30f466881810a0a134425f8157030a06345e58bbd02c62a4a0c6c5cb0e021c4437a85790c0a123c40e89491386374c4ff896b099e18620c2c5c50c6226da0c0c1490bb2140c10a85cb0b8a2f2c0c688ef178a019c6fb415d9c6e154461e81490bb233440ae85cb0b8a2f2c5de88ef02c72f1457f806706b2062c687415d8c62282a0a4c3fd08020fec5fc411182222d6c5a98b4916862d3456f840100ce0e4c057804b0de504460a4840102222c445808b0900ce0e4c0258cb2822310040568047030204445e08bf5173e35742bf85c28223060402380ad02222edc5f38b9b0d3209a2088c04702ba04445d2415d8302011c05680650e5a061428586fd0e260e4c2108c090a0a140a0a4c0ad17de2c745d68c011816060c023806507fa1a52003c4310b9617140038bd6817300b400280ed05e500160028e50800f172c2e28aff000e2f12016c00d07660e9c1d881c503de013408685e1005a02e40e68c731bb617643ee83190a860e14364847b0aca182c31080d701d2259c49c89b7136626ec1518dbd1a3e1b6c16d40e98aee037617b893681af21a4423886710ba219442f886b091e37a42dc8bee817304646c24063843a18c4434400587620034002802d154e0e9c55e83b3158211cc05c8035038a01340318c7318ea280c55a8ab91c6e176456285c705aa2532031c54300c502e60e28ddb1c2e) (q (ReplayFast.packedGroup 6 0x30e28a82ff0b561384061836f07120de42a08e2f1b1232ec08486c9028915864f4857510f513064f2857510f10d0e08e834305cd11266fe828b992e0b9a0a2ccbb17720f4409888090b560f5c2ea8647028a140c260864905160d04224843d0f9612bc71c81650c6a38d2260c1590979051665b85d8821310dc1d883af028604fc05a8192818714542d582ff09c204c42a38727188a17f42fb8535001a0f5c5dc89151c0604741dd8503086e1304084845301860512260cccf098115060068119051d145629885410b5636341bc89050c52145412980ed151204646fe8c97019d04ee075813a8a8318a429ec1fd0acd14b61d380011b55032e36080ca8a2b16ac17f86290a6214b41b88515120a14ee08c82ed000206d409f452d920a16ac28fcd8d071214c428dc14703d914562d58d8d071214c431482ff074a36ac286c1fb015d0fce64f85d88263091429a85f70bfa0e042148a5302620f0400083fb1c0504c61228a530f5a16ac00684a1048a14dc29a84290f5a0e0408c8131004201ce039803908260fca130c91b04c1142e1008001016a04e227dce4d0a8e17f429b80d4801b17fc2fb82ed05d6003470b44e19c42003439544978c4a0d2427d8664892b360c01883c0890f132c4064485898a131c4df4483864a039466f44418c4a19ac63784410ba911fe21f84e7098a274469489b901c63a0223dc7db06420c9c45743b5876a04e2239c47306460c744184477898a132c4374473907e0c7c416444186920d1c21284370139043e31a84c509ce18143b787770e9635f460e87210e3a060c1f68e4f087e36bc220847708f2043c6208e7488df21e4248887a84df09dc1378bb688a70d041a1809c82130ab417482ed06821a0a063c109018d030e32680c2889b06bc07b8138889312e425d800f191910c6266847e884304842258cc4817306dc66540ab89f202ac05c404d82460132203c4ed0e1508de0908cc5073a17f43e3856b09ee13cc0fe809d046e017c72b44038b4230a2063c0f5004102e6254866d018e08dc05c43fb8562394a0a8c15107210fd62ce851481cf0cd411180e6857f10fc07282bf08b10fbe325846080f30aac03c43d9892e1f8a1d6c4ed102506861ea858c80f313740db80271a8e30945568031034201e2131c6711861031e27d8e6e81732e0404e40b5811a1c32055c347017100ee12e8263016a0a7201bc4e11c76316c07d84a5036e00dc295852500760fbc25980aa809b013406340af809a02ba042c04d0109035602680d4872b013463040ef809a03ba1c9c04d19fd0dce0268b4086e301344f7435f809a29ca1acc04d19cd0d5e0268dce86ab01343b54235809a08d218cc04d0bdd0bfe0268ae485f7013474a42ef809a3a8a172c04d16a10b8e02689da85bf013461342dd809a14f216dc04d06bd0b060268df285370134709428f809a326a145c04d1a390a26026846e8507013472141af809a06ba13fc04d1bcd09e60268e2684e70134703426d809a37d2134c04d1bc9099e0268dea802f013400b4259809a361212ac04d090d094e0268c34813b013404e4237809a3082010c04d0041089e026844884170d1406641f5831a24020eac5ad079e1de46db81d50bee0a0463741b38d9e12f20d5c52f0be906a6249852c83470cb46994191809a02141448020831b01342a041898372149a0c3c4f11a7d0616278866d0a49060627f848282e714e42c786451b3101b62d88c38805700ac12181bf00da1a3c113416f84260a3a0b1c04d020637fa0a4c0bf04f20a720a3c1fb194d04962f285eb0cf5045e21f8cde8227079c2d98e048223332473c40df8b52163a04ac5b1012903662698d0a81af2f242bf8b92819b0cb459240b18b66146a055c1771a9e05ca044c5970ead014608383311c4a26ba026c0510f6601343c682f90ea629143c981e70111027e16a82d315d5019e69b8b7c80c736dc2fe8cea80c30ca461240479ad2378201bc4e108d1003629b81c50a91002624f81b2800f17142e58bd6800b38643e54001806e00346ed8007021a07141008283000a385c72586e101da025c05880f902b20b0c710811700020edc209809b019e18946ad81108003071400680051bb6001c0868e171c962bcc1d58067038a003470b8007021a00dc09980051bb6392c37080ed0402025c05880f902b2013401a802106aa033c31282b7155e099c04d82d11ad2045c02f8cd108760184282872700020024023809f00c62d6a04fc0ab1b76087435c86df05f5011e5de8b2f168e1b2c5494009821a061c50b8113008e00243188b42808f18c45e04009808e102469c85530dfe1bf40b786a5001202846448a708003001400380370266045c00681c5155e385c6ed82d10402099c0868e4b0dc203b404b80b101f205646b4806103ce000404f8b45169e2c9c53e8b5901461024239820a813f027c5dd80cd1665027e04f8a751522033606680ab0de1027e36580a116762cd420484731591019e0e28005001a376c003810d01bd00be308860d1341003601b81c5000a003407c80ed0202045c0998007021a00d40268d8d0a621eb44de85a503ce334414d8c4b028e07fc63a80971bba027c0108d210732280c1b683c3005e00b44de87ad1b1a191463a8dcb0b4a079c6258ddd01b2019c06b8693137626cc6de85b90b01035e06b828d119d) (ReplayFast.packedGroup 6 0xa844b687ad137a0de41eb8e0d0b56014c74b85030c8e06ca2bec9050096078c04b8cb703fe16ac29885691cba17622bdc2a7065230fc2bd8d73188d15ee1538329187e33541884579820234322b5c2f710a5158e3f384c70fd5158607283250eb6120c36b85f289c3138449e84cf0fd1138626684cb0fcd130627084cd098115063138e8a873f0e7c736887a892b324424a453b865e044a28fc6110c26252a077c1d901dd0986130825c89f322fc19188fc861b13c41868dd088ef16c43974441917e0c7c4b243bb8c9a06dc50d8361004d0b6e26684cb10210a8648281e3137a010429886270542180c22782da875317ac22b439f899a13143eb4371864e20ca1a4c587111a10fc07288e8857f0c9415f4071899a01c203ccd27066203e403c8d1a8633012c1c142a18fba0e7c136404b888a012a084c5ab02110a6e1c280ee82fb00c40be414786f62bca087cd690775012e025837081570bbc46c404b80960a9446c82ef0751012e22080c50156012c14d8349068e13e404e84f119ed02ae22080c5021e16cc2988d07009602ac3128318821f11040628147015607b40e2804b05360d1419a84410ef61eb408740ab888203140258441028e0a6c19a834503d20104393853115e6151c087864b0155043e2a982a1021e15dc23b84ae854318140b282f910660a84429429b85360dc622080c481b7036c175429b828e1504020853106f20a6c2a2851f0a760dc22a9c8410aee23f228fc04b028e1504020837904ce18945dc851e8a8314c402586251a02151a29ec039007a05f20a3c441028e031229dc0db1d09110602585ab0881147e6ab82e8886310c43f084c91215146e1478e8c8a2b18e431b89628a23152c286c5fd0bfe0742285c5ab13f104c60988a150b32275a27dc34719b1119e192882681df152c2a785fd0a6a14dc32580ef08cd11ce74680ed051d108e08c815181d60542203c9830b4222fa1e0c48f13390e964d8859913050d96156829e861f317c0aa84068263165c2ce89d4821f043c4f584c71385043e262830e8183089c098404b80960304062c0c508e50306298810f054a3a340f181eb0182193446c828906ca371a060c10f0a623a340f581e30c5203042a384a9011e14b40768b62821f043c2bb804b11fa0be408741939a3e1a4432b410f809611cc0a383a50b6614c428d8147007a0e942a2810f018212a41e08423086a14c43148e8f028614f40c943a5828e03042548d8d06f2010413385310c52147c29d8370874737b41d183af0749051e6f685310c52144c1bc8267028e02ba1d2ca790c9619146f683a50a55138643684cf0fa9130626587d2874729e432586451bda14ac1d18dc4890b04a46eb40c180960304062848487df152c2a785fd07dd121602580c108e71124433446f8a963a4c29a8537018d11362d98370889315c4431440f83d215042a3440b8c6e22521ddc20104f60972062c5770aea26aa04dc08d013610ea060c0c1018a0e1408784a707810e6e18f883286af279c2bb815d82ba11ba142c3fb04a5031629886290ace18a429880c507120de414240c58182043c1e0848b0189043e298854b0c5200042b340c58a6218a42b385310a9607ec2a385b30c9a03041dd839906ae07b401c81fd07360f04025810f023a04bc04e82990189043e06083bb0a62151c2d9854b0c9a0e640fd8357084207b439381fd07361eb4168844d07a2043a1d2c3a51b890ea62988e8c821f18b408740c18a6218a406085b31a0e16141a8c1e906330d7c05740c186a214c402587ad0632193421d80c1017a329c6e3814707320ea41d1854b06ae32e40a14351881e371a18cc5310c52151c72e838906f236ac142c2670a1909de2d58052809716ac029804a8317031c18c413181de34b2061c9790b4222d204ccd690b1d012e28a804b0b56319404c81eb03c615046d8837904b20a2408c80ed0652112204cc5491d221502047c259051e151a025c08f19ae1454098809906a21c9c1b782850afa030c50387cb095e12dc707843f09ce36bc55587150e2e012c60e87210e6219641f684790a1e144413b840b0aa633340c580ad0f561aca1a8c08f05a204c428a809906a20e4c212c01d18790d460618a0700320d44087c7cb095e12dc0b28e0f021e202c2cc89f0850b0a1424284c5098e15d4436435188e639dc3ce42858ac211dc2658575139908be09181d0828b16ac2a78e4104b1023e2d5808f02130e1425384fa811f145404780990187030c26084910ac1030e249848f140215d444040998a2a08ba047c5150186051409882ff01320a141b78543011e0e4c480832b02320422047c425011d0a1621285ab0a8e15040f4808e813314540618145045e109404c809b02620d442708db1011e0e4c08c8284811f023c2ec44e18a6e08044e9422f85fe16ac27041458a2a16ac2a7854907121502061c14506de030c1c98119002204c428a82ff0b5613842a08e2f050a08bc1958109901218143e584af1c72059431a81090b321c6c38a871d0eee1d0460e829f11f20be419287d0850b0dbc68382d10892038c142822b05ce0cd43e584af096e34a4707422b84560802224cdfd0a1602d42244285940e20243e584af1c7212dc0b28e0f0b32043c6d784e71bf61c541428c1d1b7105160618393023214542d5800d0a8d042622f80e314dd))))) (q (q (q (ReplayFast.packedGroup 6 0x154c1b8450b8a16243c31b85d90ab61cf41b889550bbd17d61468bd48bb326444c6895510b916be13b85128aef0bdc42e457588260ee22a9c717065e079c6888c3f058e0b3c1b782ab0552038c07e802108be0dec3fc8dcd104e25e2289c0f10706184c17b8579019602fc31987610a760412285c7d1100625543ff40f181e206dc26e838302ef03e41988177033212a409e4017828e094c00b40378c9200da078c2f710c20bdc66b80cb0c6e184c05f86330ec21c5c289850b10ba0e6c2cd82f301e220ca289c61319ae032c05f86330ec21c5c17b863710ba154c0328d3101c6144a2a9c63f017e00641c7451385e603c60f380f11a1217fc154825913d9142e07180f905ea23cc69888f480a3094c028418b83ce062a27cc04f0ca113de13682c68993078c163438f90c221744198853063e0e6a082c6370c0a1f44430838f106503ce08280f3051d0a5663a81cd1bb903fe2d7808d052a03fc12e44a38b360e6a24bc8b5132226342c1895a89070c6c23d85e10a16097a23ec599128111be31b84e10e6a119e2cd8599115511260788392871f166c634418b8b663934683854f071e062a13fc27f07a109a6304846680f3319403c40b9894a02e20c7c597031d005e0a3801680a309a402841618bf60582004c4f70011111e0128b22888318dc47d443789aa1ca21e2c66d092d051e29a81468783124c74e4195899e06521cdc4c51d310e661528e20831f15d40c741698b4205a2139c2730b510c9e3f2832711510d5e45b83270ff50c8649383210fc90c964d1898f1a62266a186c8b5064e1fe212fc807064e230a0b0c601061a1572089c3c11321040e5d5825f171102fe081831b0096044c08180bf02c213e42bb8841064620ca0b0c0bf0206058418d83250f6e1102192c0bf0206058418d85770f6e0c92089c11305e50c961cd885282c31cf42bb83711901001e0038160860730dc47c427f803239f2081c103060609fc66b832484ff0c0c13f83851bda102c0f1822707890c6631080ae86070c6413f840b06d2040c693835684ff0e642bb844882070c6408180f5870a128c679846f01ea111c1294103817e012c13f80c5066213740db80f902ee009c08184a90f5a378c567807f03320c0a13fc0bf04fe03121f9c1011af10d2622f845b099610fc4e54103871214f40818e9284ff0c6405f860506ae2b3c3d688c91bc60e642bb834909821d6c318827e86af378c05f831906ae0e642bb87ad159e23241f9860504fe1d6c31b886484ff217438c840b0096019421f8daf06de36346f6864d03c61e1c13f8288881707ac2894399817e012c06ec0dd10cd0da63ee839904d90d262a9840a864b11142648349064a11f42bb804b05ea1f3a1a4c0bf018a1eb405f80c507e611f42bb857100960bd421b8605109a212442787cf198e212c20e86370dde0d2424184e5087a12841b443f3817e20243d683f28aa718840c344c9817e154a1f9c3f30ae2132426284cd104513264f484c91031121e2fa8e65090d175e2eb87e109961f7a2ebc4cd099e240a1c3c3871036132c4074387899a133c4e042db85b60e1a2b7c0e51c9d1586249848f122d0d2630287770e3a0d24072856106de393c0ec8ded129511f602580bf143d102e31a840a886f165c43943f387e6207426489ea87e713142668824877f23e419287fe8743272c2cc8a08870f270c267881c818f031c16442a1870e00f4234427f87321f7205fc0bf0a760c62102c24d1bb905161c9832f028906ee4d0848f132905160f3861901da0b3208fc11f033a377a05fc3f3017e04e62d584330cd6175205fc27f017e012c1c18145151102fe02582a10b560fcc33582051bde0f1c01683830bb218641df8145059607ac0f18083011e00741d081bb00be2e0c05f8139199e297c2ab8a5d0f0a29dc59041bb877e16ac335847d037505162d580fd01da05140f1808e837716ac33581bb0bad07de2b58844837716ac3358cb70376175433185f71b620ebc1d881f6877f19ac31184a10ade10dc02f8b83017e0efa2b7c5ab0cd63a7c23ece290bad0f1e2d5842914a60e041e38c9f1b490efe1df866108fa050228fc60f0a3d0fce1f9827f8b560c6430c856f04fe189e0f1808f003a09ca30cc5ff05520aac305c2591b6107b669381ec87e709dc1f945f59cca20621f9c3f31c660e142fe804b078a0e0a2f9c6371926124c50845ef93ea124c507458186e21f421f9c58107e517863ff85df864e22ea2c0c04b07060ca461f85ab0b01176643182f71265160615381eb03c6311c0ab808e8a170a9c14f43f388f6012c2ec83f310123494150858087e7142c1f98a528bb30a8402584291a4a202423d8581809616042ec85751265176630288631c22213c6b0882e8b97112c69184b9199e05542404107820e0cc402885c785920dde1c3837704d9171649884c7098a24f22e1c9a7098a26522d6c797098a32522d4c33118360b3c081826c82c70cc40b142a185420c644de890506f209ca0b1c26d02c60b222c2c927063e22a22c0cd2505ee15ac42e886510c2360441945638ac61324267893e8afb15f441084cb102915f626684cf138d140e3f284cd125901c6038894509921fa2150c9bd07120c641bc826d0b5624140f1808f1c1a012c28182a106521d240688a8885430a84281c57d06310a860258319120a) (ReplayFast.packedGroup 6 0x584030818705960e6e2fc816d0ab90e3e2a9876082e7188429c85670a72188461681730b1e1dcc680416992be25640b488ae871b134c24c871e86e3257c262895a86db156c4c9435d97621154559435386220d4c188819b062d0c8619088c083bb0774340433d810a12ea190c31f12cd0c561cb848086170c2c3ae8788817b02f421d430b93fe0c2c4fd42fb8c6a0c52172c79b1359047e1cb811e859b0d8c2c642879946097213cc63912d1061669e85a504f2163201fc2c90bfe180423181850c9600fc2c6426d8b7626b212fc3d506d9093e5f38b9b0afe2fba0dec2a704da3a6c2ff81bd04d907b631a85f2837b0f343bf41ab87a613f20b1cb89041a2f52063c5a903be07940b140a58c260e6a015ca3b14aa296451c8a4d148228f4052815f005500fe01f835d04da031a0c2ce2508c9060626f83f682ef1afc0de417182e208341078a5082e3292410d8b768083010416b82d3160101065748b7a807f00fc02082ce800f001c60a8bd50b92303a07acd31087e181c30f82a3035503c649185cc810f18ac24f8121075901ee24e830e80f318940c340718c1e18342f740518c1e18444cc400f8c2212445424009801e24d403c85b100a201c424f8381084e3a1c004808709da35342918cf701e201ec0b8801100720564236838281e316c41c08e8707060cbc127807701da0b9203cc00f01e201e4043838300e203d402880bf0c0a037429d832708de1d3c3aa8d250b72173c454828d108d021e03880510706112404340f184ee0142038c0f500a2003c1c1807102ee13841dc818b09c101c607a8637001e02fc0bb80f108be0c9c0c0807082ef0e0c02884dd02ed03d602880f5070501e62cb847c80e32a14496848f125d0146007805100f2061403885ad002f349c1558016830b01b41794105898a24c203cc051001e0e0c0368105030a01441c1818b001e01e42d88637017e181449888a90b361dd41e08a851c3205d41b785e90c1e24ec66f893301c614c47068a890a9a211c06e892703b20a34123418b865e097a0c2c185001e24b20c2c38300da01420c0c59b115101460078181098617142b180fb084a38c40288c95098e14220c0c00f088a041405f800f030218dc0c28467150a03c43078e19001e02fc454893b126638344238299126e12842fa4185801e11140c083830c6e0cbc0f38d11059e0dbc0718185128a380449f41859a220dbc00780bf0c6e24ac496859907810606007838300f301e41938cef064101e62248078820b24c4249892c81e31844032407980321612036c10106fd01862688184802b112c3118180801f138c00780f10c6e02fc302838303160a1c00a806100da243c28582f710ba20cc016856b0eaa133415186e5066e3492036c015050e03c400783830316184c05f807905ee217422c8633020a1d82030c015001e0a1c0788383031618dc05f86050652018448781ed08ee0bdc01680dd1a4a2a2461f857b10ba13341b885b901fa03b4129808d1aea0dec03d841700d907b648786370c260bdc016886110ba0dc41cd40618706005414380f1001e062c31b8613017e018417b802d10c22174419837109450056143838301e203e41988015050e003c1c1838d03da243c16641ed83c607ac30c81ec802b06dc00a42cd81e2062c31b8613017e00641c7428781e2003c1c1804f04bf079c12780fd01da0b941bd84f6849f079c2da82cd049e17fc6df424f83ce0b3417d85ff049d062e26f8ea480f3127c1f2400f81e2112c0c584ed093e317c0aa87c1001e117c0438755078601e41f988c90c6e181412f87750e820bdc692881710c5097e39e825f0bc2063c2c04087836e03e41988015804e127c62f84ed002a1e0a03cc0f10316003c03c849f0cde134427685cb09a2317c27681550a4a1fd4544400f88be0fa41e8800f119203c40c5850508d618dc30980bf0c0a0f64473875509121cd417a8509143e1d3c3c0889d0f2a1e442dc8d750b9e17c468f8419083e0a1c19e808687b303c40c5838507b10fa60c580f1036e137424f8c5f09da1e0c3d7852507d23522007c0f10316127c0078c6703150fce1f988e6801f134462f84ed001e172a241c2f710b50b7e3c588fc83170b7c0c5848303160e1424586d48a17184c1c74483892615da22fc53b07051166249886085bf0bdc430418b81e218dc30980bf031632a42b087f70bb2171c5428ca90c2602fc18d847b061a18cc15387610ece1d7c38b87430e76307416f82cd08be038c07e80ed0b56116414787bd0a150b7e23d82a7063607ac623844b02ae094c14782df118e120a2e3c5d901e2126c0808ea519fa193c2e345d98ac21fdc0c58ca90c6e184c05f827f150915860c58ca901e218dc30980bf003231741c7c2f7071d154e54285df12f2131c4c5418b8706062c2b087f70c2602fc30286330aa61d822b0c44901e2317431b8613017e18cc3b085610ec617642efc6050e6a0e6c265897c8bb3166430a4561884a1582021c05d008505de0db817688bf11b407180fd01da117c14787a6863314c418c438d8b620cc416385ff05560aa42a6837b071a00822d7c34b0ccd0ee62d884a90f5a0e0426d84271d0e104c61783b88ac30e4c13f45138ac22424248890a81e318dc30980bf0c0a03c428985af070603d417b886700ca00b442e8597099a123c3198a850ec2)) (q (ReplayFast.packedGroup 6 0x334c14781d7015d02267208200804f005c15280270156009c00b8cf51d2203b404481fb010b021416e4089802e226419786490c9a33d40768e910c4a0a941748089054a0b8c16e81d70109022663e80c50111009e00b80270c4a0a94090844b03a1009e0138017054a18940818c7103d6033c08c8253051e11443014103802e03d667a80f19d2211ca013c0170c4a0a9417680f1025204ac07e810105d20d1c1fd82d1056e14ec14c81b301ea078c6a88a4508da055401380bf020505562d2827081eb03c407e80170c4a0fec28d40f1802e0a9467a862507f6078c0f580dd851e02ba062cd9909621bea044cc2d0c4a23c430182f10b16333c6d08647097d020e041857313c201ac471408393b201ac46e403f8fb221dc035883a802f005c1538329007e0b1c189815309ae197c18b81c902f602bc042833d189e1ea432e858b1abe08b4550403f802e0a9c19480c503ce07ac01f8c4702ae094c04184d50b620f2c1bd8dad0ca1020e00b82a7018a07ac19481e7007e311c0ab83ad007e002406281e703d6020c00b82a703c60c6414a8299011100fe00b86c9007e03b411a40a5814a26da06cc0ed01fa0082044c08910d1031661f8016811320144c289ad136e24e420688c0807f2a2400b4027853229144344017807e005c013803f0e1202240aa84a11ba9022601f802709fe34641ad86450896188c19884d7035602240e581910a7a06bc33482811c46163a044cd1b007d009e01f8449004e03d4062803f0662135c67c816101b2058411c82990012271419089dd0406022406e80f1118226cc10e8211044a2dca078c00913ba03c44d989ad033226da06cc0d908160c62013c03f01f20cc40db84190a4e009c55682c681eb03d401f416186620aa4264414d941a15cc50940dd92ea25bc458857301b903d62d28533034209ca078c8e301e2238206ec97512de06644b840d781ae270c2d088d281af167c2ce88c4818b041c01f406187c2101a01fc0610c4600fc3358304807f00fc6f18060814b0a34460403f8a7600fc00489b7007e002446f8869135a0ef4460403f807e26dc0308b67007e035c43480a5053211ec3fe8967135a26944608939130a18e42b981f3051a107468a8207145102962cf88c0807f037406b847b00c202941c68b67101200fc31c814c807f00fc17b892b125a24cc0d48930814b035c0308833071a031423d80f50b3e211c42e80a510c100fe221853307aa1fcc69e82c3007d035e1ef806181ae2b3c03040d988160da206bc0611c1a15e4030862102c203644db846302d2118c46089b30a620a3414c81730f5a159c2b281cd02aa035a0b4c2190f5a05a20b9c8df08c60fdc23d802d11820a342e7836d0e9d05860b9800881eb18e40fb40d982e60182044c0d907ee224c447885110ae221c43f88970a5e0a8c21f86070111018629d806081d319dc2fe8db681b303644a7861b12a1036630e861f140902de20983b680c3018406c81d9016e1864004845510d102de05b80d981d201840b080d905560aa42ff818501c603d20c2c2cf0c9a09642a640d986ee040406c416185560aa42ff8d3d07120612074c16100c102de0f5806105560aa42d2808e80c3061c03080e901c602dc11980f580120fdc4d28939135a267c4b3899301ea26ca1d6c1e308c902de07183ad076a02dc46f8463135a23044db83bd936615cc0cc43b581c60eb415a847b07d226944cf89671326181c6bb8d30875b002405b851f08f6202423780cb018a2a1431c812512b50e6e21d88390b4221d20c3c10101d1018607484a900c20e6c0c341b380c20eb40b682ef0ab903c645688dd11b603c44664199851a16dc2e7874f0ea21d0c39c858312aa24a2074c0e9078e066407482cb05921934324823303d6078c32783bd08d606cc68b8b83076a361c23343bd87ae007423241b3996e06cc0cb83b50ba903a616581d9059203a41de886907e211564db88c1135a259c22a89b2877b1af400440e983320b2c0ec82c90af20ef4074816988be2012074c3bd063600246aa83c301d2147c23780dd101230643198a850ec218e438381690fdd11be06e83e18b3e167445943bd88da21a418d80091aaa0f0c1de836f0e4d0ef628f880901ba10ec1de857110e221f444483e111050ef63198a850ec218e42f5871708ae21520ccc2cb05920ee41de86490c9e13c417784b909760664254813d0a42398c00e8946877b13c417783bc88db05744458887091a21fa235cccf097e12f42808758832f065c2ea446783d6078c1c88465851e182a119c66b0a661b24734823287af176c1eb4463801221a2119cd511c8208ca22fc9931182259c4c289b70c0e0a3431c8402878f19ac1e3440d851a07cc0358a8087e30f3c6aa43bd87e21b2205ec3b7077a103405e40f18b6e14bc07844598ae620a21f4c3e9119a16744714455851a1b3221dc59f0b3a20d21efc3df0cda13d220fc4c51349064626b84ff03210fbe1c283ee807f12644e7864f183e00fa12fc25f00410dae50289f3091a2832116c4d70cbe054c18b836b045a02ba20cc5fb030d0fde31c863712e10fce63e866287e3193c32485af09750fa62d0859f13c10f561bb8d2e84bf021412f435580420f541aa43e5861a123c1ab4271831a0084138858c84f3386413c43d999060fc21e9c497131d0f362ba83f0875b) (q (ReplayFast.packedGroup 6 0x5f60cc883282e72174247885e81f71fe445a89791196100a05cc4d9036e03ec0be80b8805f005c017416f98d61214234416987f600820aec0170375055e1cf82f90861054e320863d0c7604e20a7c4cb131504e6065813882970d146f0413789ba06dc6604131802e098a074c15301d1049629f8d430462008208ec15d05f2144a087c639063a1cd207fcc491a0a10ac63b40f78446350a079c483125503ae1e182230b2503764bd8987080a25e2069c63b0249033e30b847e819b034c09b40bf8b3a338a006c531001902ae26682be80f738e44c24075855e0d7a028c28d0805010e21a805f12ed008e0118173004f008c67d80cf004603d401381650c6e24140ab80430c5202fc6f6807506de09fc0284075836e0e8a021c0231bda008c4828027119203d41e880bf06de239c2578de303220472013c0ab0047008c013804301e6152a021c3850047010c01180cf01ea064431581210a21010e0118027019e311403a85b3066627b4021803b0bee0fec147407581ea008c69e8c450262009c06780bf095e059431b80751cfa01ec09c860f01a901ee06780f5017e008c6228d3d026212bc0b2802700ea01ec044c0790f9501ee73e8d931c321d842658743021e260a03ac16502620ab41968d030f9618346c980ff0ec21d7c0448743183a132c14f897e8047009c0118dd9071216cc212828f0a91008e1b7802701ea02fc6ec88bd004609fc00c851500a312bc1e084b68047376401180f5019e01ec0c8402380ea009c26e8dd902b6033c05f81b709520144312866d07e6008a028c4a9004e06dc03a8dd909ba03741c488bd06de056c06780bf00f6014431987610ece1c5c33c8425051e152432283bb1436008c60a8b7101c6105c6898c7d1c5a0c2c13783490ba605bc55140759bb2033c013832d1a0603dc26e838906de02fc0db84a901d60964147807509ca0f240a580510c661d8438b87a91b82033421e80e3066a116c3be8994829712a40db8dc90a0e13cc0fc805f1b3503761c48dd9004e38bc72085ff0bee037209cc38f0c65037621280dc804714ac1d8836116e22eac55182430045043e4ac88b30b0625fa07bc32d09ba022c0d8814b193a05e203ac1b709ba13ac292404380ea03dc021403b8076043a075c32d055a053c07581191846038207fc75f183a1d843a18c7f053e0c0a073c49b07dd009e14d802681ab218c17c88f881132a1470c8637136901c6221849b01a9009e06780f5017e009c6ec808901ce01c40c8813100a203fc3e288e700f204e207fc13100a2239c19581d3044601e409c87cd077e1ed416f4091812223f2023c62506560d1402381d280e303d46ec80e70262022402888e7019e02fc0c880058c661d843af8743183a01c400240e781ea02240288dd911ce009c06780bf02ca064431b80e703521f1454285991c71039e07a8089017e05a40c74089819e2e140138dd901ea239c06780bf0c0a039c3e28973011204c439a8005091618bc0c94089809e16cc72082930356067c07f808881cf03d425780bf01ea033c0138dd9055a06ac073862f0916061c17c81650fa2216c1348192830f02fc07a80cf004e376415681ab01ce124c245818683271e0439b8192830f0c3c47b4131874a16742cb898081cf0ab447380e7000a18140988d970ec21d7c60e8cf1066a061c40f89b1104e260a073c7cd077e0b7c3b487b501ce1baa08ec605023a1d8431985e51a7506ae7208e20823b1c5c08e418f8322063a0d4c66b06560f8c48f84ad18ad06862cb859d139101c618d8070833f013c087862b0a1a274c0cf86d3190e0972044c6c513d901c631f87cd0ed21f141b283be804f376407a83d1017e022403888c9004e202402880cb02732a1431986370ec223ec38b8801195e0c92013c02700f2033a038c089004e376407a83d1017e04e4404805100e206840c88a84834318dc0b24089804e2e14067407181ea202c17c8088804f376407a83d1019e18140138809034223240d4848b00e207b43ba876f0e76307406580f5017e064a0d4c0bf01ea376401381a1119220241e880048343009c4048dd9019e03d405f8e2f188a39041b781a1140e06441e886330ec21c5c0d48a850bd6115c64941a99146202c6d78a210ff506862ff8e20804f03d40138191019e376403d41938f9605940d083350326195c17c85888343364421681ef09ca157c66d89aa804f376413b88c9095203d41e880cf017e181403d8a070c661d840138a370e69063e473818e83330be444e4191895e123c707418f895e383c3e586e91b5d03ce2fe80f3135d061e09885970b3a386c4ef41858a9a043c4e9417b89820be42eb415782ae0be41cd41738b6629e20abc157114a1684483416986de31120b0c4a701a9055e2ce859f113d055631c88588257113c3118d6b0fe504761d48734807735a40fc803a820707ec6d387a30bce047464540f581ea033a05fcdd9017d033e6ec80088157169453c40a590ba0bdc4964027890e15f426082db031e0e1a00bc01718ca009a042c0a510d1009e00b8625004e0ca41a283e3187e2a240e98de102ae071407e80851ad10226419859b10c9009e0138e0d002e0a94044832f03ce0b1a044c017004e022431284fb1ac602aa062c1eb075902ae0f583fb07590226013801709f6022400b8cf501da3a4431282a50466) (ReplayFast.packedGroup 6 0x2dc0258004816f021c70f84b7133e1e940fb40ab813a0de41c48381010201ec312859d083a1f2c6a581d3133d00de00785b3006e0e147268160813b03544d64091812226da04ccd691c2e0c4203bc0b5025e0804145406b8c92191c2d981e900ee01ac13283f904fa1e62040c267010101ce2fe853500e502262d985470a9e17dc0f48168810f055c15a406b80d616cc0c24081804204641fd8e1705d501ce3158267045e0082037c12300620dcc100406b8b6614dc0f0854c806f17f40b38226806318ac0d8402781b6180a007c037004e003c0188c67006e01bc007803100d61f2c31283c509f6368c04e8439031101ae0be8e390b4201ca018c0371c1e1844025800f095201ac71c808109ba335c0db84af0322132c21f867b0c66038c3af8143027a1c84018810d07d6392423c4081806e01ac007817d0122167c044807387a2012c222819102f63862035c00f095200dc048804b084e0ee40b787ad0f0604dc0c880d509ca19b470e87ca80d3136425280c1044e0df42304037801e01e4007808700d6003c63381b71b6a23043e58085136e18d42cf806f006e01ec70f899309961cd43ba874f02ea01cc31483a303b219f45dc824b185601a41118081082e17442dc86c902c902060db84dd026e070c32483eb02f212cc1ca407389521f2c31a8c670e6a1d3c4db81b709ba01cc27281c31a32149420b86450ba2285c39385330b1e1d1c12c40738c6a1cd43c082e480df003c21384a90f5a136c1c080b680d7003c03c800f00e608dc007827700e618a400787cb0c6a20144608299010a01bc040807b00d612a41d1849503b2288c201406f918226dc2cf808505321f2c31a880507a2069403780818772003a039c00f010218ac24f812106b21434717800f01020484315850d01ce127c3e58299010a26dc07280730a0e04f401981b50215020600787cb0c6a201446080990c8a19bc14c80850102105c28e83b9092a01ec0358a2307ce10542014081918226dc2cf8081015502660078099017e16ac28b40bf8f9618d440288c107a20a6404289b70b3e02fc20b83b900f6324403584cf14461cd4201874f03b203bc2e840bf918226dc2cf80ab810a0a643e58653100a0f441dc807b00d6133c2548529092a1394511826d05f5026600780810866003c04085ab0ba902063e58299010a26dc1dc80739182167c0d28635100a0f44037c08100f601ac2678a230eee100c358816b057a23fa00ac8e31056100c4f0400f802a012c25b817d004e383c30884910c661d8438b800f021201cc05f84af00f6054c6d785a106de04e4393827e801f005401384b7088a12bc262817d0122167c25b8e0f0922012c30886330ec21c5c0378daf06de02ac07f800f1cfa026413f40ff8c72110447680998a66169404c814a8157124402586110c661d8438b860505f215bc08787d10416214a037c17d0122167c25b8e0f0922012c33887cb03463862013c4a101ca0d64013401580de12841ac801505fe24140d5401580de039c70f88c101ca01ec2d080ab09420d640908db5096e02144db841d002a07b43ba86790ba21084077cdd9142d02666c6809881cb0e043d685b10c560484250850d06b21532037c4b71b6a2304055806f05fe042470f899300e601ec2d080bf11fe1ddc38e85ab189a123415c89110c3623644d640bf8c6a18dc3e581ef02c901ce21487ad0702294c1228147177217f42fb828f1c0601ca055c4b7121a131466b899280df23044db8299010a36d425b80ef1c3e264c037807b015623fc20e859f189a12340cc87cb0c4a082c05f8a31145e0fdc1d78726817f12342cf80bf0c86045c1fa84e50da2038c15e81a5049601a41f58660815726dc25b89931182167c6da880511fe3134072843f091a337c43485ed03b602aa037c9931c3e23044db859f010a12dc16887ad00de03fc47f88c11b6a3134246820b0d7a0fdc32181170da20af40dd40ff8702264c46089b70b3e0a6404284b711fe20146da8c4d01ca10fc2468cdf0c6e289c07f816480df23044db859f096e01bc3e540ef91820a64042838519ae129c0b7880500f612540358a23144a03bc201416f894e335c1c285b107160dfc26f87ad054232e40c0816f11220f32037ce1f03a201bc453892512320bf44908913030e0a3427386dd0ae616ec0c78d35087e196c34f85dd186501be3298635033e1ddc3b78723183a01bc50c89fd141608540c984e707da1564722406f8c6a1dd433c806f11ae28142b981ca80df18d439a865309ce063c46e89f306d6076c21f811701ca195403741d19086067c44b8887111e074442141f7831e26da0f7c66b0c4a31bc36486611bf20d1425888f081cf039c24d835883830f2c0e041ed88ea1ccc15685331b29067e191819f11a9075e2cf85730b7635b43df41a39cfa0f4413f85a50345074e273850f1a561e6a0e8c609031d01be39a86430b0e1b4403741cb851a0aca0e0c4511c2a135420884b88377259c12389b2836707f41708e468173285c5ec4037806e02e2037c74f0d8e0a346c585d304961d94037868b038208820aac63502a906c61588e54835f194c62c41a9883e264a0cfc3230576237446d88d711ca238c2dd8d34833318d471e418f8c3616ec0c74193887e1cfc08b418f89ce0bea0c3c91d1b1e244a0a5c6250295060626f83d90301)))) (q (q (ReplayFast.packedGroup 6 0x12d425584ed072219c406c8651009e2ee2033c035074e0ecc026812b003a006c4d680090236377c0f8858d096a12ac2fd8d4d0722054433880d909f23622026c01b0099018e031806700e210741ee895313c6225a038cb870aae2ff2035cb8d163e304c55282d707ba250a034c031074e151400e801b006a046c6ef803b051209cc06c8649032e37f2018c01d003600d439384a10236017c0188db10bfe15b461d8069027a036401d4069875616ac227801d003604cc2ea80e10c8e146425a8d87012a0a0a018c0270061018e0a6888a806300042a08031003a006c03884a1006a00ec3938009142e26b400e801b1a220a2406c8299010a0ca405c8bd7069a298c1ae806280cf21dc2b989e080c727f42b9887e80c3094c0854057983630fc0ac4019803201a416880090351006611d80670b4e015c035823d00320754098806900c20bd40d4405780ce01ac11e823b003201a403383710b860f3c2d38641066e018c2c884e50446015c3738a6c80d30014034406b80ce06a403584c500df0014052406b917208ec00281a90012325429f80c6803303a400c4069820a24b2033c093029e25f2030c8f3098a23da003c2a7000d016627387ed07d9014e04f806680970a3c579404783ce03d2021c337061100fe00283828077001417940378422087c523402f814e0162013c005002b005c179400f81ee30aa006c09701160a72003c35304fa3772002c0050842001a002c007000a0e641ed85371d19001e0028017001a001c3148005054a236400a80d906ce003c6d540158a620a940f18c3f0205003e3148531054a07ec20580ae801b001400b8005054a0b2432682cb03c62a2400385310c5236341bc852d04b20a140d98026800f00146328005001e00bc0f5803f000a005c00a8a070096001c01780370d12003c16281e301c60a9414c806111ce011c2ca86450b4a003424583e50196014c021809905de13bc229817305ce04a4522400d807618cc06987610e2e0032023c005005e078c007800703b207ac01b801500c203b412c828f01b2239c00b8a0700961814071804702ba18d40b980dd022603ec24788b700a21fea029c60502ba18d446487750e82044c1e9848f12ba22dc4cc85831335011e473803b0c66034c3b087171c9e014c023800c80c30014080800e802b001401781eb001e005401fc0ed075900560028007005e00dc34481d9002e0a6404280610b4a285c39980b914662a4c00a803f01061162030c005005e003c0f581e301da023a029c2cd04bd00ee473830d018638644ca400d91ce00ec0068e4f06ad00ee473830d01ae003201bc3810b62003c002802f058a078c00b8007054a0ee406c843701320d0c0e0402f801e03c4002400f800a005c00382a515120b2c164847b03b2078c0f5800f00d200ec63680370c0a012c01788e700a60184035815d022618d407d848f116e1fec028897a80d709e45424053805e05541cd8173150900de0ec80368077001c1dc4037918211d404289851326004630384031009003e0028017001e004415282cb151204f409f80b500020a2a007c005002e0a94164864d0596078c5448077001e17dc0088dfd0a8d004600282a5001e17dc16581e30592193408c82590a8d003e00282a50592193416581eb03c602041bc8d58801b00bc5424007865e079c44c4005801e00142548007036e00342d986291b1a29e4298852d02761132006c007001e00441c4837904ce341c01d4007800a12a4007800d006e001a006c5b30c52363453c85310a5a113408c80cd027d001e0028079001e00340038010801b001400785b300a5001e035807b070a1d142658c51087e0e241bc826706de1f2c04e800f012201bc19580071a0e096404c81191bfa0b9c0718335085e1172003c00f000a314404e806b00f61f2c1b78385012201bc19585bb0b3a1d14265838906f2099c70f86350c3612a42d981b9016602c400681e104b2026408c82e7066a0d046b8829d0f4a0644003400d801a0a1a037c59d0e8a132c21f8e1f0c6a1f14566875b0e3239ec22e406b801e0e04008404783420e8201bcd070b6600dc2a7854703d201ca01bc38906f201bc12c4005801e16cc00286290a62341c01b4005801e16cc0028d07002201d401dc42304b100462d9840f0a9d00360a48264800b0034210800d000a003c17f8d071c41003600284b7001e16cc628810905fe0e4c05f8745023200346d88e2f002218a4706852d05d602dc3e54011800a042405f8745010e314400785b3072604640068db106de36bc38a8c1d003a004468384b7013a020431287cb09ce06bc450833502ca08ac1734005801e341c00785b3000a18a4298803786a229e2002c00f0b66001403a8e20800b024425b800f006e021c01d80bf0156001404484b7012201ec20e809d045608040b2809b1c1500160078037017e001425b8091010e02ac04480470c4a385c331806b086e020205fc4b7023a39cc4cf4005812200dc0438005096d00ee01b8087012212dc007848b015600ec044c5b30a8e14d4044403b801e02fc02387c50c4a122c01b80871c3e024425b85b3045635a41008e1702ca023413d86690cc618dc2cb84e50c921bbc01d8261082e07a41ba8080817f12dc0488037010e122c002c0ab0e4e001205bc335019d00163e58653010e027404881650b2e) (q (ReplayFast.packedGroup 6 0x23044c28d270021006600c802b004e291451f8015001e0bdc0198005053223fc1028a628033291451f800f05ee00cc00288ff000f005c1a68ce5000d005600782f7006623fc0a2800f05ee230400b89bb0b56005453c8dd9187e26b44d9802f12cd005600782f7002e00140f180151bc6376c00c80d915120d3453180310055005601c81e303d6003c17b80150c920a2400cc01d018900560f181eb1182005c4dd863504ee26942d581090c3203144c980191a4e00743038045100a0a245328c431309003e0268015001e001400b80f503b216ac0238605006e002445486190c6a14cc3938d27048a0dbc3f280230079003e00780150c0a013400b8005008e013c01b8009126e00b4454803d0b4a041c3e48273003601bc2c2893309960102027c015009a003c07a81eb008e0014004802d037a349a007c0150c0a013400b800502b600dc00489370c6a000c299804703b222a4193859f00a200f40368503001d01360198005007e23aa024c32f0531003e146800e808b12343b84043802e00fa020c63503ad00f600280f280730014032402d800a00b201bc0051a4900ce0028d7a805f0c7c021402b806e295c1078b7c80470924075819480370de46c64015800a24e2006c0a101462d12001cdb30045000607c801b002a00ac00680c9000200e452a40018036000400a802b001a03245bd804900662edc13580a900062d24423886b0f1e1f4402082d90202333c42e8b31099a05fc017867f0d0a1a1c02d86bb0ce606b414884e908363962019c00d0036000401e8127006500f602a801b00020054015800d01922dec15b8b49007a00b40a08ccf1add00f664f8afb16da08f40bb8446800702a4135812702da2c040018b308073006c000812900670104423400d80360004006817100660114093804101f203b407e803902920a64197818b0b66079c1434039927200240c685a31c56011c62940338002006c006803d0056005407c81a502e21b0c0198a49042e2d8464f81411506333c0af8b2880670824169820f124e29046a98a4d060e28ec6678140801b006c000800d16f608445f6400d826600340268b58801b00cc01c80f901da006c0008129008200ac493821104322d846a98b75060e2ca40ac800d196e077c49c83550011013600d800102520104019803901f21f94027804d0142069c056893114862a8c2138ca0809b00ac00d800102520104493801512760cec19c8033020224b407c850301da1e843cf80e3056e016458d804d0812015a02cc3fd009a2c6a027c12900020164056804f1635016602c8bfe809f00ac00d800102520104493801512760cec19c8033020224b407c850301da1e843cf80e3056e013402780570b82178c2b480598756290a02bc01b000201044968503002a24ec07182b700ae0bf43a6840509ca019407a831500c1015e36e86df0d3e1ae408a80590359013e20083ff0e9a24e201cc00100710136564805b080a1b7417e4045967e083c51e403d96f6083c52a402b8036377461f8a890eda00f4068802b049a0eb414c402b803600040228bb716ee0b4c423801b008a2edc0008b7704ea0b4c54480e3054e0c0415b801502e200ac099812916862be449d8183067e1bb462a8d270d461b7c4968503022a101417e4045808a08345448c3f007a006c3b680d11bba071c01088691afe0022022ca89187e00f400d876d01a237740e3802103b2088c1538001145628b40228d2700122e24393802d03ce08741bd8833049203ca022c869127205c409480408037000400a8ce5069a00ec61f8007003600e60b1802b843a08445bb40258c6a16ec2dc87ff131a26a4303818d03ea049445d805112fd006e00d86c908c5006e00a834d00762a24076823508c5001e1948cdd000d002e13e8dc2800300ac0e6801505e6012c6ee80c9003607146ed8c73000215445db8a5517de02a4012832f03ca2dfc14480091126007444d824f0b7e0b041b18bdb00162f7a012c01500560734179804b1bba032400d8c73176e376c72f808d173620cc1208a9700721eb403f401b802a00ac0e682f3009637740648d7b1a36013c016804d14aa0094655827b0026006c00f81cf09ee0cbc12b8cb718a6015c6b74025804a2e6c0df8bb71c120774022404d85e6346c00a802b039a012c6ee80c9009a382402f81ff011a20cc197825b199201f4167405f8026007c27b832f10650136655827b0176004c00f8297065e13da015c1cd002a0bcc0258ddd009a31cc655827b009e004c00d801f039e085c27b832f04ae32dc14b86af18a6015c05d802a809f0bcc00a8b6d01ea298a026c04d009e017c10c821317a9017e0008b69043a2dc2027ca51043a296a026c21b042e087c5ea8c7316e1012e1a68c75187d010e29785bd0b3608941518042806300c4025854b0a9e17fc32682c70075012e018838906f2012c32684f70075012e1d98389074e00c42a48d9d051d00c60258031006a0eb401d404b80960de4018804c809712840188035051e012c2a386450c96013c1d5803b04a638fc05e84ed090204b4292404f806212841db8397009b094c01d403180620e9c08d8ddf09da046c01883a7076607c4000854107020e142a1854500d2019c0958ddf0bf6013c2c68035009a017c1d885550012285c08d81f10bf60544362806300d5013e08d801d0036) (ReplayFast.packedGroup 4 0x84c5b240078076000400a800518e632ac009801f009213da000c015001e0004108820d05a6001c00582991775002e00a80010422082400782d3000e002c16b820d000a00345228afd025200445dc801715120d32008c0010422083400782d7001a2bf400a820905a6001c0058a45006a07cc17b80051cfe006c4d6400d802a001c14c400b95521d4c5b7827d069d001e007800105a608241088015000e2aa43a9800b16dd001e11e800f00020b5c169820d042200cc0028007049a09445228bbb15fa2a440968129001a2adc014834b1659001e01d800f00020b5c1068211000a005c1978011000e1fc4522812915f900461978017001e00041698211002a0bdc029802b02520b242ff8bf101be396c50b40018002015400c40018076004400a800f05ee001400b8001003a014c1a6819b197a0a9c5448c3f16f2349c5c681d901da03f40808017136e26ec04280251a8a095200ec0170022292c00782f7000a0072000c0170022292c00782f7000a000400ec12915120d345318b7c8003005c0088a4b001e0bdc002805315d60d3419482a7151230fc0e4874901fa03b409a80010042067408f8b8b08e2267a00dc4a111a20e746ce82e28023006400782f7043a086400a803311fe26dc00b8573137626b431a857900ba14ec3d683691326))) (q (ReplayFast.packedGroup 3 0x12c00a80070d9237740f3800c800f003c17b80270016004400a8001011a001401d81cd0096377400382cf1a3603f436481110019004601d8001000a397c59581fe8017001400081cd0076009c0258ddd002a003c17b864d065e002c30085fb00223982005c03b065e19340028001039a009c0258ddd002a003c17b800b040600465b5800d936e26ec531896711822e744d9400b8076001400081cd004e012c6ee800f05ee07141658a6300020714005803b065e009c002804b000e005400782f7010a293a005c03b065e0cc401380050002012c00381cd001e0bdc6178129118208fc16a8a7f000e001400081cd171e) (q (ReplayFast.packedGroup 2 0x1430280090b4a14cc00181d90016003435e8727007a010c1b780370c6a001c0118228800f001c0008832801b001400485331b6e00140048003000e002c0168017000200dc31a81d90c0a00f43648223049220ca005c0050012000c2d2803f03d6189a003c0470075000600782f7004e001400081cd0076) (ReplayFast.packedGroup 0 0x110d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20449 : (runProg 6 (evenMask 217) (s20449,get4 s20449 0) p20449).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 43] [57] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h64 h69 h76 h84 h96 h100 h109 h114 h116 h119 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s20449 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4987 u32 32) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z966 u84 84),Z5797,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1987 7),(R Z7829 u119 119),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2963 121)⟩,⟨⟨(R Z297 u69 69),(R Z5158 u84 84),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u71 Z1169 71),Z6960,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2237,Z3352⟩,⟨⟨(R u76 Z482 76),(R (R Z5351 u32 32) u96 96),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1447,Z7261,Z1447,Z1447⟩,(R u109 Z2443 109),Z3649⟩,⟨⟨(R u7 Z710 7),(R (R Z5604 u32 32) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u114 (R u100 Z1750 100) 114),(R Z7621 u116 116),(R u114 (R u100 Z1750 100) 114),(R u114 (R u100 Z1750 100) 114)⟩,Z2740,Z3882⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z5020,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z993,(R Z5872 u124 124),Z993,Z993⟩,(R Z2055 u36 36),(R u121 Z3055 121)⟩,⟨⟨(R u7 Z336 7),Z5198,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1242 57),(R Z7030 u119 119),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u100 (R u76 Z2277 76) 100),Z3424⟩,⟨⟨(R u76 Z529 76),(R Z5410 u124 124),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u62 Z1510 62),Z7294,(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2501,Z3716⟩,⟨⟨(R u71 Z749 71),(R (R Z5624 u32 32) u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1817,(R Z7671 u116 116),Z1817,Z1817⟩,(R u62 Z2792 62),(R (R Z4319 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5075 u32 32) u84 84) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1079,Z6802,Z1079,Z1079⟩,(R u57 Z2099 57),(R u62 Z3193 62)⟩,⟨⟨(R u71 Z369 71),(R (R (R Z5245 u32 32) u96 96) u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1319,Z7163,Z1319,Z1319⟩,(R (R u109 Z2347 109) u125 125),Z3501⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z5461,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨Z1590,Z7439,Z1590,Z1590⟩,(R u121 Z2551 121),Z3801⟩,⟨⟨(R u1 Z823 1),Z5713,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R u100 Z1870 100) u116 116),Z7714,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,Z2842,Z4586⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5120 u32 32) u84 84) u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1126,Z6902,Z1126,Z1126⟩,(R Z2183 u122 122),(R (R Z3258 u119 119) u125 125)⟩,⟨⟨Z436,(R Z5308 u124 124),Z436,Z436⟩,⟨Z1384,(R Z7200 u116 116),Z1384,Z1384⟩,(R u126 Z2393 126),Z3585⟩,⟨⟨Z657,(R (R Z5516 u32 32) u96 96),Z657,Z657⟩,⟨(R u65 Z1695 65),Z7497,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2655,Z3859⟩,⟨⟨(R u114 Z897 114),(R Z5750 u124 124),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1945,(R Z7780 u116 116),Z1945,Z1945⟩,(R u57 Z2933 57),Z4942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5002,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u28 Z972 28),Z5811,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u7 Z1996 7),Z7837,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u71 Z319 71),(R Z5173 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1189,Z6983,Z1189,Z1189⟩,Z2241,Z3373⟩,⟨⟨Z486,Z5373,Z486,Z486⟩,⟨Z1469,Z7274,Z1469,Z1469⟩,Z2459,Z3675⟩,⟨⟨(R u7 Z719 7),(R (R Z5608 u32 32) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u114 (R u100 Z1754 100) 114),(R Z7628 u116 116),(R u114 (R u100 Z1754 100) 114),(R u114 (R u100 Z1754 100) 114)⟩,Z2745,(R (R Z4070 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5049 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1051,Z6405,Z1051,Z1051⟩,(R u100 Z2068 100),(R u121 Z3059 121)⟩,⟨⟨(R u7 Z340 7),(R (R Z5209 u32 32) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1270 121),Z7055,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u100 (R u76 Z2286 76) 100),Z3430⟩,⟨⟨(R u76 Z574 76),(R Z5429 u124 124),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u126 Z1533 126),Z7328,(R u126 Z1533 126),(R u126 Z1533 126)⟩,Z2505,Z3753⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R (R Z5643 u32 32) u96 96),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R u100 Z1849 100),Z7678,(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R u126 Z2807 126),(R (R Z4450 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5091 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1101,Z6814,Z1101,Z1101⟩,(R u121 Z2119 121),(R u126 Z3203 126)⟩,⟨⟨(R u1 Z389 1),Z5264,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1337 u92 92) u122 122),(R Z7171 u119 119),(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,(R u62 Z2364 62),Z3522⟩,⟨⟨(R Z621 u45 45),Z5470,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1598,Z7457,Z1598,Z1598⟩,(R (R (R u114 Z2608 114) u116 116) u122 122),Z3823⟩,⟨⟨(R u65 Z845 65),Z5721,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u109 Z1899 109),(R Z7721 u116 116),(R u109 Z1899 109),(R u109 Z1899 109)⟩,Z2888,Z4698⟩⟩,⟨⟨⟨Z247,(R (R (R (R Z5125 u32 32) u84 84) u96 96) u124 124),Z247,Z247⟩,⟨(R u7 Z1132 7),(R Z6915 u116 116),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2188 u122 122),(R (R Z3263 u119 119) u125 125)⟩,⟨⟨(R Z464 u12 12),Z5318,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R Z1389 u92 92),Z7223,(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2409,Z3594⟩,⟨⟨Z677,(R (R Z5520 u32 32) u96 96),Z677,Z677⟩,⟨(R u65 Z1703 65),Z7518,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2662 u116 116) u119 119),Z3863⟩,⟨⟨(R u114 Z909 114),Z5769,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1951,(R Z7785 u116 116),Z1951,Z1951⟩,(R u57 Z2940 57),Z4956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5009,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u28 Z979 28),Z5849,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u71 Z2012 71),(R Z7845 u119 119),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z327 71),(R Z5187 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1207 u32 32),(R Z6990 u116 116),(R Z1207 u32 32),(R Z1207 u32 32)⟩,Z2248,Z3382⟩,⟨⟨(R Z515 u12 12),Z5379,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1495 u125 125),Z7279,(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R Z2477 u64 64),Z3691⟩,⟨⟨(R u71 Z733 71),(R (R Z5614 u32 32) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1787 u36 36),Z7639,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R (R Z2769 u119 119) u125 125),(R (R Z4261 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5059 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1067,Z6519,Z1067,Z1067⟩,Z2072,(R u28 Z3091 28)⟩,⟨⟨(R u71 Z361 71),(R Z5233 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1277 121),(R Z7116 u116 116),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u109 Z2332 109),Z3456⟩,⟨⟨(R u76 Z581 76),(R (R Z5436 u32 32) u96 96),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u126 Z1545 126),Z7366,(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u121 (R u114 Z2535 114) 121),Z3759⟩,⟨⟨Z788,(R (R Z5647 u32 32) u96 96),Z788,Z788⟩,⟨(R u100 Z1857 100),Z7697,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u126 (R u114 Z2815 114) 126),(R (R Z4459 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5100 u84 84) u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1108,Z6835,Z1108,Z1108⟩,(R u121 (R u109 Z2126 109) 121),(R u126 (R (R Z3210 u122 122) u125 125) 126)⟩,⟨⟨(R u65 Z418 65),Z5273,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1341,(R Z7186 u116 116),Z1341,Z1341⟩,(R u126 (R u109 Z2377 109) 126),Z3534⟩,⟨⟨(R u109 Z632 109),(R Z5501 u124 124),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R Z1603 u96 96),Z7474,(R Z1603 u96 96),(R Z1603 u96 96)⟩,Z2613,Z3828⟩,⟨⟨(R u65 Z853 65),Z5735,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u109 Z1908 109),(R Z7725 u116 116),(R u109 Z1908 109),(R u109 Z1908 109)⟩,(R Z2902 u64 64),(R (R (R Z4908 u32 32) u84 84) u96 96)⟩⟩,⟨⟨⟨Z288,(R Z5143 u84 84),Z288,Z288⟩,⟨(R u7 Z1141 7),Z6921,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2196,(R (R Z3315 u96 96) u124 124)⟩,⟨⟨Z472,(R (R Z5341 u32 32) u96 96),Z472,Z472⟩,⟨Z1393,(R Z7236 u116 116),Z1393,Z1393⟩,(R u109 Z2430 109),Z3611⟩,⟨⟨Z689,(R Z5582 u124 124),Z689,Z689⟩,⟨(R (R Z1735 u36 36) u50 50),(R Z7562 u116 116),(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,Z2671,Z3874⟩,⟨⟨Z921,Z5780,Z921,Z921⟩,⟨Z1971,(R (R Z7796 u116 116) u119 119),Z1971,Z1971⟩,(R u57 Z2946 57),Z4975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5016,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u28 Z985 28),(R Z5866 u124 124),(R u28 Z985 28),(R u28 Z985 28)⟩,Z2033,(R u57 Z3031 57)⟩,⟨⟨(R u71 Z331 71),(R Z5191 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1230 u84 84) u96 96),(R Z7020 u116 116),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,(R u100 Z2270 100),Z3390⟩,⟨⟨(R u76 Z522 76),(R Z5388 u124 124),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1499 u125 125),(R Z7286 u119 119),(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2490,Z3710⟩,⟨⟨(R u71 Z742 71),(R (R Z5620 u32 32) u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1794 100),Z7655,(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R u62 Z2780 62),Z4302⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5070 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1074 u69 69),Z6727,(R Z1074 u69 69),(R Z1074 u69 69)⟩,Z2076,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u71 Z365 71),(R (R Z5240 u32 32) u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u28 Z1291 28),Z7140,(R u28 Z1291 28),(R u28 Z1291 28)⟩,(R (R u109 Z2342 109) u125 125),Z3471⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R (R (R Z5441 u32 32) u96 96) u124 124),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨Z1568,(R Z7390 u116 116),Z1568,Z1568⟩,(R u121 Z2544 121),Z3787⟩,⟨⟨(R u76 Z802 76),(R (R Z5651 u32 32) u96 96),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u100 Z1866 100),Z7702,(R u100 Z1866 100),(R u100 Z1866 100)⟩,Z2827,Z4554⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z5114 u84 84),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1119,Z6874,Z1119,Z1119⟩,Z2159,(R Z3234 u64 64)⟩,⟨⟨(R u65 Z427 65),Z5294,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1350 28),Z7193,(R u28 Z1350 28),(R u28 Z1350 28)⟩,(R u126 Z2386 126),Z3570⟩,⟨⟨(R Z646 u69 69),(R (R Z5510 u32 32) u96 96),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u1 Z1672 1),(R Z7484 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2625,Z3839⟩,⟨⟨Z864,(R Z5745 u124 124),Z864,Z864⟩,⟨Z1924,(R (R Z7732 u116 116) u119 119),Z1924,Z1924⟩,(R (R Z2927 u116 116) u119 119),(R (R Z4919 u84 84) u124 124)⟩⟩,⟨⟨⟨Z293,(R Z5148 u84 84),Z293,Z293⟩,⟨(R u71 Z1158 71),Z6939,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2212,Z3335⟩,⟨⟨(R u76 Z478 76),(R (R Z5347 u32 32) u96 96),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u28 Z1409 28),Z7244,(R u28 Z1409 28),(R u28 Z1409 28)⟩,Z2435,Z3635⟩,⟨⟨Z702,(R (R Z5598 u32 32) u96 96),Z702,Z702⟩,⟨(R u114 (R u100 Z1741 100) 114),(R Z7586 u116 116),(R u114 (R u100 Z1741 100) 114),(R u114 (R u100 Z1741 100) 114)⟩,(R (R Z2687 u36 36) u50 50),Z3878⟩,⟨⟨Z954,(R Z5784 u124 124),Z954,Z954⟩,⟨Z1976,(R Z7822 u119 119),Z1976,Z1976⟩,(R u121 Z2956 121),(R (R Z4981 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4988 u32 32) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z967 u84 84),Z5799,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1990 7),(R (R Z7832 u116 116) u119 119),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R Z298 u69 69),(R Z5160 u84 84),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u71 Z1172 71),Z6967,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2238,Z3353⟩,⟨⟨Z483,Z5363,Z483,Z483⟩,⟨Z1449,(R Z7263 u116 116),Z1449,Z1449⟩,Z2452,Z3651⟩,⟨⟨(R u7 Z713 7),(R (R Z5605 u32 32) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1751 100),(R Z7622 u119 119),(R u100 Z1751 100),(R u100 Z1751 100)⟩,Z2741,Z3883⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5037,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1023,Z6057,Z1023,Z1023⟩,(R u100 Z2061 100),(R u121 Z3056 121)⟩,⟨⟨(R u7 Z337 7),Z5204,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1248 57),(R Z7032 u116 116),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u100 Z2279 100),Z3425⟩,⟨⟨Z535,Z5414,Z535,Z535⟩,⟨(R u62 Z1518 62),Z7298,(R u62 Z1518 62),(R u62 Z1518 62)⟩,Z2502,Z3722⟩,⟨⟨(R u71 Z751 71),(R (R Z5634 u32 32) u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1845 100),Z7673,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u126 Z2800 126),(R (R Z4430 u32 32) u96 96)⟩⟩,⟨⟨⟨Z87,(R (R Z5086 u84 84) u124 124),Z87,Z87⟩,⟨Z1082,(R Z6804 u116 116),Z1082,Z1082⟩,(R u121 Z2112 121),(R (R u62 Z3194 62) u64 64)⟩,⟨⟨(R u71 Z370 71),(R (R Z5246 u32 32) u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1322,(R Z7165 u116 116),Z1322,Z1322⟩,Z2348,Z3503⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R Z5462 u124 124),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨Z1591,Z7440,Z1591,Z1591⟩,(R u114 Z2596 114),Z3803⟩,⟨⟨(R u1 Z828 1),Z5714,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1871,(R Z7716 u116 116),Z1871,Z1871⟩,Z2848,Z4594⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5122 u32 32) u84 84) u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1127,Z6903,Z1127,Z1127⟩,(R Z2185 u122 122),(R (R Z3259 u119 119) u125 125)⟩,⟨⟨Z440,(R Z5310 u124 124),Z440,Z440⟩,⟨Z1385,(R Z7201 u119 119),Z1385,Z1385⟩,(R u126 Z2394 126),Z3586⟩,⟨⟨Z663,(R (R Z5517 u32 32) u96 96),Z663,Z663⟩,⟨(R u65 Z1698 65),(R Z7499 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2659,Z3860⟩,⟨⟨(R u114 Z899 114),(R Z5752 u124 124),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1948,(R Z7781 u119 119),Z1948,Z1948⟩,(R u57 Z2935 57),Z4945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5005,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z973,(R Z5814 u124 124),Z973,Z973⟩,⟨(R u7 Z1997 7),(R Z7839 u119 119),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3018⟩,⟨⟨(R u71 Z320 71),(R (R Z5176 u84 84) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1194,Z6985,Z1194,Z1194⟩,Z2242,Z3375⟩,⟨⟨Z491,Z5375,Z491,Z491⟩,⟨Z1472,(R Z7276 u116 116),Z1472,Z1472⟩,Z2463,Z3677⟩,⟨⟨(R u7 Z722 7),(R (R Z5610 u32 32) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u114 Z1755 114),(R Z7630 u116 116),(R u114 Z1755 114),(R u114 Z1755 114)⟩,Z2764,Z4110⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5054 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1053,Z6433,Z1053,Z1053⟩,(R u100 Z2069 100),(R u121 Z3060 121)⟩,⟨⟨(R u7 Z342 7),Z5211,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1271 121),Z7061,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u109 Z2323 109),Z3441⟩,⟨⟨(R u76 Z576 76),(R (R Z5432 u32 32) u96 96),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u126 Z1535 126),(R Z7341 u116 116),(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2506,Z3754⟩,⟨⟨(R Z780 u12 12),(R (R Z5644 u32 32) u96 96),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u100 Z1851 100),(R Z7683 u116 116),(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u126 (R u114 Z2809 114) 126),(R (R Z4451 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5092 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1102,(R Z6816 u116 116),Z1102,Z1102⟩,(R u121 (R u109 Z2121 109) 121),(R u126 Z3207 126)⟩,⟨⟨(R u1 Z392 1),Z5265,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1338 u92 92) u122 122),(R (R Z7172 u116 116) u119 119),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,(R u62 Z2365 62),Z3524⟩,⟨⟨Z628,Z5476,Z628,Z628⟩,⟨(R Z1600 u96 96),(R Z7459 u116 116),(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R (R (R u114 Z2610 114) u116 116) u122 122),Z3824⟩,⟨⟨(R u65 Z847 65),Z5722,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u109 Z1902 109),(R Z7722 u119 119),(R u109 Z1902 109),(R u109 Z1902 109)⟩,Z2897,Z4706⟩⟩,⟨⟨⟨Z267,(R (R (R Z5126 u32 32) u84 84) u96 96),Z267,Z267⟩,⟨(R u7 Z1135 7),(R Z6916 u119 119),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2189,(R u126 Z3292 126)⟩,⟨⟨(R u76 Z467 76),(R Z5325 u124 124),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1390 u92 92),(R Z7225 u116 116),(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R Z2423 u45 45),Z3595⟩,⟨⟨Z678,Z5548,Z678,Z678⟩,⟨(R u65 Z1704 65),(R Z7520 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2663 u116 116),Z3866⟩,⟨⟨(R u114 Z910 114),Z5771,(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1954,(R Z7789 u116 116),Z1954,Z1954⟩,(R u57 Z2943 57),Z4959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5010 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u28 Z981 28),(R Z5850 u124 124),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u71 Z2016 71),(R (R Z7848 u116 116) u119 119),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z328 71),(R (R Z5188 u84 84) u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1212,(R Z6991 u119 119),Z1212,Z1212⟩,Z2254,Z3385⟩,⟨⟨(R Z517 u12 12),(R Z5380 u124 124),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R Z1496 u125 125),(R Z7281 u116 116),(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R Z2478 u64 64),Z3696⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5615 u32 32) u96 96) u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1788 u36 36),(R Z7641 u116 116),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R Z2770 u125 125),(R (R Z4262 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5060 u32 32) u84 84) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1070 u69 69),(R Z6529 u119 119),(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u100 Z2073 100),(R Z3092 u64 64)⟩,⟨⟨(R u71 Z362 71),(R (R Z5236 u32 32) u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1279 121),Z7119,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u109 Z2334 109),Z3458⟩,⟨⟨(R u76 Z583 76),(R (R Z5438 u32 32) u96 96),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u126 Z1546 126),(R Z7368 u116 116),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u121 (R u114 Z2538 114) 121),Z3762⟩,⟨⟨(R u76 Z791 76),(R (R (R Z5648 u32 32) u96 96) u124 124),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u100 Z1859 100),Z7698,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u126 (R u114 Z2816 114) 126),(R (R (R Z4462 u32 32) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5102 u32 32) u84 84) u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1114,(R Z6837 u116 116),Z1114,Z1114⟩,(R u121 (R u109 Z2128 109) 121),Z3211⟩,⟨⟨(R u65 Z421 65),Z5274,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 Z1346 28),(R Z7187 u119 119),(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R u126 (R u109 Z2380 109) 126),Z3546⟩,⟨⟨(R u109 Z635 109),(R Z5506 u124 124),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R Z1604 u96 96),Z7475,(R Z1604 u96 96),(R Z1604 u96 96)⟩,Z2619,Z3829⟩,⟨⟨(R u65 Z854 65),(R Z5736 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u109 Z1911 109),(R Z7726 u119 119),(R u109 Z1911 109),(R u109 Z1911 109)⟩,(R Z2904 u64 64),(R Z4910 u84 84)⟩⟩,⟨⟨⟨Z289,(R Z5144 u84 84),Z289,Z289⟩,⟨(R u7 Z1143 7),Z6925,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2198,Z3326⟩,⟨⟨Z473,(R (R Z5342 u32 32) u96 96),Z473,Z473⟩,⟨(R u28 Z1396 28),Z7239,(R u28 Z1396 28),(R u28 Z1396 28)⟩,Z2432,Z3613⟩,⟨⟨Z699,Z5583,Z699,Z699⟩,⟨(R (R Z1736 u36 36) u50 50),Z7567,(R (R Z1736 u36 36) u50 50),(R (R Z1736 u36 36) u50 50)⟩,Z2673,Z3875⟩,⟨⟨Z926,(R Z5781 u124 124),Z926,Z926⟩,⟨Z1972,(R (R Z7817 u116 116) u119 119),Z1972,Z1972⟩,(R u57 Z2947 57),Z4976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5017,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u28 Z987 28),(R Z5868 u124 124),(R u28 Z987 28),(R u28 Z987 28)⟩,Z2038,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z332 71),(R (R Z5192 u84 84) u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1231 u84 84),Z7022,(R Z1231 u84 84),(R Z1231 u84 84)⟩,(R u76 Z2272 76),Z3413⟩,⟨⟨(R u76 Z523 76),Z5398,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1500,(R Z7288 u116 116),Z1500,Z1500⟩,Z2495,Z3712⟩,⟨⟨(R u71 Z745 71),(R (R Z5621 u32 32) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1797 100),Z7656,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u62 Z2781 62),(R Z4306 u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5071 u84 84) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1075 u69 69),Z6775,(R Z1075 u69 69),(R Z1075 u69 69)⟩,Z2080,(R u62 Z3182 62)⟩,⟨⟨(R u71 Z366 71),(R (R Z5242 u32 32) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u28 Z1300 28),(R Z7143 u116 116),(R u28 Z1300 28),(R u28 Z1300 28)⟩,(R (R u109 Z2344 109) u125 125),Z3472⟩,⟨⟨(R u76 Z594 76),(R (R Z5442 u32 32) u96 96),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1569,(R Z7393 u116 116),Z1569,Z1569⟩,(R u121 Z2547 121),Z3789⟩,⟨⟨(R Z808 u96 96),(R (R (R Z5652 u32 32) u96 96) u124 124),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z7703 u116 116),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,Z2830,Z4562⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R (R (R Z5116 u32 32) u84 84) u96 96),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1123,(R Z6879 u116 116),Z1123,Z1123⟩,Z2160,(R Z3235 u64 64)⟩,⟨⟨(R u65 Z428 65),(R Z5296 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1367,Z7194,Z1367,Z1367⟩,(R u126 Z2388 126),Z3575⟩,⟨⟨Z652,(R (R Z5511 u32 32) u96 96),Z652,Z652⟩,⟨(R u1 Z1677 1),(R Z7485 u119 119),(R u1 Z1677 1),(R u1 Z1677 1)⟩,Z2632,Z3840⟩,⟨⟨Z875,Z5747,Z875,Z875⟩,⟨Z1926,Z7772,Z1926,Z1926⟩,(R Z2928 u119 119),(R (R Z4924 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z5150 u84 84),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u71 Z1161 71),Z6942,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2222,Z3337⟩,⟨⟨(R u76 Z479 76),(R (R Z5348 u32 32) u96 96),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R u28 (R Z1415 u12 12) 28) u32 32),Z7245,(R (R u28 (R Z1415 u12 12) 28) u32 32),(R (R u28 (R Z1415 u12 12) 28) u32 32)⟩,Z2437,Z3642⟩,⟨⟨Z703,(R (R Z5599 u32 32) u96 96),Z703,Z703⟩,⟨(R u114 Z1744 114),Z7601,(R u114 Z1744 114),(R u114 Z1744 114)⟩,(R (R Z2689 u36 36) u50 50),Z3879⟩,⟨⟨Z958,Z5785,Z958,Z958⟩,⟨(R u7 Z1981 7),(R Z7825 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2957 121),(R (R Z4982 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4989 u32 32) u96 96) u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z968 u84 84),(R Z5809 u124 124),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1992 7),Z7833,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u7 Z304 7),(R Z5162 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1182,(R Z6970 u119 119),Z1182,Z1182⟩,Z2239,Z3355⟩,⟨⟨Z484,Z5369,Z484,Z484⟩,⟨Z1458,Z7268,Z1458,Z1458⟩,Z2454,Z3663⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5606 u32 32) u96 96) u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u114 (R u100 Z1752 100) 114),Z7623,(R u114 (R u100 Z1752 100) 114),(R u114 (R u100 Z1752 100) 114)⟩,Z2743,Z3884⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5039,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1032,Z6059,Z1032,Z1032⟩,(R u100 Z2062 100),(R u121 Z3057 121)⟩,⟨⟨(R u7 Z338 7),Z5205,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1265 121),(R (R Z7036 u116 116) u119 119),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u76 Z2281 76),Z3427⟩,⟨⟨Z545,(R Z5415 u124 124),Z545,Z545⟩,⟨(R u62 Z1519 62),Z7300,(R u62 Z1519 62),(R u62 Z1519 62)⟩,Z2503,Z3732⟩,⟨⟨Z758,(R (R (R Z5636 u32 32) u96 96) u124 124),Z758,Z758⟩,⟨(R u100 Z1846 100),Z7674,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u126 (R u114 Z2803 114) 126),(R (R Z4434 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5088 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1088,Z6807,Z1088,Z1088⟩,(R u121 (R u109 Z2115 109) 121),(R u126 Z3201 126)⟩,⟨⟨Z386,Z5258,Z386,Z386⟩,⟨Z1331,(R Z7166 u119 119),Z1331,Z1331⟩,(R u62 Z2360 62),Z3505⟩,⟨⟨Z599,Z5466,Z599,Z599⟩,⟨Z1592,(R Z7442 u116 116),Z1592,Z1592⟩,(R u114 Z2605 114),Z3805⟩,⟨⟨(R u65 Z840 65),(R Z5715 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1893 u45 45),(R Z7717 u119 119),(R Z1893 u45 45),(R Z1893 u45 45)⟩,Z2884,Z4610⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5123 u32 32) u84 84) u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1128,Z6905,Z1128,Z1128⟩,(R Z2186 u122 122),(R Z3260 u125 125)⟩,⟨⟨Z459,(R Z5312 u124 124),Z459,Z459⟩,⟨Z1387,Z7203,Z1387,Z1387⟩,Z2401,Z3589⟩,⟨⟨Z664,(R (R Z5518 u32 32) u96 96),Z664,Z664⟩,⟨(R u65 Z1700 65),Z7503,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R Z2660 u116 116) u119 119),Z3861⟩,⟨⟨Z907,Z5756,Z907,Z907⟩,⟨Z1949,Z7782,Z1949,Z1949⟩,(R u57 Z2938 57),(R (R Z4953 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5007,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u28 Z975 28),(R Z5845 u124 124),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u71 Z2007 71),(R (R Z7842 u116 116) u119 119),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u71 Z321 71),(R Z5184 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1195,Z6986,Z1195,Z1195⟩,Z2243,Z3376⟩,⟨⟨Z493,Z5377,Z493,Z493⟩,⟨Z1485,(R Z7277 u119 119),Z1485,Z1485⟩,Z2472,Z3689⟩,⟨⟨(R u7 Z723 7),(R (R Z5612 u32 32) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u114 Z1757 114),(R (R Z7632 u116 116) u119 119),(R u114 Z1757 114),(R u114 Z1757 114)⟩,(R (R Z2766 u119 119) u125 125),(R (R (R Z4138 u32 32) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5057 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1054,Z6435,Z1054,Z1054⟩,Z2070,(R u28 Z3080 28)⟩,⟨⟨(R u7 Z343 7),(R Z5220 u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1274 121),Z7069,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u109 Z2325 109),Z3443⟩,⟨⟨(R u76 Z577 76),(R (R Z5433 u32 32) u96 96),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u126 Z1536 126),(R Z7351 u116 116),(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2507,Z3755⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R (R (R Z5645 u32 32) u96 96) u124 124),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R u100 Z1853 100),(R Z7684 u119 119),(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u126 Z2812 126),(R (R Z4454 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5095 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1103,Z6825,Z1103,Z1103⟩,(R u121 Z2123 121),(R u126 Z3208 126)⟩,⟨⟨(R u1 Z398 1),(R Z5266 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1339 u122 122),Z7173,(R Z1339 u122 122),(R Z1339 u122 122)⟩,(R u62 Z2367 62),Z3527⟩,⟨⟨(R u109 Z629 109),Z5478,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R Z1601 u96 96),Z7470,(R Z1601 u96 96),(R Z1601 u96 96)⟩,(R (R u114 Z2611 114) u122 122),Z3826⟩,⟨⟨(R u65 Z849 65),Z5733,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1903,Z7723,Z1903,Z1903⟩,(R Z2899 u64 64),Z4726⟩⟩,⟨⟨⟨Z268,(R Z5138 u84 84),Z268,Z268⟩,⟨(R u7 Z1137 7),Z6919,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2190,(R u126 Z3293 126)⟩,⟨⟨(R u76 Z469 76),(R (R Z5327 u32 32) u96 96),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R Z1391 u92 92),Z7227,(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R u109 Z2428 109),Z3609⟩,⟨⟨Z679,Z5550,Z679,Z679⟩,⟨Z1706,Z7535,Z1706,Z1706⟩,(R (R Z2664 u116 116) u119 119),Z3868⟩,⟨⟨(R Z911 u84 84),(R Z5772 u124 124),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1957,(R Z7792 u116 116),Z1957,Z1957⟩,(R u57 Z2944 57),Z4963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5011,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z982,Z5863,Z982,Z982⟩,⟨(R u71 Z2018 71),(R (R Z7851 u116 116) u119 119),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u71 Z329 71),(R Z5189 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1224,Z7004,Z1224,Z1224⟩,(R (R Z2267 u12 12) u36 36),Z3386⟩,⟨⟨(R Z518 u12 12),Z5381,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1497 u125 125),(R Z7282 u119 119),(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R Z2480 u64 64),Z3707⟩,⟨⟨(R u71 Z739 71),(R (R Z5616 u32 32) u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1790 u36 36),(R Z7642 u119 119),(R Z1790 u36 36),(R Z1790 u36 36)⟩,Z2772,(R (R Z4263 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5062 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1072 u69 69),Z6581,(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R u100 Z2074 100),(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u71 Z363 71),(R (R Z5237 u32 32) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1280 121),Z7123,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u109 Z2336 109),Z3469⟩,⟨⟨(R u76 Z587 76),(R (R Z5439 u32 32) u96 96),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1553,(R Z7381 u116 116),Z1553,Z1553⟩,(R u121 (R u114 Z2541 114) 121),Z3763⟩,⟨⟨(R u76 Z795 76),(R (R Z5649 u32 32) u96 96),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u100 Z1862 100),Z7700,(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R u126 Z2818 126),(R (R Z4466 u32 32) u96 96)⟩⟩,⟨⟨⟨Z141,(R Z5105 u84 84),Z141,Z141⟩,⟨Z1115,Z6852,Z1115,Z1115⟩,Z2151,(R Z3232 u64 64)⟩,⟨⟨(R u65 Z422 65),(R Z5275 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1347 28),Z7190,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R u126 (R u109 Z2382 109) 126),Z3550⟩,⟨⟨(R u109 Z641 109),Z5507,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1659,(R Z7481 u116 116),Z1659,Z1659⟩,Z2620,Z3830⟩,⟨⟨(R u65 Z856 65),Z5743,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u109 Z1914 109),(R Z7728 u116 116),(R u109 Z1914 109),(R u109 Z1914 109)⟩,(R (R Z2925 u116 116) u119 119),(R Z4911 u84 84)⟩⟩,⟨⟨⟨Z290,(R Z5145 u84 84),Z290,Z290⟩,⟨(R u7 Z1146 7),(R Z6930 u116 116),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2207,Z3328⟩,⟨⟨Z476,(R (R Z5343 u32 32) u96 96),Z476,Z476⟩,⟨(R u28 Z1398 28),Z7241,(R u28 Z1398 28),(R u28 Z1398 28)⟩,Z2433,Z3620⟩,⟨⟨Z700,(R Z5584 u124 124),Z700,Z700⟩,⟨(R u100 Z1739 100),Z7574,(R u100 Z1739 100),(R u100 Z1739 100)⟩,Z2675,Z3876⟩,⟨⟨Z938,Z5782,Z938,Z938⟩,⟨Z1973,Z7819,Z1973,Z1973⟩,(R u57 Z2948 57),Z4978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5018,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u28 Z988 28),(R Z5869 u124 124),(R u28 Z988 28),(R u28 Z988 28)⟩,Z2044,(R u57 Z3033 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z5195 u32 32) u96 96),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R Z1233 u84 84) u96 96),Z7027,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,(R u100 Z2273 100),Z3415⟩,⟨⟨(R u76 Z525 76),(R Z5401 u124 124),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u62 Z1507 62),(R Z7289 u119 119),(R u62 Z1507 62),(R u62 Z1507 62)⟩,Z2497,Z3713⟩,⟨⟨(R u71 Z746 71),(R (R Z5622 u32 32) u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1799 100),(R Z7659 u119 119),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u62 Z2786 62),Z4310⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5072 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1076,Z6789,Z1076,Z1076⟩,Z2083,(R u62 Z3191 62)⟩,⟨⟨(R u71 Z367 71),(R (R Z5243 u32 32) u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u28 Z1302 28),Z7153,(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R (R u109 Z2345 109) u125 125),Z3489⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z5454,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨Z1572,(R (R Z7397 u116 116) u119 119),Z1572,Z1572⟩,(R u121 Z2548 121),Z3795⟩,⟨⟨(R u1 Z814 1),Z5710,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u100 Z1868 100) u116 116),(R Z7704 u119 119),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,Z2836,Z4574⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),(R (R (R Z5117 u32 32) u84 84) u96 96),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1124,Z6888,Z1124,Z1124⟩,Z2161,Z3247⟩,⟨⟨(R u65 Z430 65),(R Z5305 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1378,Z7195,Z1378,Z1378⟩,(R u126 Z2390 126),Z3581⟩,⟨⟨Z653,(R (R Z5512 u32 32) u96 96),Z653,Z653⟩,⟨(R u65 Z1692 65),(R (R Z7488 u116 116) u119 119),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2634,Z3854⟩,⟨⟨Z885,(R Z5748 u124 124),Z885,Z885⟩,⟨Z1928,Z7776,Z1928,Z1928⟩,(R (R Z2929 u116 116) u119 119),(R (R Z4939 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z5152 u84 84),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u71 Z1163 71),(R Z6944 u116 116),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2233,Z3341⟩,⟨⟨(R u76 Z480 76),(R (R Z5349 u32 32) u96 96),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R (R u28 (R Z1417 u12 12) 28) u32 32),(R Z7246 u116 116),(R (R u28 (R Z1417 u12 12) 28) u32 32),(R (R u28 (R Z1417 u12 12) 28) u32 32)⟩,(R u109 Z2438 109),Z3645⟩,⟨⟨Z704,(R (R Z5601 u32 32) u96 96),Z704,Z704⟩,⟨(R u114 Z1746 114),(R Z7603 u116 116),(R u114 Z1746 114),(R u114 Z1746 114)⟩,Z2719,Z3880⟩,⟨⟨Z961,(R Z5786 u124 124),Z961,Z961⟩,⟨(R u7 Z1984 7),(R Z7826 u119 119),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2961 121),(R (R Z4984 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4990 u32 32) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z969,Z5810,Z969,Z969⟩,⟨(R u7 Z1995 7),(R Z7835 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u7 Z317 7),(R (R Z5163 u84 84) u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1186,Z6971,Z1186,Z1186⟩,Z2240,Z3357⟩,⟨⟨Z485,Z5370,Z485,Z485⟩,⟨Z1461,(R Z7270 u116 116),Z1461,Z1461⟩,Z2455,Z3672⟩,⟨⟨(R u7 Z716 7),(R (R Z5607 u32 32) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1753 100),(R Z7626 u119 119),(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2744,Z3885⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5040 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1044,Z6127,Z1044,Z1044⟩,(R u100 Z2067 100),(R u121 Z3058 121)⟩,⟨⟨(R u7 Z339 7),(R Z5206 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1268 121),Z7048,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u100 (R u76 Z2283 76) 100),Z3428⟩,⟨⟨(R u76 Z573 76),(R (R Z5418 u32 32) u96 96),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u62 Z1520 62),(R Z7305 u116 116),(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2504,Z3752⟩,⟨⟨Z773,(R (R Z5637 u32 32) u96 96),Z773,Z773⟩,⟨(R u100 Z1848 100),(R Z7676 u116 116),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u126 Z2806 126),(R (R Z4442 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5089 u32 32) u84 84) u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1098,Z6809,Z1098,Z1098⟩,(R u121 Z2117 121),(R u126 Z3202 126)⟩,⟨⟨Z387,Z5261,Z387,Z387⟩,⟨(R (R Z1336 u92 92) u122 122),(R Z7168 u116 116),(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,(R u62 Z2362 62),Z3509⟩,⟨⟨Z620,Z5469,Z620,Z620⟩,⟨Z1597,(R Z7443 u119 119),Z1597,Z1597⟩,(R (R (R u114 Z2607 114) u116 116) u122 122),Z3806⟩,⟨⟨(R u65 Z843 65),Z5716,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1897 u45 45),Z7718,(R Z1897 u45 45),(R Z1897 u45 45)⟩,Z2885,Z4662⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5124 u32 32) u84 84) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1129,Z6906,Z1129,Z1129⟩,(R Z2187 u122 122),(R (R Z3261 u119 119) u125 125)⟩,⟨⟨(R Z461 u12 12),(R (R Z5314 u32 32) u96 96),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1388 u92 92),Z7204,(R Z1388 u92 92),(R Z1388 u92 92)⟩,Z2407,Z3591⟩,⟨⟨Z675,(R (R (R Z5519 u32 32) u96 96) u124 124),Z675,Z675⟩,⟨(R u65 Z1701 65),Z7513,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2661 u116 116) u119 119),Z3862⟩,⟨⟨(R u114 Z908 114),Z5758,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1950,Z7783,Z1950,Z1950⟩,(R u57 Z2939 57),Z4955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5008,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u28 Z978 28),Z5846,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u71 Z2010 71),(R Z7844 u116 116),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z322 71),(R (R Z5185 u84 84) u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1203 u32 32),Z6988,(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2245,Z3378⟩,⟨⟨(R Z514 u12 12),Z5378,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1487,Z7278,Z1487,Z1487⟩,(R Z2475 u64 64),Z3690⟩,⟨⟨(R u7 Z725 7),(R (R Z5613 u32 32) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u114 Z1758 114),Z7634,(R u114 Z1758 114),(R u114 Z1758 114)⟩,(R (R Z2767 u119 119) u125 125),(R (R (R Z4139 u32 32) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5058 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1058,Z6515,Z1058,Z1058⟩,Z2071,(R u28 Z3081 28)⟩,⟨⟨(R u7 Z344 7),(R (R Z5222 u32 32) u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1276 121),Z7075,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u109 Z2330 109),Z3454⟩,⟨⟨(R u76 Z579 76),(R (R Z5434 u32 32) u96 96),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u126 Z1544 126),(R Z7352 u119 119),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u57 Z2518 57),Z3756⟩,⟨⟨(R u76 Z785 76),(R (R Z5646 u32 32) u96 96),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u100 Z1855 100),(R (R Z7687 u116 116) u119 119),(R u100 Z1855 100),(R u100 Z1855 100)⟩,(R u126 Z2813 126),(R (R Z4458 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5098 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1107,Z6830,Z1107,Z1107⟩,(R u121 Z2125 121),(R u126 Z3209 126)⟩,⟨⟨(R u65 Z415 65),Z5272,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1340 u92 92) u122 122),Z7179,(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,(R u62 Z2368 62),Z3531⟩,⟨⟨Z631,(R Z5479 u124 124),Z631,Z631⟩,⟨(R Z1602 u96 96),(R Z7472 u116 116),(R Z1602 u96 96),(R Z1602 u96 96)⟩,(R (R (R u114 Z2612 114) u116 116) u122 122),Z3827⟩,⟨⟨(R u65 Z851 65),Z5734,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u109 Z1905 109),Z7724,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R Z2900 u64 64),(R Z4906 u84 84)⟩⟩,⟨⟨⟨Z269,(R Z5141 u84 84),Z269,Z269⟩,⟨(R u7 Z1139 7),Z6920,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2194,(R u126 Z3304 126)⟩,⟨⟨(R u76 Z470 76),Z5336,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1392 u92 92),Z7233,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u109 Z2429 109),Z3610⟩,⟨⟨Z680,(R Z5579 u124 124),Z680,Z680⟩,⟨Z1712,(R Z7537 u116 116),Z1712,Z1712⟩,(R Z2665 u119 119),Z3873⟩,⟨⟨Z917,Z5779,Z917,Z917⟩,⟨Z1963,(R Z7793 u119 119),Z1963,Z1963⟩,(R u57 Z2945 57),(R (R Z4966 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5014,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u28 Z984 28),(R Z5864 u124 124),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2030,(R (R Z7852 u116 116) u119 119),Z2030,Z2030⟩,(R u57 Z3030 57)⟩,⟨⟨(R u71 Z330 71),(R (R Z5190 u84 84) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1229 u84 84) u96 96),Z7005,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,Z2269,Z3388⟩,⟨⟨Z519,Z5383,Z519,Z519⟩,⟨(R Z1498 u125 125),(R Z7285 u116 116),(R Z1498 u125 125),(R Z1498 u125 125)⟩,Z2489,Z3708⟩,⟨⟨(R u71 Z740 71),(R (R Z5618 u32 32) u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 Z1793 100),Z7653,(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R u62 Z2774 62),Z4298⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5063 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1073 u69 69),(R Z6695 u116 116),(R Z1073 u69 69),(R Z1073 u69 69)⟩,(R u100 Z2075 100),(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u71 Z364 71),(R (R Z5238 u32 32) u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1288,(R Z7126 u116 116),Z1288,Z1288⟩,(R u109 Z2339 109),Z3470⟩,⟨⟨(R u76 Z590 76),(R (R Z5440 u32 32) u96 96),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1566,Z7383,Z1566,Z1566⟩,(R u121 (R u114 Z2542 114) 121),Z3786⟩,⟨⟨(R u76 Z797 76),(R (R (R Z5650 u32 32) u96 96) u124 124),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R (R u100 Z1865 100) u116 116),Z7701,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,Z2826,Z4514⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5113 u84 84) u124 124),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1116,(R Z6854 u116 116),Z1116,Z1116⟩,Z2157,(R Z3233 u64 64)⟩,⟨⟨(R u65 Z424 65),(R Z5283 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1349 28),Z7191,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R u126 (R u109 Z2384 109) 126),Z3566⟩,⟨⟨(R u109 Z644 109),(R Z5508 u124 124),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u1 Z1663 1),(R Z7482 u119 119),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2623,Z3833⟩,⟨⟨Z859,Z5744,Z859,Z859⟩,⟨(R Z1920 u69 69),(R Z7729 u119 119),(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R (R Z2926 u116 116) u119 119),(R Z4914 u84 84)⟩⟩,⟨⟨⟨Z292,(R (R Z5146 u84 84) u124 124),Z292,Z292⟩,⟨(R u7 Z1149 7),Z6933,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2210,Z3333⟩,⟨⟨(R u76 Z477 76),(R (R Z5345 u32 32) u96 96),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u28 Z1403 28),Z7243,(R u28 Z1403 28),(R u28 Z1403 28)⟩,Z2434,Z3633⟩,⟨⟨Z701,(R Z5586 u124 124),Z701,Z701⟩,⟨(R u100 Z1740 100),Z7584,(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2684,Z3877⟩,⟨⟨Z943,Z5783,Z943,Z943⟩,⟨Z1975,(R Z7821 u116 116),Z1975,Z1975⟩,(R u121 Z2955 121),(R (R Z4980 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5019 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u28 Z990 28),(R Z5871 u124 124),(R u28 Z990 28),(R u28 Z990 28)⟩,Z2046,(R u57 Z3034 57)⟩,⟨⟨(R u7 Z335 7),Z5197,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z7029 u116 116),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,(R u76 Z2275 76),Z3422⟩,⟨⟨(R u76 Z526 76),Z5409,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u62 Z1509 62),(R (R Z7292 u116 116) u119 119),(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2500,Z3715⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5623 u32 32) u96 96) u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1805,Z7669,Z1805,Z1805⟩,(R u62 Z2787 62),(R (R Z4317 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5074 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1077,Z6793,Z1077,Z1077⟩,(R u57 Z2086 57),(R u62 Z3192 62)⟩,⟨⟨(R u71 Z368 71),(R (R Z5244 u32 32) u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1313,(R Z7156 u116 116),Z1313,Z1313⟩,(R (R u109 Z2346 109) u125 125),Z3495⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5457,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R Z1574 u32 32),Z7419,(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R u121 Z2550 121),Z3799⟩,⟨⟨(R u1 Z817 1),Z5712,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R u100 Z1869 100) u116 116),Z7713,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,Z2839,Z4578⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R (R (R Z5118 u32 32) u84 84) u96 96),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1125,Z6894,Z1125,Z1125⟩,Z2162,Z3256⟩,⟨⟨(R u65 Z431 65),Z5307,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1381,Z7198,Z1381,Z1381⟩,(R u126 Z2391 126),Z3583⟩,⟨⟨Z654,(R (R Z5514 u32 32) u96 96),Z654,Z654⟩,⟨(R u65 Z1694 65),Z7490,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2635,Z3858⟩,⟨⟨Z895,Z5749,Z895,Z895⟩,⟨Z1937,Z7778,Z1937,Z1937⟩,(R Z2930 u116 116),Z4941⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z5155 u84 84) u124 124),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u71 Z1167 71),Z6950,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2236,Z3351⟩,⟨⟨(R u76 Z481 76),(R (R (R Z5350 u32 32) u96 96) u124 124),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R u28 (R Z1419 u12 12) 28) u32 32),(R Z7247 u119 119),(R (R u28 (R Z1419 u12 12) 28) u32 32),(R (R u28 (R Z1419 u12 12) 28) u32 32)⟩,(R u109 Z2439 109),Z3647⟩,⟨⟨(R u7 Z707 7),(R (R Z5603 u32 32) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1749 100),Z7612,(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2735,Z3881⟩,⟨⟨(R Z964 u84 84),Z5787,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1986 7),(R Z7828 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2962 121),(R (R Z4986 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20449 ok20449)
