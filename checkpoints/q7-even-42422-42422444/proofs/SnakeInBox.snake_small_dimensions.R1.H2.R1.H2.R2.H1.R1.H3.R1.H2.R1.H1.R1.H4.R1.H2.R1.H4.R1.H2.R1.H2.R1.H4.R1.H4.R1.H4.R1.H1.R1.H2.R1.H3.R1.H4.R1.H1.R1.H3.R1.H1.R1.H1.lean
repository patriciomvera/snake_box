import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s39971 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 16577847487) (lf 7231844329804901122060) (lf 90117)) (node (lf 88521223397525) (lf 810742494416699399) (lf 8781650092559614853200) (lf 88521223397525)) (node (lf 11585104751532957909034) (lf 7527091322972686172188) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 136903762043033) (lf 8634031101774372962380) (lf 136903762043033) (lf 136903762043033))) (node (node (lf 352267) (lf 3195173) (lf 8781343815899115896854) (lf 352267)) (node (lf 8338730055520019054755) (lf 1116994970222804999) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15369543813) (lf 954875276826345512) (lf 15369543813) (lf 15369543813)) (node (lf 1153045214564909216) (lf 134700241739798) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 14027202705) (lf 3473749) (lf 6494019610548032061466) (lf 14027202705)) (node (lf 129205167022243) (lf 1117018059967332363) (lf 129205167022243) (lf 129205167022243)) (node (lf 130306155323589) (lf 9150593961442522431532) (lf 130306155323589) (lf 130306155323589)) (node (lf 13355992207350703931434) (lf 1103512760522489876) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 7896026205551489900678) (lf 3391869) (lf 7969786164642314584102) (lf 7896026205551489900678)) (node (lf 1466419) (lf 9150404799263056248856) (lf 1466419) (lf 1466419)) (node (lf 14698602707) (lf 8264979114614571089974) (lf 14698602707) (lf 14698602707)) (node (lf 974931) (lf 1103500669920936016) (lf 974931) (lf 974931)))) (node (node (node (lf 1204359) (lf 3195139) (lf 7305703363693911605260) (lf 1204359)) (node (lf 4228112407) (lf 1116987274648551468) (lf 4228112407) (lf 4228112407)) (node (lf 11732412989545260630046) (lf 8855446047466539712540) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 12765696389844702937114) (lf 9150548947436481200212) (lf 12765696389844702937114) (lf 12765696389844702937114))) (node (node (lf 112711552835717) (lf 3522861) (lf 7305658333195195957270) (lf 112711552835717)) (node (lf 125906229502117) (lf 981901273039798283) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466157489704943750) (lf 1035945568885194792) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8634112179769926238370) (lf 1103492968507588616) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 7748434236364146507923) (lf 3408225) (lf 7453376403172240179226) (lf 7748434236364146507923)) (node (lf 97318390292645) (lf 6641530511643681980440) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731147) (lf 7822257255745224917044) (lf 7449731147) (lf 7449731147)) (node (lf 15906726061) (lf 792721503199559712) (lf 15906726061) (lf 15906726061))) (node (node (lf 84628054144109948558278664) (lf 918817896196046872) (lf 7674755355251759988778) (lf 84628054144109948558278664)) (node (lf 3557072917) (lf 8634031073187070640152) (lf 3557072917) (lf 3557072917)) (node (lf 1098997070630109380) (lf 8855392018564662329398) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1859795) (lf 6493929528659879837704) (lf 1859795) (lf 1859795)))) (node (node (node (lf 4630683653) (lf 3326221) (lf 7674521155976508391444) (lf 4630683653)) (node (lf 2214830105) (lf 1026919680147488820) (lf 2214830105) (lf 2214830105)) (node (lf 5033746499) (lf 1080958476085461032) (lf 5033746499) (lf 5033746499)) (node (lf 123710025195727) (lf 8265123247394833252438) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 1187975) (lf 3440961) (lf 7305766419586253045782) (lf 1187975)) (node (lf 127005875298467) (lf 981902375571374166) (lf 127005875298467) (lf 127005875298467)) (node (lf 99739700883462732043010058) (lf 1117021358502264872) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13208400242012121219142) (lf 765688910721662988) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 117110136283283) (lf 3359083) (lf 7305703374689027883040) (lf 117110136283283)) (node (lf 3288719399) (lf 1026904284635398168) (lf 3288719399) (lf 3288719399)) (node (lf 62128917192783) (lf 8486457135990288580660) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192090799) (lf 1103492970386636836) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1269787) (lf 810733703893778460) (lf 8191327243009885143088) (lf 1269787)) (node (lf 100617327796375) (lf 8634085116382599184408) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610110881943) (lf 8634103147273783115830) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121147447) (lf 7674584199774221926408) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1122439) (lf 3326231) (lf 8781532965983954173972) (lf 1122439)) (node (lf 1008894837687255184) (lf 981884783653765174) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 55531042021381) (lf 954863182198259752) (lf 55531042021381) (lf 55531042021381)) (node (lf 1843297) (lf 9150612001129799385178) (lf 1843297) (lf 1843297))) (node (node (lf 3288473613) (lf 3342667) (lf 8781587010278994346006) (lf 3288473613)) (node (lf 3288670217) (lf 1117012563415990362) (lf 3288670217) (lf 3288670217)) (node (lf 8634058123378647646346) (lf 9150404810258172526636) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175128805) (lf 720657312494387220) (lf 16175128805) (lf 16175128805))) (node (node (lf 7822230220957885309060) (lf 3539313) (lf 8191291205416773091360) (lf 7822230220957885309060)) (node (lf 16040452263) (lf 8043591147639215128600) (lf 16040452263) (lf 16040452263)) (node (lf 132506252353741) (lf 9150566944242804670516) (lf 132506252353741) (lf 132506252353741)) (node (lf 202317723467824) (lf 855780694075883568) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 120409073901723) (lf 100064618266664) (lf 8781587035567761784900) (lf 120409073901723)) (node (lf 450585) (lf 1026906483658653724) (lf 450585) (lf 450585)) (node (lf 66526426882073) (lf 9150548933142830039098) (lf 66526426882073) (lf 66526426882073)) (node (lf 1153058410315284696) (lf 5682272791614206427148) (lf 1153058410315284696) (lf 1153058410315284696))))) (node (node (node (node (lf 155659) (lf 140753999085758) (lf 8781370831999322030092) (lf 155659)) (node (lf 720662262378037388) (lf 837764092583575563) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 105015911276715) (lf 8264979100320919928860) (lf 105015911276715) (lf 105015911276715)) (node (lf 16711885013) (lf 9150548943038434689100) (lf 16711885013) (lf 16711885013))) (node (node (lf 1400971) (lf 3260711) (lf 7010483406417541988374) (lf 1400971)) (node (lf 55528357437477) (lf 1026932871938015243) (lf 55528357437477) (lf 55528357437477)) (node (lf 125908377182341) (lf 1080976068271767592) (lf 125908377182341) (lf 125908377182341)) (node (lf 6913040483) (lf 134701986570288) (lf 6913040483) (lf 6913040483))) (node (node (lf 1812111379) (lf 3408215) (lf 7969759136447480545306) (lf 1812111379)) (node (lf 8633913990596238000266) (lf 1117019160485757030) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1062963875027697860) (lf 9150666019036560490540) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 131407411962059) (lf 1103500666028621846) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1677910037) (lf 3506557) (lf 7674728331454972461094) (lf 1677910037)) (node (lf 3959873587) (lf 8633913979596758794264) (lf 3959873587) (lf 3959873587)) (node (lf 14698569875) (lf 7896125297933001785398) (lf 14698569875) (lf 14698569875)) (node (lf 1007667) (lf 1103503968992739416) (lf 1007667) (lf 1007667)))) (node (node (node (lf 1335435) (lf 3449251) (lf 8781541968785162420236) (lf 1335435)) (node (lf 10805829783) (lf 819754097556504628) (lf 10805829783) (lf 10805829783)) (node (lf 12819325087) (lf 9150611967044938924060) (lf 12819325087) (lf 12819325087)) (node (lf 122610245066907) (lf 8412724220483030745172) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 7527046280383705464964) (lf 3473717) (lf 8191102048734865047574) (lf 7527046280383705464964)) (node (lf 1026919682631049378) (lf 1026937272333533268) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1777863) (lf 1026940568519524392) (lf 1777863) (lf 1777863)) (node (lf 1603345245797105700) (lf 1103503963624030216) (lf 1603345245797105700) (lf 1603345245797105700))) (node (node (lf 46731190542357) (lf 3514795) (lf 8781541976481743814682) (lf 46731190542357)) (node (lf 130303739125901) (lf 8633778871607937433624) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027448523) (lf 8633913994989921583156) (lf 14027448523) (lf 14027448523)) (node (lf 15906676941) (lf 936836691678330912) (lf 15906676941) (lf 15906676941))) (node (node (lf 88520954929289) (lf 1008889888475185176) (lf 7305766433879904206896) (lf 88520954929289)) (node (lf 134152566751380) (lf 8412679151501408124952) (lf 134152566751380) (lf 134152566751380)) (node (lf 1098997070629994644) (lf 8486466144289054965814) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 2007157) (lf 7453160220494521352200) (lf 2007157) (lf 2007157)))) (node (node (node (lf 10000375941) (lf 3260687) (lf 7674566191972782178324) (lf 10000375941)) (node (lf 87046200935750735069642768) (lf 1053941277911760948) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13624729795) (lf 918833285130780712) (lf 13624729795) (lf 13624729795)) (node (lf 15101321431) (lf 8855446079352376918102) (lf 15101321431) (lf 15101321431))) (node (node (lf 1302667) (lf 3195205) (lf 8781505945485701529622) (lf 1302667)) (node (lf 1035927981061849222) (lf 1053959967663112203) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120410416455883) (lf 7896017206044386557996) (lf 120410416455883) (lf 120410416455883)) (node (lf 15504007367) (lf 1103486371706159116) (lf 15504007367) (lf 15504007367))) (node (node (lf 99516071190661) (lf 3506539) (lf 8781442900588476366880) (lf 99516071190661)) (node (lf 7449468971) (lf 1116976278524985368) (lf 7449468971) (lf 7449468971)) (node (lf 12396644407632502292496) (lf 8043744285419708792884) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16040943847) (lf 1103503965503078436) (lf 16040943847) (lf 16040943847))) (node (node (lf 50031738724379) (lf 1026906486007955484) (lf 8781532989073698357310) (lf 50031738724379)) (node (lf 135801968320663) (lf 8634103130781108699160) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571270) (lf 9150639002936354357302) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2040055) (lf 7453232278088559411208) (lf 2040055) (lf 2040055)))) (node (node (node (lf 1122313) (lf 3195163) (lf 7969930269934786052116) (lf 1122313)) (node (lf 3422855203) (lf 1116992771199516679) (lf 3422855203) (lf 3422855203)) (node (lf 11953940565911115702276) (lf 1026920777309929512) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 53332287299617) (lf 9150666044325327929434) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 3288604689) (lf 3457357) (lf 6125039693076896153626) (lf 3288604689)) (node (lf 58827831877675) (lf 1035951066443415563) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388921869) (lf 8043735273822407524396) (lf 44535388921869) (lf 44535388921869)) (node (lf 2040039) (lf 1103478675661520916) (lf 2040039) (lf 2040039))) (node (node (lf 84023517438318590189256710) (lf 3506547) (lf 6494001601647080685604) (lf 84023517438318590189256710)) (node (lf 62125695672361) (lf 8633886957998994522136) (lf 62125695672361) (lf 62125695672361)) (node (lf 15101206673) (lf 8855446060660679245876) (lf 15101206673) (lf 15101206673)) (node (lf 132507191877809) (lf 1103496270666399806) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 8043618172539944263818) (lf 116557561364520) (lf 8781560015069509140550) (lf 8043618172539944263818)) (node (lf 8120623129) (lf 7822194192156302082076) (lf 8120623129) (lf 8120623129)) (node (lf 66526963769369) (lf 9150566947541339553850) (lf 66526963769369) (lf 66526963769369)) (node (lf 25502367860) (lf 7453160222693544607756) (lf 25502367860) (lf 25502367860))))) (node (node (node (node (lf 548899) (lf 2105593) (lf 6494001588452941152268) (lf 548899)) (node (lf 87971467526284) (lf 981879285827190828) (lf 87971467526284) (lf 87971467526284)) (node (lf 104466155454634) (lf 9150503880653881835548) (lf 104466155454634) (lf 104466155454634)) (node (lf 15101272217) (lf 9150611993433217990732) (lf 15101272217) (lf 15101272217))) (node (node (lf 80999653353768227677749252) (lf 3195179) (lf 7969714098252183502870) (lf 80999653353768227677749252)) (node (lf 55528357404677) (lf 1053954472319729740) (lf 55528357404677) (lf 55528357404677)) (node (lf 12027736546106338197510) (lf 1008922871206674472) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15772459235) (lf 1103469878763061256) (lf 15772459235) (lf 15772459235))) (node (node (lf 10403094675) (lf 3342681) (lf 7305703371390492999706) (lf 10403094675)) (node (lf 26941055131661) (lf 1117021359509012586) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062963875027648652) (lf 8043600170231632674868) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1071986469458690250) (lf 765696607303057434) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 5972893719) (lf 702645114081869848) (lf 7969786166841337839658) (lf 5972893719)) (node (lf 12148170915) (lf 8633995044390051610648) (lf 12148170915) (lf 12148170915)) (node (lf 48933972254741) (lf 8633995060882726027318) (lf 48933972254741) (lf 48933972254741)) (node (lf 111830139851395718072385586) (lf 7010429355525432049672) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 1597603) (lf 3211529) (lf 8781587004781436207116) (lf 1597603)) (node (lf 12819095707) (lf 954862086109429812) (lf 12819095707) (lf 12819095707)) (node (lf 516145) (lf 810742494416699432) (lf 516145) (lf 516145)) (node (lf 122060489244826) (lf 9150593983432754987092) (lf 122060489244826) (lf 122060489244826))) (node (node (lf 385041) (lf 3440955) (lf 7231916392896497319958) (lf 385041)) (node (lf 1026919682631049348) (lf 1053958868151468043) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1777861) (lf 1026943867054456872) (lf 1777861) (lf 1777861)) (node (lf 130307497681061) (lf 1103466580496564236) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 83417800140907063963435012) (lf 3424613) (lf 8191291202118238208026) (lf 83417800140907063963435012)) (node (lf 130303739076749) (lf 810731499300388888) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893198023) (lf 8265060178308352278580) (lf 13893198023) (lf 13893198023)) (node (lf 1957999) (lf 1071944680499691552) (lf 1957999) (lf 1957999))) (node (node (lf 119307817394325) (lf 1026904287253135384) (lf 8781532981377116962864) (lf 119307817394325)) (node (lf 4228309043) (lf 9150548914451132366872) (lf 4228309043) (lf 4228309043)) (node (lf 48934106488855) (lf 8412697182392592056374) (lf 48934106488855) (lf 48934106488855)) (node (lf 958517) (lf 8781325793804024987656) (lf 958517) (lf 958517)))) (node (node (node (lf 13221666949) (lf 3195157) (lf 7453250299084138692628) (lf 13221666949)) (node (lf 88521223381137) (lf 1116991672695062580) (lf 88521223381137) (lf 88521223381137)) (node (lf 15235375299) (lf 1008905279020367912) (lf 15235375299) (lf 15235375299)) (node (lf 122610245099727) (lf 9150639020528540401750) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 1433735) (lf 3211591) (lf 7969876227838769135638) (lf 1433735)) (node (lf 2751782949) (lf 1008926169741606923) (lf 2751782949) (lf 2751782949)) (node (lf 129207314784459) (lf 8633886968994110799916) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040911015) (lf 909804098797781004) (lf 16040911015) (lf 16040911015))) (node (node (lf 117108525670533) (lf 3309935) (lf 7453367399271520305184) (lf 117108525670533)) (node (lf 11879702699) (lf 7895981166252251250712) (lf 11879702699) (lf 11879702699)) (node (lf 123709085573325) (lf 8634040095779488186420) (lf 123709085573325) (lf 123709085573325)) (node (lf 16040911023) (lf 936839989810561062) (lf 16040911023) (lf 16040911023))) (node (node (lf 87421711769747) (lf 1053928081825431563) (lf 7969903271426765963326) (lf 87421711769747)) (node (lf 1107986125593821334) (lf 8855491081263790243864) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9076798002144061472918) (lf 9150503897146556252218) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023639) (lf 6494019600652427411464) (lf 2023639) (lf 2023639)))) (node (node (node (lf 9740061028098481635332) (lf 3375389) (lf 5903651740395191353366) (lf 9740061028098481635332)) (node (lf 11476967587) (lf 954865381221548043) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289283) (lf 1116992771199516712) (lf 117111747289283) (lf 117111747289283)) (node (lf 1585320401054597152) (lf 9150639026026098540640) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 10805715085) (lf 3211601) (lf 7674566195271317061658) (lf 10805715085)) (node (lf 102816082665643) (lf 1117015861950873696) (lf 102816082665643) (lf 102816082665643)) (node (lf 1495239061920104460) (lf 8043744281021662281772) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2040049) (lf 1103489670777962516) (lf 2040049) (lf 2040049))) (node (node (lf 100615582834835) (lf 3408249) (lf 7969759141945038684196) (lf 100615582834835)) (node (lf 132503030849709) (lf 7822239225953552613400) (lf 132503030849709) (lf 132503030849709)) (node (lf 1728595) (lf 8855464075059188760628) (lf 1728595) (lf 1728595)) (node (lf 16174948529) (lf 1103496271069052996) (lf 16174948529) (lf 16174948529))) (node (node (lf 18143888236565) (lf 125353386082344) (lf 8781623065464292442182) (lf 18143888236565)) (node (lf 3557105689) (lf 7527082315773431414812) (lf 3557105689) (lf 3557105689)) (node (lf 14564384981) (lf 8486529196882861523002) (lf 14564384981) (lf 14564384981)) (node (lf 17181868268) (lf 6272586616372495335436) (lf 17181868268) (lf 17181868268))))) (node (node (node (node (lf 1204357) (lf 17249018081) (lf 7453250294686092181516) (lf 1204357)) (node (lf 4228128799) (lf 1026915279751708683) (lf 4228128799) (lf 4228128799)) (node (lf 1564735) (lf 9150539909450900865052) (lf 1564735) (lf 1564735)) (node (lf 1794139) (lf 8265105231896812109908) (lf 1794139) (lf 1794139))) (node (node (lf 112710479126669) (lf 3391789) (lf 6272640665065582018582) (lf 112710479126669)) (node (lf 99517413499043) (lf 1117004867103031372) (lf 99517413499043) (lf 99517413499043)) (node (lf 15503777987) (lf 1080980466318344232) (lf 15503777987) (lf 15503777987)) (node (lf 15504007363) (lf 792708309462679560) (lf 15504007363) (lf 15504007363))) (node (node (lf 12013723795) (lf 3473755) (lf 7969849208440028119066) (lf 12013723795)) (node (lf 11068262641749675245580) (lf 1117024657037197323) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6376005711) (lf 8633895980591412068404) (lf 6376005711) (lf 6376005711)) (node (lf 1071985919098699946) (lf 1103496268250480666) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 5972893717) (lf 810731504870522904) (lf 8781532978078582079530) (lf 5972893717)) (node (lf 12282388627) (lf 8043735262827291246616) (lf 12282388627) (lf 12282388627)) (node (lf 12544308436063486509076) (lf 8265096208204882935862) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2007219) (lf 5903633718300100444168) (lf 2007219) (lf 2007219)))) (node (node (node (lf 2483101701) (lf 3326217) (lf 6493929535256949604372) (lf 2483101701)) (node (lf 14966841503) (lf 981883683873701940) (lf 14966841503) (lf 14966841503)) (node (lf 175926021586976) (lf 954857684640038952) (lf 175926021586976) (lf 175926021586976)) (node (lf 53332690034775) (lf 9150621005030519259220) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 647199) (lf 3309887) (lf 7969786155846221561878) (lf 647199)) (node (lf 88859811084653856798556166) (lf 1080980468130512980) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1777801) (lf 1035953265466703912) (lf 1777801) (lf 1777801)) (node (lf 9003074083391570215076) (lf 720652914447876108) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 99516071190675) (lf 3359079) (lf 7453232291282698944544) (lf 99516071190675)) (node (lf 1062944631225090188) (lf 954846689523728408) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040714439) (lf 7896161325630509187124) (lf 16040714439) (lf 16040714439)) (node (lf 13503521126143398363182) (lf 792723702625468452) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 972865490711134356) (lf 1080947480969019403) (lf 8781541988576371720240) (lf 972865490711134356)) (node (lf 3691307031) (lf 8855419023669752184856) (lf 3691307031) (lf 3691307031)) (node (lf 103367511432038939215151126) (lf 8412724203990356328502) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007221) (lf 7969714090555602108424) (lf 2007221) (lf 2007221)))) (node (node (node (lf 73735) (lf 3211543) (lf 7674701299961603538964) (lf 73735)) (node (lf 725166411895472272) (lf 918834388870463542) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 55530505150531) (lf 1080962874132037672) (lf 55530505150531) (lf 55530505150531)) (node (lf 14967070879) (lf 9150593986731289870426) (lf 14967070879) (lf 14967070879))) (node (node (lf 1695919) (lf 3342663) (lf 7674755344256643710998) (lf 1695919)) (node (lf 2751782921) (lf 1053962168632688730) (lf 2751782921) (lf 2751782921)) (node (lf 129207314768067) (lf 8043600165833586163756) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407143526567) (lf 1103512759985618956) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 7822122132367603810436) (lf 3441009) (lf 8781541979780278698016) (lf 7822122132367603810436)) (node (lf 11745452199) (lf 6862999526919656341528) (lf 11745452199) (lf 11745452199)) (node (lf 132506252353743) (lf 8412697181293080428596) (lf 132506252353743) (lf 132506252353743)) (node (lf 202317723713616) (lf 1103492970789290026) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 120407060603027) (lf 94560953106443) (lf 8781541999571487998020) (lf 120407060603027)) (node (lf 3691421737) (lf 810733698323644444) (lf 3691421737) (lf 3691421737)) (node (lf 66526426882133) (lf 8634031091878768312378) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577650871) (lf 8781442887394336833544) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 684626317392527492) (lf 3490077) (lf 7231817313704694988822) (lf 684626317392527492)) (node (lf 12013854883) (lf 1035930175722176523) (lf 12013854883) (lf 12013854883)) (node (lf 15369609413) (lf 981886979388424232) (lf 15369609413) (lf 15369609413)) (node (lf 123709622460577) (lf 9150666049822886068324) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 11879456905) (lf 3342673) (lf 6272631660065350516762) (lf 11879456905)) (node (lf 129205167038635) (lf 1053967664244621323) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912724082829) (lf 8634058105779951190060) (lf 114912724082829) (lf 114912724082829)) (node (lf 61030076604459) (lf 936830094608564244) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 118209782145171) (lf 3506553) (lf 6494019617145101828134) (lf 118209782145171)) (node (lf 1080961229026328720) (lf 8412535036313332006936) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14430150867) (lf 8855491096656953032756) (lf 14430150867) (lf 14430150867)) (node (lf 958547) (lf 1103496271471706186) (lf 958547) (lf 958547))) (node (node (lf 1279039888305635348) (lf 128652189450280) (lf 8781587038866296668234) (lf 1279039888305635348)) (node (lf 991273) (lf 8486313007608072929308) (lf 991273) (lf 991273)) (node (lf 136904298930391) (lf 8855491099955487916090) (lf 136904298930391) (lf 136904298930391)) (node (lf 17248936159) (lf 7969687071156861091852) (lf 17248936159) (lf 17248936159)))))) (node (node (node (node (node (lf 155653) (lf 16577716415) (lf 7453205258689818394636) (lf 155653)) (node (lf 88521223397517) (lf 810742494416699403) (lf 8781650096957661364312) (lf 88521223397517)) (node (lf 11585104751532957909018) (lf 8264961085922410414108) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101272277) (lf 8855392030659290234956) (lf 15101272277) (lf 15101272277))) (node (node (lf 614411) (lf 3260709) (lf 6125039690877872898070) (lf 614411)) (node (lf 1351717) (lf 1116994971229945914) (lf 1351717) (lf 1351717)) (node (lf 125908377247941) (lf 981896874993221672) (lf 125908377247941) (lf 125908377247941)) (node (lf 1153045214564843680) (lf 134700510175258) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 7674638256168252833928) (lf 3490133) (lf 7305676349792728727578) (lf 7674638256168252833928)) (node (lf 6862972516324592599178) (lf 1117018061242564708) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724033677) (lf 9150611975841031946284) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407546245323) (lf 1103469879702585366) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 7896026205551422750854) (lf 3416479) (lf 8781442903887011250214) (lf 7896026205551422750854)) (node (lf 3691421747) (lf 7822257240352062128152) (lf 3691421747) (lf 3691421747)) (node (lf 14430134467) (lf 8412553067204515938358) (lf 14430134467) (lf 14430134467)) (node (lf 974899) (lf 972891876976427088) (lf 974899) (lf 974899)))) (node (node (node (lf 1335431) (lf 3227907) (lf 7453277316283856453644) (lf 1335431)) (node (lf 6375596055) (lf 1116987273641295883) (lf 6375596055) (lf 6375596055)) (node (lf 105015911309471) (lf 9150593952646429409308) (lf 105015911309471) (lf 105015911309471)) (node (lf 12765696388194831515674) (lf 8412697198885266473044) (lf 12765696388194831515674) (lf 12765696388194831515674))) (node (node (lf 112711552966797) (lf 3277107) (lf 7453232285785140805654) (lf 112711552966797)) (node (lf 125905692565637) (lf 1008922873824018516) (lf 125905692565637) (lf 125905692565637)) (node (lf 14027382981) (lf 1080981565829988392) (lf 14027382981) (lf 14027382981)) (node (lf 1876069) (lf 1103496267042521096) (lf 1876069) (lf 1876069))) (node (node (lf 1220629) (lf 3440993) (lf 7674737332057157451802) (lf 1220629)) (node (lf 97318390292621) (lf 6715317487938654404632) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989319) (lf 8043618184630142189620) (lf 6375989319) (lf 6375989319)) (node (lf 16175177957) (lf 792721503602212896) (lf 16175177957) (lf 16175177957))) (node (node (lf 88520954929301) (lf 963853892201398296) (lf 7969930282029413957674) (lf 88520954929301)) (node (lf 11363716796102272647188) (lf 8855392002071987912728) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1098997070630109332) (lf 9150539923744552026166) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1859763) (lf 7010438362724686807048) (lf 1859763) (lf 1859763)))) (node (node (node (lf 9463472261) (lf 3162383) (lf 7969687075554907602964) (lf 9463472261)) (node (lf 53328528777241) (lf 1026919677798285323) (lf 53328528777241) (lf 53328528777241)) (node (lf 13624713411) (lf 1116987273641295912) (lf 13624713411) (lf 13624713411)) (node (lf 15101321435) (lf 9150566962934502342742) (lf 15101321435) (lf 15101321435))) (node (node (lf 1302673) (lf 3522881) (lf 7674701301061115166742) (lf 1302673)) (node (lf 127005875364007) (lf 1008923973335646294) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291179273090748661770) (lf 1117024657037197352) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13208400242012121219110) (lf 792710508083281932) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 86321931657349) (lf 3391851) (lf 7674638256163890004000) (lf 86321931657349)) (node (lf 7449485359) (lf 1035911484024356888) (lf 7449485359) (lf 7449485359)) (node (lf 62128917192781) (lf 8634031088580233429044) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194343) (lf 909817292937314340) (lf 16175194343) (lf 16175194343))) (node (node (lf 32437673631771) (lf 819740903416971292) (lf 8781623053369664536624) (lf 32437673631771)) (node (lf 105015642742935) (lf 8855446045267516456984) (lf 105015642742935) (lf 105015642742935)) (node (lf 122609976631495) (lf 9150611981338590085174) (lf 122609976631495) (lf 122609976631495)) (node (lf 7986798679) (lf 7969732104954111623176) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1237127) (lf 3408153) (lf 7674737328758622568468) (lf 1237127)) (node (lf 1335331) (lf 1008906381149601846) (lf 1335331) (lf 1335331)) (node (lf 11953868503918561476612) (lf 963870381587218472) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 53332690018385) (lf 9150621008329054142554) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 5435957261) (lf 3375437) (lf 8191327228716233981974) (lf 5435957261)) (node (lf 10920688686960707141640) (lf 1117012563684425818) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 8634058124478159274122) (lf 9150422824656682041388) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16711999717) (lf 1103472078591655956) (lf 16711999717) (lf 16711999717))) (node (node (lf 1237015) (lf 3359091) (lf 8781587015776552484896) (lf 1237015)) (node (lf 16040583343) (lf 8264952076524132401176) (lf 16040583343) (lf 16040583343)) (node (lf 123709085556881) (lf 8412724202890844700724) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175194349) (lf 936845487771353136) (lf 16175194349) (lf 16175194349))) (node (node (lf 120409073868947) (lf 100064886702120) (lf 8781623064364780814404) (lf 120409073868947)) (node (lf 991287) (lf 1080949679992406044) (lf 991287) (lf 991287)) (node (lf 66526963769429) (lf 8412697184591615311930) (lf 66526963769429) (lf 66526963769429)) (node (lf 1007723) (lf 5903633720499123699724) (lf 1007723) (lf 1007723))))) (node (node (node (node (lf 548875) (lf 140753998954686) (lf 7453223273088327909388) (lf 548875)) (node (lf 87971467575444) (lf 918828887084204043) (lf 87971467575444) (lf 87971467575444)) (node (lf 105015911276699) (lf 8412553052910864777244) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564368537) (lf 8486484170782192386124) (lf 14564368537) (lf 14564368537))) (node (node (lf 1663115) (lf 3309863) (lf 7231844335302459260950) (lf 1663115)) (node (lf 55528894308389) (lf 1026932874555457612) (lf 55528894308389) (lf 55528894308389)) (node (lf 8412670172895966150788) (lf 1117004865827602472) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7181475939) (lf 1103463281693196296) (lf 7181475939) (lf 7181475939))) (node (node (lf 3422724115) (lf 3424599) (lf 8191120065332397817882) (lf 3422724115)) (node (lf 8633913991695749628042) (lf 1117019159478976523) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 936861435992506508) (lf 7527091336166825705524) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 131407411962027) (lf 1103469879971020826) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 2214797335) (lf 3539325) (lf 7674737338654227218470) (lf 2214797335)) (node (lf 92484965266054652776169490) (lf 7896125281440327368728) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8043744303020015894674) (lf 8043699250522946633782) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 811091) (lf 1103512765085892696) (lf 811091) (lf 811091)))) (node (node (node (lf 1597579) (lf 3482023) (lf 7969903243938975268876) (lf 1597579)) (node (lf 12819112095) (lf 837768495797583924) (lf 12819112095) (lf 12819112095)) (node (lf 12819292335) (lf 9150620974244193681436) (lf 12819292335) (lf 12819292335)) (node (lf 122610245001371) (lf 8486511196778003169364) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 7527046286980976582794) (lf 3506485) (lf 8781397859094644441110) (lf 7527046286980976582794)) (node (lf 1026915284114751620) (lf 1026937272601968724) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1630345) (lf 1053962166686400552) (lf 1630345) (lf 1630345)) (node (lf 13134604253569890156580) (lf 1103512759717183496) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 46732801155093) (lf 3539297) (lf 7674755346455666966554) (lf 46732801155093)) (node (lf 97318390243469) (lf 8855139800492854706200) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448519) (lf 9150422829054728552500) (lf 14027448519) (lf 14027448519)) (node (lf 15906676909) (lf 1103500666699710496) (lf 15906676909) (lf 15906676909))) (node (node (lf 119307817394327) (lf 1008889885857349643) (lf 7674701315354766327856) (lf 119307817394327)) (node (lf 1098977826827436180) (lf 8486466127796380549144) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1761367) (lf 8634040096878999814198) (lf 1761367) (lf 1761367)) (node (lf 991349) (lf 7674521149379438624776) (lf 991349) (lf 991349)))) (node (node (node (lf 11074117765) (lf 3293455) (lf 7969714097152671875092) (lf 11074117765)) (node (lf 88521357631641) (lf 1053941275965161483) (lf 88521357631641) (lf 88521357631641)) (node (lf 14161600707) (lf 954862082686615592) (lf 14161600707) (lf 14161600707)) (node (lf 123710025162911) (lf 9150593984532266614870) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 1433739) (lf 3227973) (lf 7305793441184017317910) (lf 1433739)) (node (lf 1035927981531652230) (lf 1080981567373705302) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 129206509478091) (lf 8043591158634331406380) (lf 129206509478091) (lf 129206509478091)) (node (lf 15504007335) (lf 1103489670241091596) (lf 15504007335) (lf 15504007335))) (node (node (lf 117108257235077) (lf 3539307) (lf 7674701306558673305632) (lf 117108257235077)) (node (lf 4228243495) (lf 6641602569237720039448) (lf 4228243495) (lf 4228243495)) (node (lf 12396716465226540220432) (lf 8265105214304626065460) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16040943823) (lf 1103512761596231716) (lf 16040943823) (lf 16040943823))) (node (node (lf 85231410240267290920763402) (lf 1026906486276390940) (lf 7674737351848366751806) (lf 85231410240267290920763402)) (node (lf 855784546461073558) (lf 8855464059666025971736) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8191327264458147414166) (lf 9150666024534118629430) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130775) (lf 7674593206973476683784) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 79790579942186610048679940) (lf 3244315) (lf 8781587009179482718228) (lf 79790579942186610048679940)) (node (lf 6644080675) (lf 1116992772206690358) (lf 6644080675) (lf 6644080675)) (node (lf 13758931139) (lf 1035927976698888232) (lf 13758931139) (lf 13758931139)) (node (lf 1585320401457315920) (lf 9150612004428334268512) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 5436088337) (lf 3490125) (lf 6493974574551758274586) (lf 5436088337)) (node (lf 90067113590792198824411146) (lf 1053965467167572064) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 42336231399437) (lf 8265096202707324796972) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712081637) (lf 792714906532446228) (lf 16712081637) (lf 16712081637))) (node (node (lf 84023517546404981246148614) (lf 3539315) (lf 7674593222366639472676) (lf 84023517546404981246148614)) (node (lf 7583703085) (lf 8855247886883911794712) (lf 7583703085) (lf 7583703085)) (node (lf 16174948497) (lf 9150593965840568942644) (lf 16174948497) (lf 16174948497)) (node (lf 16175177937) (lf 1103500668712976446) (lf 16175177937) (lf 16175177937))) (node (node (lf 8043618171440365453450) (lf 117657073008680) (lf 7969930297422576746566) (lf 8043618171440365453450)) (node (lf 434217) (lf 8412490002516081475612) (lf 434217) (lf 434217)) (node (lf 12691900403601495457816) (lf 8412724206189379584058) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 2105589) (lf 7674521151578461880332) (lf 2105589) (lf 2105589))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2105585) (lf 7453232280287582666764) (lf 77978150488493595035746308)) (node (lf 1302559) (lf 981879282806915083) (lf 1302559) (lf 1302559)) (node (lf 104466155454618) (lf 8412670146501176623132) (lf 104466155454618) (lf 104466155454618)) (node (lf 136904298930329) (lf 9150621000632472748108) (lf 136904298930329) (lf 136904298930329))) (node (node (lf 81000833945388945089052676) (lf 3244331) (lf 8191075027137100775446) (lf 81000833945388945089052676)) (node (lf 88253503491431971867082756) (lf 1080976068271767563) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12027736550504384708614) (lf 1026937269984591912) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15369789635) (lf 1103472077786349576) (lf 15369789635) (lf 15369789635))) (node (node (lf 12013707411) (lf 3359067) (lf 7453277323980437848090) (lf 12013707411)) (node (lf 24741897609229) (lf 1117021358502264843) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 8264961099116549947444) (lf 1695823) (lf 1695823)) (node (lf 1071986469458690218) (lf 855768599447978010) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 2214797333) (lf 83571943735320) (lf 7969849217236121141290) (lf 2214797333)) (node (lf 12148170899) (lf 8855355973274968883224) (lf 12148170899) (lf 12148170899)) (node (lf 12544308436063486623812) (lf 9150503894947532996662) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2023669) (lf 7674512142180183867400) (lf 2023669) (lf 2023669)))) (node (node (node (lf 7158066364012550996100) (lf 3227913) (lf 8781623033578455236620) (lf 7158066364012550996100)) (node (lf 14966579355) (lf 954862082686615563) (lf 14966579355) (lf 14966579355)) (node (lf 516129) (lf 819749693805658152) (lf 516129) (lf 516129)) (node (lf 122060489179290) (lf 8486529211176512684116) (lf 122060489179290) (lf 122060489179290))) (node (node (lf 647185) (lf 3473723) (lf 7305703369191469744150) (lf 647185)) (node (lf 1368103) (lf 1053958870366240852) (lf 1368103) (lf 1368103)) (node (lf 1613961) (lf 1053965465221333032) (lf 1613961) (lf 1613961)) (node (lf 125909316706469) (lf 693631316683603980) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 83418980732527781374738436) (lf 3457381) (lf 8781587012478017601562) (lf 83418980732527781374738436)) (node (lf 792728653582860428) (lf 819738698689347608) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966972619) (lf 8412634130898297126964) (lf 14966972619) (lf 14966972619)) (node (lf 62129856929895) (lf 1103473179177041956) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 119307280490633) (lf 1035911484024225803) (lf 7674737344151785357360) (lf 119307280490633)) (node (lf 4228309031) (lf 8265123213309972791320) (lf 4228309031) (lf 4228309031)) (node (lf 52232641372183) (lf 8634058111277509328950) (lf 52232641372183) (lf 52232641372183)) (node (lf 2040053) (lf 5903651732698609958920) (lf 2040053) (lf 2040053)))) (node (node (node (lf 13221798021) (lf 3227925) (lf 7010555462912068419604) (lf 13221798021)) (node (lf 123705863938201) (lf 1116991671687872523) (lf 123705863938201) (lf 123705863938201)) (node (lf 8338874188302428700867) (lf 1026919677798285352) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14967070935) (lf 9150666042126304673878) (lf 14967070935) (lf 14967070935))) (node (node (lf 1695879) (lf 3227975) (lf 7453376400973216923670) (lf 1695879)) (node (lf 22542605918217) (lf 1026940568519524363) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410416439491) (lf 9150395803058917769260) (lf 120410416439491) (lf 120410416439491)) (node (lf 16577781959) (lf 1103496267310956556) (lf 16577781959) (lf 16577781959))) (node (node (lf 117110136348821) (lf 3342703) (lf 7674728328156437577760) (lf 117110136348821)) (node (lf 11879702695) (lf 8264916047727113371672) (lf 11879702695) (lf 11879702695)) (node (lf 132505178595533) (lf 8855401024664405458996) (lf 132505178595533) (lf 132505178595533)) (node (lf 8855513644349823500462) (lf 1103500667102363686) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 102815008792731) (lf 1080949679992307723) (lf 8781587032269226901566) (lf 102815008792731)) (node (lf 1107989974220062870) (lf 9150638986443679940632) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9076798001593970114710) (lf 8043735281518988918842) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023607) (lf 7453277314084833198088) (lf 2023607) (lf 2023607)))) (node (node (node (lf 9740061028098951421958) (lf 3391773) (lf 6125012669280108625942) (lf 9740061028098951421958)) (node (lf 12013838499) (lf 981886982677020730) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311491) (lf 918836583665713192) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025179297) (lf 9150666047623862812768) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 11879456909) (lf 3244369) (lf 7969714100451206758426) (lf 11879456909)) (node (lf 129204361732267) (lf 1117015860944044043) (lf 129204361732267) (lf 129204361732267)) (node (lf 1495237412451287052) (lf 8265105209906579554348) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 136355549855972) (lf 1103490770289606676) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 100615985504407) (lf 3424633) (lf 8191120070829955956772) (lf 100615985504407)) (node (lf 132503030833297) (lf 7896026202248525037592) (lf 132503030833297) (lf 132503030833297)) (node (lf 5839167571) (lf 9150611980239078457396) (lf 5839167571) (lf 5839167571)) (node (lf 9445818464107209818288) (lf 1103500669115629636) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 18143888236557) (lf 125351036780555) (lf 8781650087062056714310) (lf 18143888236557)) (node (lf 8120606761) (lf 7822230220953321111580) (lf 8120606761) (lf 8120606761)) (node (lf 136903762043093) (lf 8855464078357723643962) (lf 136903762043093) (lf 136903762043093)) (node (lf 17249001711) (lf 7305604284502109274124) (lf 17249001711) (lf 17249001711))))) (node (node (node (node (lf 1335429) (lf 17248952545) (lf 7674611223571009454092) (lf 1335429)) (node (lf 2080595991) (lf 1035922479140667403) (lf 2080595991) (lf 2080595991)) (node (lf 4228341815) (lf 9150548916650155622428) (lf 4228341815) (lf 4228341815)) (node (lf 52232909840411) (lf 8412679184486756958292) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 112711552868493) (lf 3440941) (lf 6494001593950499291158) (lf 112711552868493)) (node (lf 125905692565667) (lf 963886877550231636) (lf 125905692565667) (lf 125905692565667)) (node (lf 14430101703) (lf 1117009263874179112) (lf 14430101703) (lf 14430101703)) (node (lf 15504007331) (lf 1103486371437723656) (lf 15504007331) (lf 15504007331))) (node (node (lf 14161207443) (lf 3490139) (lf 7305793443383040573466) (lf 14161207443)) (node (lf 1351106279510458380) (lf 1117024658312331376) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7449747535) (lf 8855256909476329340980) (lf 7449747535) (lf 7449747535)) (node (lf 16175177963) (lf 1103500666297057306) (lf 16175177963) (lf 16175177963))) (node (node (lf 2214797321) (lf 810731499300257803) (lf 7674737340853250474026) (lf 2214797321)) (node (lf 12550824099) (lf 8265096191712208519192) (lf 12550824099) (lf 12550824099)) (node (lf 119311307530389) (lf 8412670160794827784246) (lf 119311307530389) (lf 119311307530389)) (node (lf 2023651) (lf 6051207670890045292552) (lf 2023651) (lf 2023651)))) (node (node (node (lf 4630585349) (lf 3178765) (lf 7010438369321756573716) (lf 4630585349)) (node (lf 8191210140627843104918) (lf 981883680853491723) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1597507) (lf 963864884028997672) (lf 1597507) (lf 1597507)) (node (lf 53332690034719) (lf 8855491114249139077204) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 647215) (lf 3350935) (lf 8191147084731138834454) (lf 647215)) (node (lf 88859811120685952419553286) (lf 1117009264881107028) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 972891882010476680) (lf 1117018059967332392) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 1892455) (lf 1103472078054785036) (lf 1892455) (lf 1892455))) (node (node (lf 117108257235091) (lf 3408231) (lf 7674593220167616217120) (lf 117108257235091)) (node (lf 1062946280693858444) (lf 963853888912687128) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040845519) (lf 8043735278220454035508) (lf 16040845519) (lf 16040845519)) (node (lf 132507192090855) (lf 1103486373316771876) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 972861642219094152) (lf 1116976279532273688) (lf 7969903263730184568880) (lf 972861642219094152)) (node (lf 7986405399) (lf 9150566928849641881624) (lf 7986405399) (lf 7986405399)) (node (lf 122610110882003) (lf 8634085132875273601078) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023543) (lf 6125057697579801018376) (lf 2023543) (lf 2023543)))) (node (node (node (lf 188423) (lf 3227927) (lf 7969849205141493235732) (lf 188423)) (node (lf 1008894837821505688) (lf 954863185621057590) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 55531042021443) (lf 1116991671687872552) (lf 55531042021443) (lf 55531042021443)) (node (lf 14967038159) (lf 8486529214475047567450) (lf 14967038159) (lf 14967038159))) (node (node (lf 7600842271574581133446) (lf 3162443) (lf 7969903249436533407766) (lf 7600842271574581133446)) (node (lf 3288670245) (lf 1053962166686400523) (lf 3288670245) (lf 3288670245)) (node (lf 8043708269824413548682) (lf 8264961094718503436332) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 135805726941351) (lf 1103464382010146836) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 7822230220957885309074) (lf 3457393) (lf 7674755349754201849888) (lf 7822230220957885309074)) (node (lf 12819226795) (lf 7527082313574408159256) (lf 12819226795) (lf 12819226795)) (node (lf 15101206733) (lf 8486484157588052852788) (lf 15101206733) (lf 15101206733)) (node (lf 202317723713584) (lf 909820591472197674) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 120409073885339) (lf 98965106622504) (lf 7969903274725300846660) (lf 120409073885339)) (node (lf 3691421721) (lf 819740897712603164) (lf 3691421721) (lf 3691421721)) (node (lf 48934106603545) (lf 9150539925943575281722) (lf 48934106603545) (lf 48934106603545)) (node (lf 2039929) (lf 7674737322161552801800) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1138699) (lf 3522845) (lf 7305604289999667413014) (lf 1138699)) (node (lf 15235080355) (lf 1053944574500093963) (lf 15235080355) (lf 15235080355)) (node (lf 13758931077) (lf 1008908577555300392) (lf 13758931077) (lf 13758931077)) (node (lf 141302345375905) (lf 9150639029324633423974) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 14026940553) (lf 3375445) (lf 7453223280784909303834) (lf 14026940553)) (node (lf 102816082649251) (lf 1053967666459263076) (lf 102816082649251) (lf 102816082649251)) (node (lf 130305886871749) (lf 9150566939844758159404) (lf 130305886871749) (lf 130305886871749)) (node (lf 13355992209000575549514) (lf 1103500665894404116) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 6715326495144419672198) (lf 3187075) (lf 7674611237864660615206) (lf 6715326495144419672198)) (node (lf 1080961229026328720) (lf 8486322012608304431128) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14698586323) (lf 9150639001836842729524) (lf 14698586323) (lf 14698586323)) (node (lf 958515) (lf 1103500669518282826) (lf 958515) (lf 958515))) (node (node (lf 1279039888305635340) (lf 131948911853579) (lf 8781623067663315697738) (lf 1279039888305635340)) (node (lf 991257) (lf 8633886960198017777692) (lf 991257) (lf 991257)) (node (lf 123709622509721) (lf 9150639005135377612858) (lf 123709622509721) (lf 123709622509721)) (node (lf 17248936127) (lf 8191048000041778364428) (lf 17248936127) (lf 17248936127)))))) (node (node (node (node (node (lf 286725) (lf 16040845503) (lf 7674566187574735667212) (lf 286725)) (node (lf 86322065875085) (lf 819749693805658123) (lf 86322065875085) (lf 86322065875085)) (node (lf 11585104751532957843482) (lf 8633895967397272535068) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 136904298930389) (lf 9150539935839179931724) (lf 136904298930389) (lf 136904298930389))) (node (node (lf 1155211) (lf 3309861) (lf 6272613643467817746454) (lf 1155211)) (node (lf 55528088969251) (lf 1116994971498381370) (lf 55528088969251) (lf 55528088969251)) (node (lf 117111747289221) (lf 1008918473160097832) (lf 117111747289221) (lf 117111747289221)) (node (lf 1153045214162190496) (lf 134701181263908) (lf 1153045214162190496) (lf 1153045214162190496))) (node (node (lf 1204243) (lf 3539285) (lf 7453250302382673575962) (lf 1204243)) (node (lf 8633859947400709554314) (lf 1053968763756265483) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130306155323533) (lf 9150620983040286703660) (lf 130306155323533) (lf 130306155323533)) (node (lf 131407546245291) (lf 1103472078725873686) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1253401) (lf 3441021) (lf 7453340380972290916390) (lf 1253401)) (node (lf 3959857203) (lf 8043618169236979400728) (lf 3959857203) (lf 3959857203)) (node (lf 14430134419) (lf 9150422830154240180278) (lf 14430134419) (lf 14430134419)) (node (lf 1007715) (lf 1103503968455868496) (lf 1007715) (lf 1007715)))) (node (node (node (lf 1597575) (lf 3260675) (lf 7969786150348663422988) (lf 1597575)) (node (lf 6375858207) (lf 1116987274916986924) (lf 6375858207) (lf 6375858207)) (node (lf 12819325111) (lf 8486529180390187106332) (lf 12819325111) (lf 12819325111)) (node (lf 104576584825607806998102042) (lf 8634058127770183745620) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 6346382602072256233604) (lf 3375413) (lf 7674593214670058078230) (lf 6346382602072256233604)) (node (lf 125906229436549) (lf 1008922871206674443) (lf 125906229436549) (lf 125906229436549)) (node (lf 1630405) (lf 1117010363385823272) (lf 1630405) (lf 1630405)) (node (lf 55531981545509) (lf 1103500665089097736) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 46732801122323) (lf 3473761) (lf 7969885237237047148570) (lf 46732801122323)) (node (lf 95119232770189) (lf 8412417942723020161048) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731143) (lf 8264979113515059462196) (lf 7449731143) (lf 7449731143)) (node (lf 16175177933) (lf 1103489671583268896) (lf 16175177933) (lf 16175177933))) (node (node (lf 84122774184073) (lf 981868290710913048) (lf 8781623050071129653290) (lf 84122774184073)) (node (lf 99517816152213) (lf 9150539907251877609496) (lf 99517816152213) (lf 99517816152213)) (node (lf 9002984002601856041108) (lf 8265105215404137693238) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1728691) (lf 7231799291609604079624) (lf 1728691) (lf 1728691)))) (node (node (node (lf 10000343173) (lf 3211535) (lf 6493974571253223391252) (lf 10000343173)) (node (lf 6509830173) (lf 1026919680415924276) (lf 6509830173) (lf 6509830173)) (node (lf 14161584323) (lf 819754091852234792) (lf 14161584323) (lf 14161584323)) (node (lf 123710025195679) (lf 8412724221582542372950) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 1433745) (lf 3547567) (lf 7969849206241004863510) (lf 1433745)) (node (lf 819750800901554310) (lf 1008923973604081750) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99740291233317385788735498) (lf 6715425585324827770924) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13208400238163494748198) (lf 792710508485935116) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 99516339658901) (lf 3441003) (lf 7969786161343779700768) (lf 99516339658901)) (node (lf 3154468903) (lf 1053925882802274328) (lf 3154468903) (lf 3154468903)) (node (lf 62127843418129) (lf 8855392017465150701620) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175194319) (lf 1103496268921569316) (lf 16175194319) (lf 16175194319))) (node (node (lf 32437539397651) (lf 963856091224653852) (lf 7674728344649111994430) (lf 32437539397651)) (node (lf 135802505322663) (lf 9150593950447406153752) (lf 135802505322663) (lf 135802505322663)) (node (lf 122609976631447) (lf 9150620988537844842550) (lf 122609976631447) (lf 122609976631447)) (node (lf 7986798647) (lf 6272640657369000624136) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1368199) (lf 3522841) (lf 8781541973183208931348) (lf 1368199)) (node (lf 2617548835) (lf 1008906381418037302) (lf 2617548835) (lf 2617548835)) (node (lf 11953940561512599404548) (lf 981884780365135912) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 53332690018337) (lf 8855491117547673960538) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 2214731785) (lf 3391821) (lf 8781623039076013375510) (lf 2214731785)) (node (lf 1400875) (lf 1026943867054456843) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 9150503889449974857772) (lf 1679437) (lf 1679437)) (node (lf 1892581) (lf 1103473178103300116) (lf 1892581) (lf 1892581))) (node (node (lf 47832447000599) (lf 3391859) (lf 8781623044573571514400) (lf 47832447000599)) (node (lf 1450033) (lf 8412526029114077249560) (lf 1450033) (lf 1450033)) (node (lf 132505178579089) (lf 8486511179185817124916) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507192107217) (lf 1103500667773452336) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 6862900449933387776138) (lf 112155286634507) (lf 7674755370644922777670) (lf 6862900449933387776138)) (node (lf 3691323417) (lf 1116978477548240924) (lf 3691323417) (lf 3691323417)) (node (lf 53332287332377) (lf 8486484160886587736122) (lf 53332287332377) (lf 53332287332377)) (node (lf 1007707) (lf 7231799293808627335180) (lf 1007707) (lf 1007707))))) (node (node (node (node (lf 286739) (lf 140753462083774) (lf 7969732107153134878732) (lf 286739)) (node (lf 87971467575436) (lf 954857684640038923) (lf 87971467575436) (lf 87971467575436)) (node (lf 105015911211163) (lf 8633913981795782049820) (lf 105015911211163) (lf 105015911211163)) (node (lf 136903762026649) (lf 9150566957436944203852) (lf 136903762026649) (lf 136903762026649))) (node (node (lf 1155085) (lf 3408169) (lf 7305631311597431685142) (lf 1155085)) (node (lf 55528088969221) (lf 1035940071326973963) (lf 55528088969221) (lf 55528088969221)) (node (lf 1630279) (lf 963886874261880872) (lf 1630279) (lf 1630279)) (node (lf 7181492323) (lf 1103464381204840456) (lf 7181492323) (lf 7181492323))) (node (node (lf 1812127763) (lf 3490135) (lf 8781415875692177211418) (lf 1812127763)) (node (lf 1417261) (lf 1080992560946429963) (lf 1417261) (lf 1417261)) (node (lf 1062963875027697804) (lf 7822239241346715402292) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 131407411765419) (lf 1103472078994309146) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 48930482233367) (lf 3383707) (lf 7231916403891613597738) (lf 48930482233367)) (node (lf 12282405043) (lf 8043699234030272217112) (lf 12282405043) (lf 12282405043)) (node (lf 1744981) (lf 8265060179407863906358) (lf 1744981) (lf 1744981)) (node (lf 811059) (lf 5534689829625983565832) (lf 811059) (lf 811059)))) (node (node (node (lf 1335443) (lf 3383707) (lf 7969930265536739541004) (lf 1335443)) (node (lf 14966595743) (lf 837768496066019380) (lf 14966595743) (lf 14966595743)) (node (lf 12819292319) (lf 9150638988642703196188) (lf 12819292319) (lf 12819292319)) (node (lf 120410684874907) (lf 8634085149367948017748) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 7527046286980775231620) (lf 3522869) (lf 6494019608349008805910) (lf 7527046286980775231620)) (node (lf 1026919682161262724) (lf 1035944469373550603) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1712325) (lf 1080983764853276712) (lf 1712325) (lf 1712325)) (node (lf 1603345245796859940) (lf 1103463281961631756) (lf 1603345245796859940) (lf 1603345245796859940))) (node (node (lf 46732801187861) (lf 3375461) (lf 8781559990880253329434) (lf 46732801187861)) (node (lf 130304007577765) (lf 9150287705672744402968) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966989007) (lf 7822338320538517733428) (lf 14966989007) (lf 14966989007)) (node (lf 15906480301) (lf 972865488697360416) (lf 15906480301) (lf 15906480301))) (node (node (lf 119307280507017) (lf 1026904286984699928) (lf 8781505959779352690736) (lf 119307280507017)) (node (lf 134152566636692) (lf 8634040080386325397528) (lf 134152566636692) (lf 134152566636692)) (node (lf 52232775721031) (lf 9150548930943806783542) (lf 52232775721031) (lf 52232775721031)) (node (lf 958565) (lf 7969669054559328321544) (lf 958565) (lf 958565)))) (node (node (node (lf 13221601413) (lf 3326223) (lf 8191075026037589147668) (lf 13221601413)) (node (lf 123705863954589) (lf 1080962874132037643) (lf 123705863954589) (lf 123705863954589)) (node (lf 15235342531) (lf 963869282075574312) (lf 15235342531) (lf 15235342531)) (node (lf 15101321423) (lf 9150611998930776129622) (lf 15101321423) (lf 15101321423))) (node (node (lf 1695883) (lf 3260741) (lf 7453367393773962166294) (lf 1695883)) (node (lf 8486322024707295297670) (lf 1117010364392734806) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410282221763) (lf 8264952087519248678956) (lf 120410282221763) (lf 120410282221763)) (node (lf 16577847527) (lf 1103490769752735756) (lf 16577847527) (lf 16577847527))) (node (node (lf 117110136316053) (lf 3162479) (lf 7969849211738563002400) (lf 117110136316053)) (node (lf 7449468967) (lf 6715389545532692463640) (lf 7449468967) (lf 7449468967)) (node (lf 12396716473473078771728) (lf 8412679166894570913844) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16040943791) (lf 792724801734443046) (lf 16040943791) (lf 16040943791))) (node (node (lf 85232590831888008332066826) (lf 1035913683047514123) (lf 7969885257028256448574) (lf 85232590831888008332066826)) (node (lf 1107989974220161190) (lf 9150611964845915668504) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9076798002144061571222) (lf 7822338323837052616762) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130743) (lf 7969741112153366380552) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 9739988966106397196292) (lf 3293467) (lf 8191327227616722354196) (lf 9739988966106397196292)) (node (lf 2886000675) (lf 1116992771199516683) (lf 2886000675) (lf 2886000675)) (node (lf 14295802051) (lf 1053942375476805672) (lf 14295802051) (lf 14295802051)) (node (lf 1585320401457315872) (lf 9150621011627589025888) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 5436219409) (lf 3539277) (lf 7010483408616565243930) (lf 5436219409)) (node (lf 90068884478223274941366282) (lf 1053965465221333003) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388872717) (lf 8634031084182186917932) (lf 44535388872717) (lf 44535388872717)) (node (lf 1974501) (lf 855765300913094676) (lf 1974501) (lf 1974501))) (node (node (lf 84023517546408279848181766) (lf 3252619) (lf 7969741127546529169444) (lf 84023517546408279848181766)) (node (lf 7583703081) (lf 9150395792063801491480) (lf 7583703081) (lf 7583703081)) (node (lf 132506252353681) (lf 8486529193584326639668) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175177905) (lf 972881981371777086) (lf 16175177905) (lf 16175177905))) (node (node (lf 8043618172539877081226) (lf 119852807553035) (lf 8191291226307494019142) (lf 8043618172539877081226)) (node (lf 434201) (lf 9150359765465805717532) (lf 434201) (lf 434201)) (node (lf 12691900407449987481624) (lf 8634085135074296856634) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 2105581) (lf 7969669056758351577100) (lf 2105581) (lf 2105581))))) (node (node (node (node (lf 1106053) (lf 2105569) (lf 6494019602851450667020) (lf 1106053)) (node (lf 2214846491) (lf 1008900883591462956) (lf 2214846491) (lf 2214846491)) (node (lf 104466155389082) (lf 8486457122796149047324) (lf 104466155389082) (lf 104466155389082)) (node (lf 16711884953) (lf 9150639015030982262860) (lf 16711884953) (lf 16711884953))) (node (node (lf 81000834017446539126980612) (lf 3326251) (lf 8781370837496880168982) (lf 81000834017446539126980612)) (node (lf 88255274378863047984037892) (lf 1080976070084001868) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027736550504854511622) (lf 1035944469373550632) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15369789603) (lf 1103473177297993736) (lf 15369789603) (lf 15369789603))) (node (node (lf 14161191059) (lf 3391835) (lf 7674638252865355120666) (lf 14161191059)) (node (lf 26941055082509) (lf 1117021359777448042) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465227) (lf 8412535051706494795828) (lf 5436465227) (lf 5436465227)) (node (lf 1071986469458493610) (lf 909811794976522266) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1677893641) (lf 774702701744422923) (lf 7305793452179133595690) (lf 1677893641)) (node (lf 12550856883) (lf 9150503878454858579992) (lf 12550856883) (lf 12550856883)) (node (lf 12544308436063486623764) (lf 7896161326730020814902) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2007267) (lf 7969660047360073564168) (lf 2007267) (lf 2007267)))) (node (node (node (lf 872488965) (lf 3260681) (lf 5903633724897170210836) (lf 872488965)) (node (lf 12819095703) (lf 963869285364187188) (lf 12819095703) (lf 12819095703)) (node (lf 4228259873) (lf 837764092583575592) (lf 4228259873) (lf 4228259873)) (node (lf 120410617757850) (lf 8855464092651374805076) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 647179) (lf 3506491) (lf 7453277321781414592534) (lf 647179)) (node (lf 56628540153895) (lf 1080980467862077524) (lf 56628540153895) (lf 56628540153895)) (node (lf 1777873) (lf 1080987063388209192) (lf 1777873) (lf 1777873)) (node (lf 15906676901) (lf 720652914045222924) (lf 15906676901) (lf 15906676901))) (node (node (lf 83418980840614172431630340) (lf 3506533) (lf 8191327230915257237530) (lf 83418980840614172431630340)) (node (lf 1062946280693907620) (lf 837753097467265048) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16040714443) (lf 8633995059783214399540) (lf 16040714443) (lf 16040714443)) (node (lf 62129856897071) (lf 1103475378200330276) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 720660063086346376) (lf 1053925882802143243) (lf 7969885249331675054128) (lf 720660063086346376)) (node (lf 4228309015) (lf 8412697165899917639704) (lf 4228309015) (lf 4228309015)) (node (lf 65427317907479) (lf 8855419040162426601526) (lf 65427317907479) (lf 65427317907479)) (node (lf 2007269) (lf 6272586614173472079880) (lf 2007269) (lf 2007269)))) (node (node (node (lf 7231862348606289805445) (lf 3277077) (lf 7231916391796985692180) (lf 7231862348606289805445)) (node (lf 123705863938193) (lf 1116991672963498036) (lf 123705863938193) (lf 123705863938193)) (node (lf 1613893) (lf 1035926877187244072) (lf 1613893) (lf 1613893)) (node (lf 122610245099679) (lf 8634085152666482901082) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 1433759) (lf 3260743) (lf 7674737329858134196246) (lf 1433759)) (node (lf 3288670247) (lf 1026940571136852058) (lf 3288670247) (lf 3288670247)) (node (lf 129206509461699) (lf 6863008545114027376684) (lf 129206509461699) (lf 129206509461699)) (node (lf 16577781927) (lf 1103500665357533196) (lf 16577781927) (lf 16577781927))) (node (node (lf 117110136283269) (lf 3375473) (lf 8781532972581023940640) (lf 117110136283269)) (node (lf 12819243183) (lf 9150359763266782461976) (lf 12819243183) (lf 12819243183)) (node (lf 15101206735) (lf 9150548929844295155764) (lf 15101206735) (lf 15101206735)) (node (lf 1974385) (lf 972868787232243750) (lf 1974385) (lf 1974385))) (node (node (lf 120407194837147) (lf 1116978478555529244) (lf 8781623061066245931070) (lf 120407194837147)) (node (lf 9076653868811560468630) (lf 9150666008041444212760) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777753) (lf 8265096210403906191418) (lf 1777753) (lf 1777753)) (node (lf 16577781975) (lf 7674638242969750470664) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 10268778629) (lf 3440925) (lf 6493947550754970746902) (lf 10268778629)) (node (lf 15235063971) (lf 1026922976333217803) (lf 15235063971) (lf 15235063971)) (node (lf 125908377182403) (lf 954865381221548072) (lf 125908377182403) (lf 125908377182403)) (node (lf 123710025113761) (lf 9150621013826612281444) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 14026940557) (lf 3260753) (lf 8191075029336124031002) (lf 14026940557)) (node (lf 102815948431523) (lf 1117015862219309152) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912724082885) (lf 9150548925446248644652) (lf 114912724082885) (lf 114912724082885)) (node (lf 1925227) (lf 1103492969312894996) (lf 1925227) (lf 1925227))) (node (node (lf 118208171548823) (lf 3449251) (lf 7453277329477995986980) (lf 118208171548823)) (node (lf 97318457409680) (lf 8043600154838469885976) (lf 97318457409680) (lf 97318457409680)) (node (lf 6107603027) (lf 8634112153373526245428) (lf 6107603027) (lf 6107603027)) (node (lf 974965) (lf 1103512763743715396) (lf 974965) (lf 974965))) (node (node (lf 15944730714125) (lf 125353654517800) (lf 7969930299621600002122) (lf 15944730714125)) (node (lf 8120606745) (lf 8264952078723155656732) (lf 8120606745) (lf 8120606745)) (node (lf 119311441764505) (lf 9150611983537613340730) (lf 119311441764505) (lf 119311441764505)) (node (lf 17249001695) (lf 7453178237092054122508) (lf 17249001695) (lf 17249001695))))) (node (node (node (node (lf 1597573) (lf 3162371) (lf 7969759128750899150860) (lf 1597573)) (node (lf 4228112411) (lf 1053936877918584843) (lf 4228112411) (lf 4228112411)) (node (lf 4228341807) (lf 9150566931048665137180) (lf 4228341807) (lf 4228341807)) (node (lf 12765696389844703002698) (lf 8634040113371674230868) (lf 12765696389844703002698) (lf 12765696389844703002698))) (node (node (lf 95118293049477) (lf 3457325) (lf 7010510428015306260502) (lf 95118293049477)) (node (lf 125906229436579) (lf 963886877818667092) (lf 125906229436579) (lf 125906229436579)) (node (lf 15503843527) (lf 1008923970718318632) (lf 15503843527) (lf 15503843527)) (node (lf 15772442819) (lf 1103489669972656136) (lf 15772442819) (lf 15772442819))) (node (node (lf 12013756563) (lf 3539291) (lf 7674728324857902694426) (lf 12013756563)) (node (lf 1351104630041640972) (lf 702645107438092312) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5302214727) (lf 9150404814656219037748) (lf 5302214727) (lf 5302214727)) (node (lf 15906726117) (lf 1103472079396962336) (lf 15906726117) (lf 15906726117))) (node (node (lf 5972959257) (lf 819738704125280280) (lf 7969885246033140170794) (lf 5972959257)) (node (lf 12550824083) (lf 8412670144302153367576) (lf 12550824083) (lf 12550824083)) (node (lf 117112149942421) (lf 8486457137089800208438) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023635) (lf 6124994647185017716744) (lf 2023635) (lf 2023635)))) (node (node (node (lf 4630618117) (lf 3195149) (lf 7231799298206673846292) (lf 4630618117)) (node (lf 1318945) (lf 1008905281637974068) (lf 1318945) (lf 1318945)) (node (lf 4765294659) (lf 981879282806915112) (lf 4765294659) (lf 4765294659)) (node (lf 53332690001951) (lf 9150639019429028773972) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 81605370723245044590002182) (lf 3375425) (lf 8781442895090918227990) (lf 81605370723245044590002182)) (node (lf 88859811120685952352403462) (lf 1117009263874179083) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 1117019159478976552) (lf 1663051) (lf 1663051)) (node (lf 61029808136231) (lf 1103473177566429196) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 99516339626131) (lf 3424615) (lf 7969741125347505913888) (lf 99516339626131)) (node (lf 1433647) (lf 981868287690604568) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125297862) (lf 8265096207105371308084) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194347) (lf 1103489671851704356) (lf 16175194347) (lf 16175194347))) (node (node (lf 972865490711134344) (lf 1116976279800709144) (lf 7969930285327948841008) (lf 972865490711134344)) (node (lf 105015642841255) (lf 8412724187497681911832) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311441748119) (lf 9150593966940080570422) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147495) (lf 6493992579054663139336) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 319495) (lf 3277079) (lf 8781505944386189901844) (lf 319495)) (node (lf 1008894837821505680) (lf 954863185889493046) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 55531042086981) (lf 837769590141796392) (lf 55531042086981) (lf 55531042086981)) (node (lf 14967038111) (lf 8634103167064992415834) (lf 14967038111) (lf 14967038111))) (node (node (lf 1140957193) (lf 3195211) (lf 7969930271034297679894) (lf 1140957193)) (node (lf 26940786647049) (lf 1080983766396960858) (lf 26940786647049) (lf 26940786647049)) (node (lf 8634004080183119200394) (lf 8412535047308448284716) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407143297191) (lf 1103466581033435156) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7822230218758660702340) (lf 3482023) (lf 8781559994178788212768) (lf 7822230218758660702340)) (node (lf 16040452267) (lf 7822230218754297856024) (lf 16040452267) (lf 16040452267)) (node (lf 16174948557) (lf 8634058110177997701172) (lf 16174948557) (lf 16174948557)) (node (lf 1657386792661942320) (lf 1103496269324222506) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 102815008776339) (lf 98959536488459) (lf 7969930296323065118788) (lf 102815008776339)) (node (lf 8120623157) (lf 918820090991149084) (lf 8120623157) (lf 8120623157)) (node (lf 66526963769431) (lf 8265105217603160948794) (lf 66526963769431) (lf 66526963769431)) (node (lf 1693419988264583256) (lf 7969930263337716285448) (lf 1693419988264583256) (lf 1693419988264583256)))) (node (node (node (lf 106507) (lf 3244321) (lf 7674539171474529533974) (lf 106507)) (node (lf 12013887651) (lf 1053944576715079738) (lf 12013887651) (lf 12013887651)) (node (lf 15369674949) (lf 1053944574500093992) (lf 15369674949) (lf 15369674949)) (node (lf 1153045214564909264) (lf 9150666053121420951658) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 11879587985) (lf 3391829) (lf 6494001596149522546714) (lf 11879587985)) (node (lf 129204361715875) (lf 1080989262411497483) (lf 129204361715875) (lf 129204361715875)) (node (lf 112713566560397) (lf 8412724198492798189612) (lf 112713566560397) (lf 112713566560397)) (node (lf 13355992209000575549482) (lf 1103503964429336596) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 7895918115861830975622) (lf 3219847) (lf 7453277330577507614758) (lf 7895918115861830975622)) (node (lf 131953275027600) (lf 8633895965198249279512) (lf 131953275027600) (lf 131953275027600)) (node (lf 14295916739) (lf 9150666023434607001652) (lf 14295916739) (lf 14295916739)) (node (lf 1007735) (lf 1103503968053215306) (lf 1007735) (lf 1007735))) (node (node (lf 1279038238836817932) (lf 136348502523944) (lf 8191327260602071187536) (lf 1279038238836817932)) (node (lf 1531963) (lf 8855247889082935050268) (lf 1531963) (lf 1531963)) (node (lf 16711885015) (lf 9150666026733141884986) (lf 16711885015) (lf 16711885015)) (node (lf 17248805055) (lf 8781343810401557757964) (lf 17248805055) (lf 17248805055)))))) (node (node (node (node (node (lf 548869) (lf 140753999085790) (lf 7969714092754625363980) (lf 548869)) (node (lf 88521223348365) (lf 819749699509993516) (lf 88521223348365) (lf 88521223348365)) (node (lf 11585104749883086422042) (lf 9150404801462079504412) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123709622493337) (lf 8265105227498765598796) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 1269899) (lf 3162407) (lf 6493974572352735019030) (lf 1269899)) (node (lf 29140078370853) (lf 981896878013235276) (lf 29140078370853) (lf 29140078370853)) (node (lf 125907840311429) (lf 1053954470104891432) (lf 125907840311429) (lf 125907840311429)) (node (lf 1859683) (lf 134701583917098) (lf 1859683) (lf 1859683))) (node (node (lf 1543675923) (lf 3359063) (lf 7674611231267590848538) (lf 1543675923)) (node (lf 8633913991695816810634) (lf 1080990361923141643) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 130305886822541) (lf 9150638997438796218412) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307900137643) (lf 1103475377260806166) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 18143619768341) (lf 3473789) (lf 7969849215037097885734) (lf 18143619768341)) (node (lf 3557187603) (lf 8264979098121896673304) (lf 3557187603) (lf 3557187603)) (node (lf 14698569923) (lf 7822338321638029361206) (lf 14698569923) (lf 14698569923)) (node (lf 1007699) (lf 1103512764549021776) (lf 1007699) (lf 1007699)))) (node (node (node (lf 1204363) (lf 3318163) (lf 7674737324360576057356) (lf 1204363)) (node (lf 10805829787) (lf 819754097288069172) (lf 10805829787) (lf 10805829787)) (node (lf 12819325103) (lf 8855464061865049227292) (lf 12819325103) (lf 12819325103)) (node (lf 122610245066955) (lf 9150566961834990714964) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 7526974222789667537028) (lf 3424565) (lf 7969741119849947774998) (lf 7526974222789667537028)) (node (lf 810742502000967812) (lf 1008922874092453972) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1712327) (lf 1008926169741606952) (lf 1712327) (lf 1712327)) (node (lf 1603345245797105732) (lf 972852294557827080) (lf 1603345245797105732) (lf 1603345245797105732))) (node (node (lf 29139004497941) (lf 3490145) (lf 8191246166121964421146) (lf 29139004497941)) (node (lf 130303739125925) (lf 8486204919017992585240) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449862223) (lf 8412553066105004310580) (lf 7449862223) (lf 7449862223)) (node (lf 16175177901) (lf 1103496268653133856) (lf 16175177901) (lf 16175177901))) (node (node (lf 119307280507029) (lf 981868290979348504) (lf 7231979457584931782704) (lf 119307280507029)) (node (lf 134152566751396) (lf 8265105198911463276568) (lf 134152566751396) (lf 134152566751396)) (node (lf 1098995421161226388) (lf 8412679167994082541622) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1108019663920054450) (lf 7305586267904576503816) (lf 1108019663920054450) (lf 1108019663920054450)))) (node (node (node (lf 11074084997) (lf 3244303) (lf 7010483405318030360596) (lf 11074084997)) (node (lf 6509830169) (lf 1035926877187244043) (lf 6509830169) (lf 6509830169)) (node (lf 15235326147) (lf 837768490630152232) (lf 15235326147) (lf 15235326147)) (node (lf 123710025162959) (lf 8634085150467459645526) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 1695889) (lf 3178821) (lf 8191210135125922136086) (lf 1695889)) (node (lf 1035923583015338118) (lf 1035945568885194763) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 113813212455107) (lf 7822230229749414133804) (lf 113813212455107) (lf 113813212455107)) (node (lf 16040911075) (lf 855760902866583564) (lf 16040911075) (lf 16040911075))) (node (node (lf 117108525703317) (lf 3457387) (lf 8191147090228696973344) (lf 117108525703317)) (node (lf 4228243499) (lf 1080947480969150488) (lf 4228243499) (lf 4228243499)) (node (lf 62128917192721) (lf 9150539922645040398388) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194287) (lf 1103500666968145956) (lf 16175194287) (lf 16175194287))) (node (node (lf 50029725442067) (lf 1008892087498440732) (lf 7969876249829001691198) (lf 50029725442067)) (node (lf 135802505322647) (lf 8486529178191163850776) (lf 135802505322647) (lf 135802505322647)) (node (lf 118211661586583) (lf 8855491097756464660534) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986667575) (lf 6494001586253917896712) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1630343) (lf 3162395) (lf 8781559987581718446100) (lf 1630343)) (node (lf 2885984291) (lf 1035927976698888203) (lf 2885984291) (lf 2885984291)) (node (lf 11953940565910645915652) (lf 1008906378532012072) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 53332689952801) (lf 9150639022727563657306) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 5435957257) (lf 3440973) (lf 8781650060673777647638) (lf 5435957257)) (node (lf 58826892337187) (lf 1026943869671735392) (lf 58826892337187) (lf 58826892337187)) (node (lf 44535388921925) (lf 7896161321232462676012) (lf 44535388921925) (lf 44535388921925)) (node (lf 1974503) (lf 1103475377126588436) (lf 1974503) (lf 1974503))) (node (node (lf 84022336846697872777953286) (lf 3424627) (lf 8781650066171335786528) (lf 84022336846697872777953286)) (node (lf 3288703017) (lf 8486313005409049673752) (lf 3288703017) (lf 3288703017)) (node (lf 16175079633) (lf 8634085131775761973300) (lf 16175079633) (lf 16175079633)) (node (lf 16175194289) (lf 972874284790382640) (lf 16175194289) (lf 16175194289))) (node (node (lf 8043492070650799079562) (lf 112159514787880) (lf 8191264204709729747014) (lf 8043492070650799079562)) (node (lf 8120623145) (lf 6641602571436743295004) (lf 8120623145) (lf 8120623145)) (node (lf 66526426865689) (lf 8634058113476532584506) (lf 66526426865689) (lf 66526426865689)) (node (lf 1007675) (lf 7305586270103599759372) (lf 1007675) (lf 1007675))))) (node (node (node (node (lf 548883) (lf 135255903944894) (lf 6272640659568023879692) (lf 548883)) (node (lf 86321998758028) (lf 963864887317676076) (lf 86321998758028) (lf 86321998758028)) (node (lf 102816351084699) (lf 9150422815860589019164) (lf 102816351084699) (lf 102816351084699)) (node (lf 16711950553) (lf 9150593979034708475980) (lf 16711950553) (lf 16711950553))) (node (node (lf 42334217805837) (lf 3162411) (lf 7674566193072293806102) (lf 42334217805837)) (node (lf 55528894341157) (lf 1053954470104891403) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027664488512300269574) (lf 981901273039798312) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15504023779) (lf 1103466580228128776) (lf 15504023779) (lf 15504023779))) (node (node (lf 10134659219) (lf 3277145) (lf 7231916395095520575514) (lf 10134659219)) (node (lf 26941055131685) (lf 1080992562758418538) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062962225558880396) (lf 7896026217641687826484) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 129207851638955) (lf 1103475377529241626) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1677910025) (lf 126452897726475) (lf 7305703380186586021930) (lf 1677910025)) (node (lf 12550840499) (lf 8265060162915189489688) (lf 12550840499) (lf 12550840499)) (node (lf 46734814781461) (lf 8412634131997808754742) (lf 46734814781461) (lf 46734814781461)) (node (lf 679987) (lf 5903624711100845686792) (lf 679987) (lf 679987)))) (node (node (node (lf 1597587) (lf 3178761) (lf 8191291194421656813580) (lf 1597587)) (node (lf 10671579287) (lf 918833285130780683) (lf 10671579287) (lf 10671579287)) (node (lf 860289795624386718) (lf 9150666010240467468316) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 122060489244874) (lf 8855446078252865290324) (lf 122060489244874) (lf 122060489244874))) (node (node (lf 139275) (lf 3359035) (lf 7010555464011580047382) (lf 139275)) (node (lf 8412526040113556504708) (lf 1053958870097805396) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14027366537) (lf 1117012562409111592) (lf 14027366537) (lf 14027366537)) (node (lf 15369789605) (lf 1103464381473275916) (lf 15369789605) (lf 15369789605))) (node (node (lf 46732801122309) (lf 3391845) (lf 7969930273233320935450) (lf 46732801122309)) (node (lf 130304007577741) (lf 774702701744554008) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040730831) (lf 7896125296833490157620) (lf 16040730831) (lf 16040730831)) (node (lf 8855504637150434525356) (lf 1103503965234642976) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 88520954912905) (lf 1026904284635267083) (lf 7453367408067613327408) (lf 88520954912905)) (node (lf 1499191) (lf 8855401009271242670104) (lf 1499191) (lf 1499191)) (node (lf 52232775720983) (lf 8265123229802647207990) (lf 52232775720983) (lf 52232775720983)) (node (lf 958549) (lf 8191029983444245594120) (lf 958549) (lf 958549)))) (node (node (node (lf 11074183301) (lf 3178773) (lf 8781370836397368541204) (lf 11074183301)) (node (lf 123705863954585) (lf 1116991671687872519) (lf 123705863954585) (lf 123705863954585)) (node (lf 14161633475) (lf 981883680853491752) (lf 14161633475) (lf 14161633475)) (node (lf 15101321375) (lf 9150621006130030886998) (lf 15101321375) (lf 15101321375))) (node (node (lf 1302663) (lf 3162439) (lf 7674728322658879438870) (lf 1302663)) (node (lf 26940786663461) (lf 1117010364661170262) (lf 26940786663461) (lf 26940786663461)) (node (lf 129206375243971) (lf 8412526040109193527340) (lf 129206375243971) (lf 129206375243971)) (node (lf 16040911047) (lf 1103492968776024076) (lf 16040911047) (lf 16040911047))) (node (node (lf 99516339626117) (lf 3285391) (lf 8191210140623480274976) (lf 99516339626117)) (node (lf 7449600047) (lf 7822194189957278826520) (lf 7449600047) (lf 7449600047)) (node (lf 14027448525) (lf 8486466143189543338036) (lf 14027448525) (lf 14027448525)) (node (lf 16040911055) (lf 1103489671985922086) (lf 16040911055) (lf 16040911055))) (node (node (lf 85232590957989897410068490) (lf 1053928083772227612) (lf 8781541996272953114686) (lf 85232590957989897410068490)) (node (lf 1107989974220161174) (lf 8855473066865280729112) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9076770979996205891734) (lf 8043699252721969889338) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023655) (lf 8781397851398063046664) (lf 2023655) (lf 2023655)))) (node (node (node (lf 9740061023700435124228) (lf 3326235) (lf 8781623037976501747732) (lf 9740061023700435124228)) (node (lf 11208532131) (lf 1116992772475125814) (lf 11208532131) (lf 11208532131)) (node (lf 15369543875) (lf 1080963973643681832) (lf 15369543875) (lf 15369543875)) (node (lf 1585320401457250336) (lf 8855491120846208843872) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 9731940489) (lf 3178833) (lf 7305631313796454940698) (lf 9731940489)) (node (lf 96218878664867) (lf 1080987064931844192) (lf 96218878664867) (lf 96218878664867)) (node (lf 1495239061920104516) (lf 9150539918246993887276) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2040037) (lf 1103486372243030036) (lf 2040037) (lf 2040037))) (node (node (lf 84023517546408279781031942) (lf 3375481) (lf 7453250307880231714852) (lf 84023517546408279781031942)) (node (lf 7583703057) (lf 7527091320773662916632) (lf 7583703057) (lf 7583703057)) (node (lf 8855446076609906966672) (lf 8634103146174271488052) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 17248952529) (lf 1103492972534120516) (lf 17248952529) (lf 17248952529))) (node (node (lf 1286173) (lf 123154362794024) (lf 8781587036667273412678) (lf 1286173)) (node (lf 991285) (lf 6715425576528734748700) (lf 991285) (lf 991285)) (node (lf 123709622509781) (lf 9150593969139103825978) (lf 123709622509781) (lf 123709622509781)) (node (lf 2007277) (lf 6125012663782550487052) (lf 2007277) (lf 2007277))))) (node (node (node (node (lf 1138821) (lf 17249018097) (lf 7305676342096147333132) (lf 1138821)) (node (lf 2214846487) (lf 1008900880973791243) (lf 2214846487) (lf 2214846487)) (node (lf 102816283967642) (lf 8634031075386093895708) (lf 102816283967642) (lf 102816283967642)) (node (lf 9150593986187843240088) (lf 9150666036628746534988) (lf 9150593986187843240088) (lf 9150593986187843240088))) (node (node (lf 95118293082253) (lf 3375405) (lf 6125057705276382412822) (lf 95118293082253)) (node (lf 88255274414891845003001860) (lf 1117004866834595916) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14430036163) (lf 1053958868151468072) (lf 14430036163) (lf 14430036163)) (node (lf 15772475619) (lf 1103475376321282056) (lf 15772475619) (lf 15772475619))) (node (node (lf 10403111059) (lf 3440987) (lf 7969786158045244817434) (lf 10403111059)) (node (lf 1351106279510458404) (lf 1117024658043895920) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5436465223) (lf 8486322028001467220020) (lf 5436465223) (lf 5436465223)) (node (lf 1062978719843958954) (lf 909811795379175450) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 48929945329673) (lf 774702708119928856) (lf 7674728333653995716650) (lf 48929945329673)) (node (lf 12282388643) (lf 7896161310237346398232) (lf 12282388643) (lf 12282388643)) (node (lf 12544308434414017740820) (lf 8043735279319965663286) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007251) (lf 5682272789415183171592) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1409359877) (lf 3293449) (lf 6124994653782087483412) (lf 1409359877)) (node (lf 14966579351) (lf 963869282075574283) (lf 14966579351) (lf 14966579351)) (node (lf 401441) (lf 918828887084204072) (lf 401441) (lf 401441)) (node (lf 1826911) (lf 9150611997831264501844) (lf 1826911) (lf 1826911))) (node (node (lf 385055) (lf 3522875) (lf 7674638250666331865110) (lf 385055)) (node (lf 88858040197222780681601030) (lf 1080980466318344203) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1712265) (lf 1117015860944044072) (lf 1712265) (lf 1712265)) (node (lf 15369543845) (lf 1103469879031496716) (lf 15369543845) (lf 15369543845))) (node (node (lf 86321931657363) (lf 3539301) (lf 8781623041275036631066) (lf 86321931657363)) (node (lf 1062946280693907596) (lf 918817891967893528) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14966972615) (lf 9150503893848021368884) (lf 14966972615) (lf 14966972615)) (node (lf 13503521126143666798638) (lf 1103478676735262756) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 7969714099905612644488) (lf 1053925885017407512) (lf 8191246178216592326704) (lf 7969714099905612644488)) (node (lf 7986470967) (lf 8634058094784834912280) (lf 7986470967) (lf 7986470967)) (node (lf 103367511432038939215151174) (lf 9150566945342316298294) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007253) (lf 7674566185375712411656) (lf 2007253) (lf 2007253)))) (node (node (node (lf 1105927) (lf 3162391) (lf 7305703368091958116372) (lf 1105927)) (node (lf 123705863905425) (lf 837769595577647158) (lf 123705863905425) (lf 123705863905425)) (node (lf 46734412128323) (lf 1053941275965161512) (lf 46734412128323) (lf 46734412128323)) (node (lf 14967070927) (lf 8855446081551400173658) (lf 14967070927) (lf 14967070927))) (node (node (lf 1695903) (lf 3293511) (lf 7969885235038023893014) (lf 1695903)) (node (lf 26940786663433) (lf 1035947767908483083) (lf 26940786663433) (lf 26940786663433)) (node (lf 129207314800843) (lf 7822239236948668891180) (lf 129207314800843) (lf 129207314800843)) (node (lf 15503777959) (lf 1103503963892465676) (lf 15503777959) (lf 15503777959))) (node (node (lf 6641530511650192507012) (lf 3408241) (lf 7674737335355692335136) (lf 6641530511650192507012)) (node (lf 16040468655) (lf 6715425574329711493144) (lf 16040468655) (lf 16040468655)) (node (lf 16174948559) (lf 8265123228703135580212) (lf 16174948559) (lf 16174948559)) (node (lf 62129856716849) (lf 1103489672254357546) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 102814874558611) (lf 1116978478823964700) (lf 7674737355146901635140) (lf 102814874558611)) (node (lf 450613) (lf 774704900767809564) (lf 450613) (lf 450613)) (node (lf 53332287348821) (lf 8412670162993851039802) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577781943) (lf 7969786148149640167432) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 10268844169) (lf 3473693) (lf 7010456384819777716246) (lf 10268844169)) (node (lf 11476983971) (lf 1026922978950807610) (lf 11476983971) (lf 11476983971)) (node (lf 14295867589) (lf 963872580610506792) (lf 14295867589) (lf 14295867589)) (node (lf 141302345490593) (lf 9150639028225121796196) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 10805715081) (lf 3293521) (lf 8781370839695903424538) (lf 10805715081)) (node (lf 129204227498147) (lf 1035953265466703883) (lf 129204227498147) (lf 129204227498147)) (node (lf 130306155323595) (lf 8265123224305089069100) (lf 130306155323595) (lf 130306155323595)) (node (lf 61030076801099) (lf 1103496267847827476) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 118209782161559) (lf 3473785) (lf 7969786163542802956324) (lf 118209782161559)) (node (lf 131953275027628) (lf 8264961083723387158552) (lf 131953275027628) (lf 131953275027628)) (node (lf 6107619411) (lf 9150620987438333214772) (lf 6107619411) (lf 6107619411)) (node (lf 958563) (lf 1103500669249847366) (lf 958563) (lf 958563))) (node (node (lf 18143888187405) (lf 128649974317067) (lf 8191291228506517274698) (lf 18143888187405)) (node (lf 335897) (lf 8412526031313100505116) (lf 335897) (lf 335897)) (node (lf 15101272279) (lf 9150620990736868098106) (lf 15101272279) (lf 15101272279)) (node (lf 17249001663) (lf 7674539165976971395084) (lf 17249001663) (lf 17249001663))))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 8781415867995595816972) (lf 1138823)) (node (lf 6375596059) (lf 1080958476085461003) (lf 6375596059) (lf 6375596059)) (node (lf 4228341791) (lf 8634085118581622439964) (lf 4228341791) (lf 4228341791)) (node (lf 12765696389844703002650) (lf 8855401042256591503444) (lf 12765696389844703002650) (lf 12765696389844703002650))) (node (node (lf 112710479093893) (lf 3506477) (lf 7231871356900223533078) (lf 112710479093893)) (node (lf 99517413499013) (lf 981901276059746388) (lf 99517413499013) (lf 99517413499013)) (node (lf 15503909063) (lf 1026938369496236072) (lf 15503909063) (lf 15503909063)) (node (lf 15772442787) (lf 1103490769484300296) (lf 15772442787) (lf 15772442787))) (node (node (lf 14161240211) (lf 3318163) (lf 8781532969282489057306) (lf 14161240211)) (node (lf 1351106279510409228) (lf 6346382606463792283672) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6375989323) (lf 7527109350565335220276) (lf 6375989323) (lf 6375989323)) (node (lf 15906726093) (lf 1103475377931894816) (lf 15906726093) (lf 15906726093))) (node (node (lf 5972893705) (lf 837753102903230488) (lf 8781541985277836836906) (lf 5972893705)) (node (lf 1482805) (lf 8486457120597125791768) (lf 1482805) (lf 1482805)) (node (lf 119311307415701) (lf 8634031089679745056822) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023603) (lf 6272568599774962565128) (lf 2023603) (lf 2023603)))) (node (node (node (lf 2483200005) (lf 3244301) (lf 7305586274501646270484) (lf 2483200005)) (node (lf 6509830175) (lf 1008905279020367883) (lf 6509830175) (lf 6509830175)) (node (lf 5033730115) (lf 1008900880973791272) (lf 5033730115) (lf 5033730115)) (node (lf 123710025195735) (lf 9150666041026793046100) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 1187979) (lf 3408193) (lf 7231979443291280621590) (lf 1187979)) (node (lf 100617059360931) (lf 1117009265149542484) (lf 100617059360931) (lf 100617059360931)) (node (lf 58829979623499) (lf 1080992560946429992) (lf 58829979623499) (lf 58829979623499)) (node (lf 65427854647335) (lf 1103475376589717516) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 117108525670547) (lf 3457383) (lf 7231916398394055458848) (lf 117108525670547)) (node (lf 3288719403) (lf 1008889885857480728) (lf 3288719403) (lf 3288719403)) (node (lf 1712209) (lf 8412670159695316156468) (lf 1712209) (lf 1712209)) (node (lf 132507192090831) (lf 1103490771363348516) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 972865490711117960) (lf 774704900767711243) (lf 8781587024572645507120) (lf 972865490711117960)) (node (lf 105015642841239) (lf 8486511163792654336024) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610110881991) (lf 8486529194683838267446) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121147479) (lf 7453223270889304653832) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 581639) (lf 3293463) (lf 7674728321559367811092) (lf 581639)) (node (lf 1008894837821472912) (lf 981884783385329718) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 46734412128261) (lf 918834384642424872) (lf 46734412128261) (lf 46734412128261)) (node (lf 8265145767599913156766) (lf 8855464095949909688410) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 2214731789) (lf 3244363) (lf 8191291199919214952470) (lf 2214731789)) (node (lf 2751766537) (lf 1080983764853276683) (lf 2751766537) (lf 2751766537)) (node (lf 8634058124478226456714) (lf 8633895976193365557292) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 9076870067985174806694) (lf 1103469879568367636) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7822230220957683957892) (lf 3506545) (lf 7969930276531855818784) (lf 7822230220957683957892)) (node (lf 12819226791) (lf 7896017195049270280216) (lf 12819226791) (lf 12819226791)) (node (lf 14027432081) (lf 8855419039062914973748) (lf 14027432081) (lf 14027432081)) (node (lf 1657386792661942320) (lf 1103500667370799146) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 120407194820755) (lf 98965375057960) (lf 8191291225207982391364) (lf 120407194820755)) (node (lf 450601) (lf 1008892084880736284) (lf 450601) (lf 450601)) (node (lf 53332287348761) (lf 8634040099078023069754) (lf 53332287348761) (lf 53332287348761)) (node (lf 141303956299993) (lf 6124985642184786214924) (lf 141303956299993) (lf 141303956299993)))) (node (node (node (lf 221195) (lf 3277089) (lf 7969687076654419230742) (lf 221195)) (node (lf 15235113123) (lf 1080966172666970123) (lf 15235113123) (lf 15235113123)) (node (lf 14295801989) (lf 1116994970222805032) (lf 14295801989) (lf 14295801989)) (node (lf 1013431976446263456) (lf 134699570651148) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 14027071633) (lf 3424597) (lf 7453232287984164061210) (lf 14027071633)) (node (lf 129205167055019) (lf 1117018060974129252) (lf 129205167055019) (lf 129205167055019)) (node (lf 130305886871693) (lf 8634085127377715462188) (lf 130305886871693) (lf 130305886871693)) (node (lf 13355992209000575352874) (lf 999880489391865876) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 7896026202252887867526) (lf 3375485) (lf 7674638259462424887334) (lf 7896026202252887867526)) (node (lf 131953275011216) (lf 8855256894083166552088) (lf 131953275011216) (lf 131953275011216)) (node (lf 14295916691) (lf 8043618185729653817398) (lf 14295916691) (lf 14295916691)) (node (lf 974947) (lf 1103512764146368586) (lf 974947) (lf 974947))) (node (node (lf 1279039888305586188) (lf 136348770959400) (lf 8781623070961850581072) (lf 1279039888305586188)) (node (lf 34638576050203) (lf 9150395794262824747036) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564384921) (lf 8043735291414593568844) (lf 14564384921) (lf 14564384921)) (node (lf 16577847519) (lf 6051252709085342334988) (lf 16577847519) (lf 16577847519)))))))
set_option maxRecDepth 524288 in
private def p39971 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16a22d2c7b70b4916863db85a08b4f1edc2d343a98f720ea21d6c7b907590e9e3dc83a6a42b021c90a41e7810e079a0f2c08703c907ae04381eaa4af1ee492b520d80ca48329a0c8150fe14b861b192e0a67f1ca43f848898452018c0d18888a67b01fc08481f103954cee34e8032913b257444e533981e2096289cc4352271128603384a0a66f1cf499ac813101922e648f88b8a6670b5416c8fd291c322ec4704079808a01e2998c55d0a11219e4bd8866830f041c0c38166a65f0444019532d80ca0d8436882caa65708a406d53298062122a993c26f05554c9624f85cea64703e41a9837ca457022491553218c221a1298fc57324594c76080931b8a5a036a41dc83b01294c662b3868480f3069403c52f786ae4bda42ac94f10a94c5e3ab854aa62b233c41744c58882131295fc345257d23764be88dca62702241a880da89bf022c26f52d786e6036a05ec0bd25ae05a2271c08b09c54c46032835301b54c3e2af80daa61b031c1be406d80da138a985c03501294c2602c8490908702f4421897b11de152a036c02501b5001e02c800700d9213642680bc898b1be4262523d8cce48f2983c843017901ce02c8072a60b02f4421897b105e01ba425c84b057125964c189650f214c0e3b8837ca603016403652ff80b200ec03652fd8cce153297dc85b10d5211600980bd108a208297cc063046e17040be48cb92da232a46cc8bb11b14bde3b3837c90db22e448f886c907720ec05e52f584e20a9a966c3ff017a4b340e5523d817a153491e8842a5e703cc1ba52f1809e09bc153409180b2037404852ef81860dd2048c09100da4bb6419883ea5d715dc31c861e92e701944b942eb81020baa974c8f911762102973c0f306560dd2594cb29024e04ac60b4b29974204b459452e58fd225c44c18980a5b3030c06792d8a56f127c2e9497386a64ada48ac983122923f64ba8972917b260c47e48af917a22ba95dc0f125754b8e07b81a900f14b8629780da904f03bc413489185da02f44228890911f25ec44752df8472036a96ac26d0d7a0af2419c96d10654b264c688ae8cf303fc33c825e907b25f441e522d8f221fa4916896291171e44964892c910f08540f980bd012620ee421897b1075209e04280430149207e443888b103e209c41788d725a9211e42380bca5ab4b5403752dd817a124442388d392da234a96dc10d10914b6602280789093212405e485b92da216a96bc85b12da211a424c84924b2059a96ac00709214aee04282072575215e4bd8856a57b02f495e882ea5a7086c0b352d192f6221a967c06100f121a64be8868919f25ec46752cd90d221164be884483d3021c0f44889821e05ea42ec85d129e2222965c85712f620ba428c97d10a14b264c6896285630224158524d81164932963c267258b0e8401f8292a587209c44552c186be0f424a1c9831285212e44580bd104e212a158c35b060d0aa6154801b05614afe13682b6a57b25ec42152bb8092029295cc06506be4ade13782c4a56b01941af826f058d256e3ad882b9056256a959c01d256300c415352af87f230e20f6c08703d94ab62ea87dca557204c3a18808a5531edc23b85a084f309e413d87a6a54f05dc1e852a581321442951c4550a214a860e481f8a53f0514947c7b9251d241e491882990524a7a416c907105a25bc3ee529f92e61f72947c38d075119be3f4866f251e260294ec7cd0fc14a6e0dd84ab0b9d25fe4bf87e891ff23fc4148985930a1fa294cc36d0eb54a5e9278032917b20b445e52958cda1ebc2b98923250a1652949c04b05554a460a287b3071e0ea2947c98312414a36128814704154a2e3db85790bea051c2d152898f6e0e3c0a683a88fc31ecc3f0496792ce1e42943c5650ee54a164ba88fe9227244c4c68870a5071f244045281923624a445a48fb91f649fe4c68912a4fb03f41ba527b8c3e49e63c8891712ea259a93bc98d120d49d6209841507360c12453c975114d49ce016802f0d4149c604c8255041949be13f835d060949b63e385df02ca16e2935c35b060549a61ac8304a4cf1ca42418508a4cb1c7c2688508a4c71f74335897312ea248a139c27304e2105a930c413082e0224138835b0609174622485d0a4bf022c298844909c5497606180c70cbe1f442e7525b91aa49664a7885c8da71b2436987a6a4af0e3c1d35255819a034c01952538f5a1ab4928c7e9126225d44c2524f84e609d43d3524d8a66138a925c53b01b5492608a858aa48f1e6c3d085cca48b043c0ac42618182033c12e425b84c2030c12d52438f661f243f0524186fa48fe06a825ca47b25ec477523b82720a6401945d1811614c426d45cb8ba21e742e5467b8cf61fc291cc4a30b9548de2c185850f4a1e5c1d385c5854a0a7401945bb8b8a16ec0dc52358f2e1fc2919c7e5097e48c630e922f8fd2244c916c98d12fd48ae1ae8306a45309dc18152278fca12fc37f522592e224be4c1892ea4471f94910c317243f1fa444e895d130d48763cb921b8e5a1fc290cc7a50f3a08bc11883cea42f1f9425f86228aab15542b480daa42b047c0f34e49a42a38bc2ec8e48a42b17742f18e1ea42715f42bf8032a4230dac3b0520f8fce0e2420d8400a41b09dc1ac82cca4171f9431c85770c3948261f183f918ce1774631520787c60fe4637520586d60c5a3eec7ab0fb9) (ReplayFast.packedGroup 6 0x18843118aad0c6e15c42bb8ac70fa217bc2e4867d27db128c2d04871880e4b2443853eb85f21c4a9f4c7b50fe14f9e2038a78a7a74f4c3f887b90f66291c1f78b0aa7cb25fc1c292c9080d4b9697287dca7c7246c9f0c7f10f5225aa9efc8e912314f761c28406a7a74f4c58393bb0e461c6c4a08af7160a4f6e3d687e312fd4f661ae93d784e20c129e9d3d327ae4f24546871f0e522c149ea8af6a793020c03e93c8a7af020c04088e927ae2bdc38e8b050fc61c043bb8962a7af23b445088eb00fa02043d693d5160a1c8450d896b063a1f9c141828f14f2495c52353d5810602049dc53d3810601f44a4894711d64f2c9e8c71f0e522c1457b87e30f5a258a9e7c15307594f3647e8944a7972a349e4c54309e14f1e4018412a78b01fc03e93bea7871f2458587d327830f8c53353bf848a07ea9dec52d0ada036a9ddc08301021c8c38d8af7160a4ee63458700a76f15d431153b591d221da9d9c7d1101d4ec6041852112514ebe04280f101b54eb600c82a6a757013405353a987fe10829d3c4df09c6110c288467581fe19d29d2c83d11a14c56248931500dd4c6e11680ff26354e8e3dc87b50559038634b8710812b0384275803d01294e8607084eb007a20ea8a8c03b09224c549805003a00613b48a8539f8086029a328c651273b1604317539b845e045c0f253998e5a143a90ac62924294e5e1da8166a72b184433f53938b0218fc31753918222089c10081e4a71f0aa4155839107514e36071803d09da025242ec71d10b94e1e0f281e9023e18ba99dc815270d47de34f933aa3cf479c28c852323c9479e8fb851723cd4e2e35087a6a7131f4c40353878bee4e16324867c889b113422587a6a59b02041a392cca7071d144035381871a0e9a9bfc109078d4c0e0809302a6fb018c11a80da80e70b64039537b8fa22054324880aa6f308dc0bd53778e3e1c5a9bac74b100d4dce38d93718e7a1c52995c06326554dbe01a9300a6db0d2442346758cea09729b5c7250fe14da611c842ea6cf0ffc10e81caa6cb0e5420b53638e4e0ce29b0c3a90559492e11c924aa6bf05640b08113074d4d7634b8716a6b717c42bc92a8a6b310f42475357821e060a970c23500c64b821e3c03f074204c21dfc3c7077e1e9a925c36324952176348871685770ee4969885d05754d561c28400812713b404953538cd209223b5c76f0ed61fc29a8c3310fe14d3e964897ea69b493c155534b8f661fc29a4c8b70f2104ce2c88132a68f09cc1535339a67210ba9a2c42f0fa24ce61b18806a61710f424853098fa2201a983c235021e05ea97ec8c30fd14b5629c80daa5971c7c3f8524190ae4b4a281c0f50a0602a291dc0cb085d111e22384450f4d263610f8928931701ac96592d2931320449214987902a1f443248806930703dc0d78045259d26064b589270cd525f6475896a87a7081c99c43cb87961e7c1e9497b906601ba41dc07d1075212e02e884a910f037c443481f80be207a4bac149247525b628c92fc898b020c262496980be4b52048c07d0121259e07e9240830f085c0c3495d8a2e4c224a9c07d261501be02c806e80d70164035407180b201c237fc7e30dfd1c063f187008dfb1f8c37e46fb8fc61bea312c7e50c4918863f286208c3b1f9430e46ab8f5a1aaa0e5c07f03950ade02e82b6812b01f404a42ed81020bb20e6c07f0399073e03f81ce8927017c249449180be1242261c0830985123e02f848e892b017c24a42bd80ba0af215cc05d05710aee02e82ba82df016c0b7416980b605a20b5c05b02d505b602d816c82cf016c0b344c181061302049c07d012525462a184ee87471ec41d145998f5e16622cbc7af0b2d16563d7859488031f9c20046238fca188a30fc7e50c3d101e3f38406880b1f9c20244038fce100a2c9c7af0b251ab63d686ac8d4f1eb435346a98f5a1aa203cc06300f1253e4ba8966927b25d449e490b92ea242a498c975126125364c1896891cb260c472489993062262439c98310e5208e4b6882290a725b4429492992f64c1a40ec97b1039236e4bd894c918b25ec46d48c3918a230a45bc8c5116d22b646288ac91432314450487b918a21ea432c8c510c9249e4948926923724a448d490d92522432481c929120523ae49488ea90f324a443c494792ba251a49fc95d127d23a64ae88e8926725744994825931a20924a0c98d128124e64c68938917722ec4a949119176244247cc8bb11f1247e48f8950910b247c442438b929e0e2a487c94f121d21fe4a7887e904325f441048c992fa2322440c97d11011fa64c587e892d726243f4496993021fa24b1c9870fd11e464b58790914725a43c8482592c61e421c5c8a30715004e41280129047208c00948219042004a40ec81d00254afe02e92bea5a7043402d92d2a67b085499e534381de010c96752eb8fca4baa971c06125c549be044926ea4d30224934526b811249aa26dc08b09b502b604280ac8153021405443ab8f720eaa162c0650589137604584dc89c3022c27042cd80ca0b32164c06505910b1e03282c685970194165430b81120c2a181c08906050c160448304860f02241835229811248a2184c0890611168e3db85a282f7018c0bd418180c606020c1c0630305029e04280a6814b021405240ab810a02aa0bfc06302fd05f6031817c8d731ed435c45a98f6e)) (q (ReplayFast.packedGroup 6 0x29e640d87f0948f13443174a1b8fb205dc2ff85cc939b248433549b383b618c2472c87b0fd121de9428594905321dc4098b07102a2ba4041807d105222cc47493cb10ee20545748829116a21e49e289cd2592204458587ab12fe01fc04187e50fce1f8c56b8a79160a13440ed8f16905320a45238af6905321dc40a8ae9143625c44bc89271286239449788fd10222c2c41489b315ae194c56385dd0c6e1eac4098b0727aa2c143358985279214fc3c28a8d24ca11543534aad82a2169a533c6950d2600ca523c877102a2ba450d897110e64f144e68979124e22644088b0b105226cc56b8653158e177431b8813160e1fb403e80810cd614fc2a18a8d08f2144405193f0943721dc4088b0b105226cc56b8653158e1efc40a8ae90bba1f724d9c877105218dc4088b0b0f5601fc04187e5245e1882414c87710222c2c40a8ae900fe020c4148ad713662ab49db85e3122e23f453349b390522b5c50d887710222c2c40a8ae9272625c453385d50bd2168c4d9814d07de291a9c9c8770fca204458587ab1299299e4148ad7143621dc3f2881116161eac3f583e314ce1f4c9dd87a7278229e4212880f08221cc43858b0527264f0e4a0897ea78301fc04084070f071e0c3ee53bb80fe02041c0839527cd286e43b87e510222c2c3d5807f010615c49178622931f178c2ca8593024611541088511047a14fc338482990ee2044585881515d21fb44c7807b14362c149dd85710f421e942c0857b158e2ab42eb87bf10522a3426886330e2e1c441ae874b278221d49e289cd03aa036c04c855f0a194f0643b881116164a142ca83ef27ed20a643b8813160e2044585881515d2020c03e85431052239c27853bb90ee204458587ab10262c1c40a8ae9010601f4317863109a22a342a184f111da23a443d8963278a1f9ca014fe18af618ba50dc8770fc6204458587ab00fe020c040897f12824e4c38087310f1a101c53c93c3101e10949e0487790ee246c9dd8a1b160a1f8c9f04e87a55a201a50dd3bb27a62ba450d8ad70c8621dc48e88b700fe02047438fe1266e1cf43188419100e10143cd8a79081a1c4a743d3bb0fe24f4c5748a1b15ae190c3cb8e870c5d4eee43b8919128e227403e808127762c1c9fd8b050e424fc29fdc8771232251c9dd93d315d2286c56b86430106020437f87311d0e201c7fdc79d0c5d286e7fd8b0710ee24644a39409160a4f5457b87b50fe21cac9fd8a1aa81321dc7fd8b070fca246c9f093fb0e42286a9fdc87712324fbe44e93e380fa02049e853938106020437f52d786e24b5a7fdc7e51ff54ab63c987f09ff721dc48c894727764f8a7f0c8771232251c9dd923490ef01fc04188770ae23f843118ad69fc34ab49e98ae9272621dc3ce88070e7a1d143a3880b131e01ec03f808300fa02042c385810b12128456393ef0c6613742b0868304564ebc06d8ffb1fe6095c2d9817d1fc14fbe2c4879d100e1d143a3880b0c5a08c4a0380db03ca15b42068683275e406243bd2ad27a62ba49c9898f00f601fc04193ef155a21dc4e693b715ae18c49fd81d5280e20329fdc41910ee273495693d315d24e4c4c7807b00fe020431881db03aa29e4a0388070f264fec20254078e8e1d1406d94050ada1a0a43bd2ad27a62ba42b38876a8031d1c06d4877a7a62ba49c992ad0d0608f443b94010fe121de95693d315d24e4c03f807d0f261ed44038af70e7a07ec5828877128e4f529f7d3d315d24e4c9f7867d0c0e18144d983fb16154fbe95693d315d24e4c9e188070e8a1d1c405898f00f615b406d82310c624fbc56b540584aa093406d540394f2076c4e6540180fe020c03e872527762a344a5894910f623ac27881fb0a7e08f434153ff82a60eaa9fec1470b454fee95688b3128e4eec3f853f194364f461b5831aa72701fc04186370c86192456b8ac70aee18929a5c3630ea54ab69e98ae9010601f404093ef15ae190c9f88aad1d0e18cc31793930ae21e5c3ce85891016201c1b182310e624ab458287530dfe14bc4a286830cfa4a142ea85950c2226cc0be8129031227341018fe8a55b08c41b193d315d2263c03d808300fa02043a580db0fe21c1480c80f5275e1a0a743cb07255a2a349f88aad0f5e4f4c574864327a24f0c40387310e061c34743934b16154fe609681fc9d0f3a1c4ab89710eb214fc33e85d50bee1f743df8ac6a7eb228418e4e878102253474387f0a7a34f4c574808300fa020458293d10e6214d437f875312920d8c475880b09e21f4c3e4853f14ce2c2c33e861107d226ca9e8d3c3100d4ab69e98ae90c864f4431793f5255a201a9fbc1230752291a9fad3d315d2190c9e8862f09a213243a9836310164ab63c987bb0f924ab458553d1a7a62ba4321879d1016201c1b193d109a213243a953d1a7a62ba4321879d1016201c1b187310ae24fc4556808301024fd458287530dfe14bc4a289470cfa4a142ea859308aa4f4428453f58f2e4b2a9f8d3d315d2190c3db857b0c5e4fc43dd87d10fa61f245638a6716164fdc4b888e527ea4ab454653f78fba17542f083dd0b4626cc0a68a46a55b4f4c574864309a22c149fb894511fa1fc427b92ad0cf94fde9ea933f15ed4fd6041807d09e214fc9f9c6030cf94fc69e98ae90c8615ec31787b71016201c1b185350ea61c0c3f853efa7a62ba403f8083276e) (q (ReplayFast.packedGroup 6 0x23caa94c6d728f54e0e4099382aa4f13f4a92c44309b519ce07e825d04b219cc0dd55238fa62022a90c2790589547e0788203014954762c1951b88a21e9aa8cc0c1017e110c0288032aa2f068c0be42bd868a0af2a8ac3f707da316aa89c04f0d7154462fb867d28be1552a87c20d042204440f653ed8a6a1c2422884dc8bdf192440a85ef0cfa15e49f685c8aa1b158ca85d4050d0554264b189470df5541e45a891b0c3d54164a38918aa074e9c2864b25aa065414592812b18255416093812d1739540e5b28bf7025234faa80c065058e00a406d54ff92e224bc353527b8fca0e240e4927aa9fb1d8c94154fb8e8653e63e78806a9ef1ef43ee54f58af253ce3ec87a6a9e3182495454ef8d161a9aa76c22b28a953ae4ab8760a9d3083410580490151539e268850ea9cb23ac49a54e38d220bcc38954e18fb21722a11d4230df525f61c98141075525464be8950a9bf1ccca6ec68d0df5536e0cd819f0ce1536639680a3066d535e23784810065535602680aca6bb022c044935ca9a7048c1d654d192622562a67c0351075533604280890e560a8419c51838df2460aa65c7c50d1a48b2955c7cf2555532634487ad2459531e04580870c65531630a87e0a987530c7f584e71fc9530e27484eb219d53060b2909303363ebaa5fc543130152f6a2b866ca97723fca1c54158bfa5052a5cc60f0fc117e62fc9414a96f1e2c1d681230b2d299638d8a649147228ca5ac9030b2552ce39187f0a963182c2d154ab8e4a52aa454c933115152be091820ea95b1fa443d81fca957022c04285610a1952a634586a8a94f022c04386430c65528e25f861ca93f1794a49c5750b29281e0458087140d3c4e2b985db0b293bb63f388fe9d8f1a2c17484bf0e01295e4568904940f15ec31a49c38c6e187a300d4a3140e527c52b8027019205ec0c180cb085e270c3004a618d8e1e9a4e1d49313ae270c4eb838914c222dc20181c914522b8a530c7e70fd1270e04280870f5e1ec47638f13157e29540fa814d1dd9180601380c902f6060c05f8a6f0c02505440c8a2904ba270c53054a3940e295c01380c902f6060ca49841b14dd528629f948792c64dc64158758a5db1c9c19b48b3928e22ca4adc95b12c53fe64b189330d4d1d764b1882b0eb92996045808926e129763f394869387021c4e18a65039209148764a07804e03240bd8a070bfe060a503c0c9004e060c51492ed0192009c0c18a072776527c52b80cb085e0f8c9bd80c9017e09744e194a303920214043904321e607dc7fc4a078192032c2178a0694b319243404a0794b21fb45034a59804e03240bd8a59029a528252cc0c9004e060c51492ed1112048c3d5949f14ae1f9c1f189c314ba07242ba896b10f2246c0fc861f048a18dc3408a64940f281c52c52ed87c6298252cc0270192060c1f1937b14c9281e01380c902f622240c18a29293e295c0438a07029a0f8c4e18a5d14c207242f1824521e528a604580870b0218d2503ca0707c628a2503c08b010e03240138183293e005c0af85790c6a16840918a57140e0f745304a078f560f745034953806a4c049768952940f0e143f380850112270c0e4847714b225ac4c28879114e07f41d1808f05060ce4503523b819248eaa52c7b90fe1528e52e85e314c952861f183ef1451527e0428087293a2224107549d810a021c106487790ee2612a4dc8ff0b25526639e8772a92f1eac3ee8971292b24bc4a687850d51295e01380c902f6060c52b8a8529271f2c300949190221f8252bc3e314ad523e1ac8277058d52361a9947aa9170134054548982ee15e42d084a50b9d521e174948592fe4b2420054838fd609f613e827f0f4d52063f5839b28ff1e9c13f8416a8fb482c2ee8639122a2484336547b84de0b1aa3cc1010add51de118840d03c951d607e94738456036aa38c0fd045a036aa37c351064251b61388302a8d700bca24921302b151a607b8047259d517e031945ea8cf16044d954658d161aaaa31d45501b6021c20b54618e321c7c26d545f80ce172a45dc539100d225645d8894a8bb013c0ae545b8df2130aa2cc355085d515e493896a8267010409947378df21cdaa2ac08906b6036aa29d25f0ba2514638f8712817b016c05e544f80a600caa26c26706260baaa25c815100d512634c94478fae1e9aa22c09b066d510e35c87290e5602b2a20c22f022e060a1bfc231081a0d6c217432f865e03cc054437786fe03141bb543f81460842a1ec04301514a562eb9294a14f0ed4853543b8d121aa2a1cc5730bae1652a1bc939125950d60a283a8a86705341d454318b0218c20b0c11103c9056e0b0801902b550be23b85a8a85b15ec954542b8af61682a14c71b0fe1509e07a856ea84b16843ce87e0a8471a9ca10c9311289507e07f825ea83b205c3f8541b92c620ac3b0541981ea02a2a0bc7a30d7150563e587e0a82715ec2d1491392264edaa08c2830759503e23b85a6a81b0e3c20b540b917a24bc353878b0b2550262bd85a6a8070a841d553fb871e0ea29fbc0a303b6083a9f8c97f12821bfa9f3c7d9079d4f8623e93d38af216929e5c47d0b514c6640d9318a783258c4a38700a77715e42d15393871a0eaa585c941112d2c1e4b887dc960b180c2d04af789061ae2574c7d902ee0f3a56bc2f9082d2b1e31b8630951b165448189790fb9) (ReplayFast.packedGroup 6 0xfd44d74a93942e286438e8a1c947f265430a8a22936b2c4c1fa89b4942f1cac3908af893571894041807d01022bb4390871d142e2b94147831d112e227c93f88eb09e6115422e8aa51526168451f860b15e60fd44d54a9380fe020c2b8857b0c462b42547c643142528163e487d314460f745024a8983b6562a4eec9dd15c9282e3128a0b0f621fb4041808115124f5437f94df0e021cc4414878b29f22a3c31b87e312c648cc4748ad32792190c5724a8f8fda53e431b87e30e56258c91988e914264f243218a1695131f8c526c7b1278528fe3078ae508ba18245524a0b8fc61ec4041808127e2020c03e8081243e0c6c3ab896311d213c2312c7b100fa0204312871d0e561c8c3948a8f152628fc5054a4b86d6290e90f831a8c4b18943d8807d01022a2439687250e3e286457e8af9147f4f443f1921e93bb190c569499b863a2c2c9ea46258f62266c51f87210e5a1894547499b8f6201f4040828f063a22844cd808100fa0a3c18e89dd113528fe3d88a0b0e3e189450e4a3b872a0f32519c12b1e2528be3f6942493371e143f443199336290c3d68319145e1c7c52586258fc6128e9e193d48633128c4cd8a4327b6293418c808300fa13c447189412471128e4cd8a4309464f6c526808300fa28ec5178543147e189447484f308aa1174ad88a3294770c649ed8a4d0eae1eb404180810e3e292c51bc7e327e1277649886a88c4b25dc29f84a30fda18924cdd3db149a0c64395899a8c4b190c33e85d50c1e17dc5298a370f7e1f72251d3db149a0c64041807d010228ec3128a2f0946246447484f10eae27744a3922693bb0c649ed8a4d13ba252491cd3d514961c844cdc36b1405128e51d899b147e56dc51986030fda01fc04186230c4215c42bb86370b42168c51b867d0d02128c91c94e1111127763128a2f133628fc041807d11d6246c4ee84f28c4b266c51f8a3b2b6e28cc30187ed00fe020c394871f2552156c5218a4b0ae219f49ea86371292246c31255b780fe020c9db8919128e56dc03f8083276e24644a388e927b6293418c807d010213cc278845d0eae489e52192270e3a292a4cdca3b00fe020cadc891913364edc519499b947601fc04195b91232482c51b87d10c4218dc31185711336168425285c8ab734f6c52688e9128e4f24adbca2f0e521c7c52193d51495266e04186090be2182c5298a37133656d6123947cab6717c42d055b18c0650aa9edc72314861c6c52593d512824f6a18cc07d01020c6452687270e361c8c5018a4b14864f544a588a10635277603f808308aa117451986032b6e168218cc9dd2b62294cad98a4b0e421c7418c8a031486226c144893128761ba441455b3ab6656d441455b3ab66250c4ab87330eb556de2b8857b0c4628eaadad5b10dd2294aad9d5b114a6020ca6f93d510521b8c521431980fa0204390871d1406290c1448318ab630fe44ee55af92ae1d6aad6c5ff0b9556ae144943a911b24bc44655a9805a006415655a784de0b22ad2d4610e25568e3d283d0ab430e3c2094493887a124aacfc18126ae06fa15cc53506ba1c343a94005800a0ae215bc26505a20ada15ec26d057956763e885810ca61722acdc6532861566640a880aab2f013c0af4f9588ba51927c6d0351f5a06247ca4199a06a06440cc8f8c97272f2c5c9845d1745565607c837cab2738e422e8e12ab2353443ad558f8cd215329cfc0ef273d563613882aaab1715ec318558981c6146c41d55878f4e111cac2c69b0065560e2f19496898310fc27384c0a4d309dc934558184fa1e9c387830aaaff066c072806aa7134e242174beb8e3e1a74267871097c32f84abf8be705162faaabfc28705122fda5f0cbd717c20a3c5ec557d81fa097c1ba837d2af7206caaa557985f20cd2abbc79b0f2a1e8413c957586a60b1aab9c5db0bbe17847184ac395862a8c2ee8a9a9587178c2ec8ac2aae30e0c916556f8ade12ea4d4c9a90bc600444dd556d8aea164aab5c8bd124219c240fc265103d515ea2b8670aad318ac0f3556780fa020c80955658b161e9aab1c8130fe155863038258aabf088c2d98168a747019c00a802327463cfa410c08104da2082aaec7d907a9214e429886aaab71e842d3555985d2483aaabc06700c61e843cd85d2aa571af4a9554898fb25222aaac7270fe1207e167881eaa5b076ca9654178fa6505a004c8d511a64964423800902d1554e3d0879b0b9d554612289d4aa9f0d0c443c07f110d553634486a6a1d3085c874531589a21c424c9c72d01461442008c98900224c54aa6861507be264a98ac9892a861854a9940119312033c0608021002a061412f953b0022550c304815c80230f841fb89e0800b00440029314aa9b18544ce554b89ca122aa9dc06300c254eaaa4c82f119e123aaa3c72b0fe155162b98592aa871f34a9a5151887a4542aa0c2cf05a63f5aa9fc1911f3154ee81a953b032654f60c58f8caa77018c81a80612a733e640c48f8ea06b066c0ca818f206954de0ed820aa82f01940318425072a0f521f8c72b0542505c1d343e587e20f944c983d913310f961ed83e513b50fc64ce89e107e2289aa9ac06500c60e341e85533aa660fdc1f689daaa6726641f5899290974e8c19c481f8682212a15cc81f057154c63d087a5050154be185952d872a104aa95c265069a0ae24bdc54912f6)))) (q (q (ReplayFast.packedGroup 6 0x26cc18449b58036007418280d909b9266e18c807b000202d43f1808301021b9c4148a4d133526be3f68807101a1e74206863093371a3438040058d7a00124cac78b0c45238e0ed86328edb076c251c6310f4a105a166c0b50f62128a05ac625010601f40408b0d059a1c8c57c828f063a225c44f927f11d613cc278845508ba14fc558832f135602d42d085790af62b221fac3f5015202b40638a8909bd1c0e03f808127b90fd600e804928121382197c7ed27e50b3e06280c7060a00c426e400180f60c64312807f010601f4040863700022c34166872315f20a3c18e8897113e49fc475862109e62b6c22a845d156215ec2d080b58c1618244da4001863201ec31b862509ca1ec4041807d01021f8c2518001016a40641678283009602b43f493f507e90b3e040808322de01f480c87b10c4a128c272832f015a0124167432f8106020403f910500fa406410282cf8742414205ac001063201ec38187b1094649a447180c5060a0c1c00d82710eda1c8c041807d016a559c167900a816b1c8c31284e500fe020c07780ad065e103405a48e386321ec403d84a324d200043818723132a1db4154807d0106402cab38723059f408c16788e2932b49a4391862509ca01fc04180ab0152006c021804b060a0d6c1a880b5065f43fc87d832f11c502d6041807d0102080c05a832f13e627644cd88e393e60a3c4ec432f865e3efc16b9174865f0b3c1698fd2816b461489c917c80030c6403d87030e461ec431284a30fc61394057800b000202d403f808300fa020429984dd09be00c400e8451089218ac15788e31fe243e488180a9065e03bc8808fb505ba01bc41788cf09221a349e048e380fe01f49348309060a03141ad835d0152104c7fe8ff31fde1e7c35e86df10511c0e3d884a30fc614ae50f896300fa020444e831d050e27ea251c7e30e561c9c2518afc87eb189403f808300fa14ac50f872314324f544a488eb123613cc310845508ba284c506857b0b4e051c2d089950c120fd4511452b8c4a01fc041807d0e561c9c57e93d5129223ac48d84f30c42115422e8adf156e15ec2d381470b4226e430483f516310b365868727143901ee18c82cd00f50ca62a1866a859b18dc50586250f6201fc041807d06520b34390852b0fd2258c4bf887b114223a493f93e309e6188454989bf142611740fd81fd07de28341208123147e504a295ca0b0c4a0ca416687210e0626ac38e808300fa1f9429588e309e6115411992150c8627740f3845d0222169c55048e391da22849f18a8e8e074f24476887b11424f149f189be859b0ca4505862513a20b343f28adb0c862a92166ca0b0c4a1ec43f6807f010601f43f4896310f623a40fd93c509e208f44d5853f059a1a12194ca0b0c6e18943d8807f010601f43818721142e0ca44b1897f11d249fc9e484f30c4226ac22a845d15b60b34a158ab086531c8403f807d01021f943f38adb14f6076c78883291d651c0e50586250e0628749f1889f113a23ac91393c90c8626aa381ca0b0c6e18943d8807f010601f438193e31526238c4b1897f11d249fc9e484f30c4226ac22a845d142656c450648e38e3a1f943f3852b1426076c50447038e3a282c31b86250f6201fc041889b112e227c450893124fe23ac3f4862127921e144d5864314262b4c14786a88a5701fc04180811e2e1c1c788407b863214ac03d8a0b0c4a1fb4041807d11c64f2427889ab0a7e19f416687210e3a1c0a471c8ed11d222845724703941618943f6808300fa4f2427984f1135614fc33e8603135e29c450693ef15d914ae31287ed010601f4471871d157a1c0c27984f10a7e19f4301852a8e07238c39087b10fda020c04088ed11d222844b193e3140a201c38187051eb52af6471872114161d5431284e50fda01f404089ab0a864f2447688a116262bcc40348e3941618944e888e3154b26ac9e493b52789238e31287ed00fe020c03e82cd0cfa1a0429f823d09e24ed40fd42cd94162a9203dc62509ca1fb403d81db0c6218cc3ce87a50b0e105c38384dd0a6a201a03dca0b0c4a139447189ab00f60b32295c60f0a5626be22e89ae8a570fbc55e42cd9416238c4d586250f621fb403f808300fa2b6c3f2896312d623a448d84f1276e14fc9f98ab080f71fb403f808300fa020403d853f0d060b3438187052032080c88242cd8fda01ec29f868304aa1c843aa807d0102201c406879f0f36109c1bd82cd082e2c0480f875720290b3603f8083081a1c1c8968757222501ee39087ed00fe020c03e807b100e53e4406879f0f361f4c4148427059a1034383920d1fea43fc895912d0d7a506407a9121002a53a429594ec859b20a403e80810e32105ca298b012036407c80b85290d7a5184807803105992c0638c87210fda080c341852928320074a30407b8e4201ec03f808300fa020438187050e9a1d2c8d09019220a506407a81d3002a036a471ca0b0eaa189427287ed0cc2150c9e488e311da23a493f88a1244e2c044038b138e0a2c4a913c7b115b61f944b14b13810601f404087030e964684a139018960301f404087d115921c84579d3d114092b260418ac924162b6a572caed15ca1c8453d4aed8f621f9c4b14ae58f62258c3f38a7b0e3a282253ac79f0821282603e808114ea2824568c28f06392a963078611136926be30786111602) (q (ReplayFast.packedGroup 6 0x194031806107960f9412e81b4964b2b9464983f31c6d2bfea1086a895530db4a0d49c98abe2b6a482c4bd0a222724482847915512bce39991fe955307041728a1995fa1ec457f8ae515be375a482c9c90992144423c87af182e2c64609939b08aa18b40e082e5097a293450c8aa915e61f447598b2515ca2414594cadf18152c963d7890516192bce3d787df0f961f340dc8b2516522bcc1eb83ed0bae2dca592cae5164a2bcc2f285d717512866609808b160218b425e8aa905ca1fcc50c4aa9982e520c1858351055a0cea4e7cadf1bf5272628884cd05ca078c17a8aa90a2211e43d782f503c6144422a81c1099a0b9404584bd08f62c6401980c1149a3be44e4812d120a09148268663209127264e48ae5139d3c4669f8d43155f1eb45724aa9811612f423c847b006628c45578aa91dff1ec45724905825a241277cca4115ca2922558c83b18262ac2760cbff07c62fba590c24716412b4e7608ad29dd309dc1ac830a9da3203440587cf05713b060968245208a10c48234eb38f5e178c2eb8adf1bc1307e25386df0de5305e00d8019061603540f24c13818a030c185802d03c9302671e83dd1b3d2c8e3e4880a963304440af4ab189922ac20ccc199174a2c4e2ee8b96961b2b7c60649058b32241443d8af9848a07e2576c5e51f192b4e59183dd16592b260db8ac89563022c5808a1a9077103450d434b88f61442112cefd1dde3bc47728ef31d16089401e834b0a46037441d48719dfa3bdc7778ee51d16146407182250696533a0efc62d0382132426682e5011612f40468325064613f427c80a101362c040ef8ad30fd62a8c56d8af915d61ec458987b1156221c45864aeb9ac62a3c5768d6695a7022c0e082e5097a1fc43d487b515462b6c5698aeb16272b7c6ea4aeb83822a8c3d482e515d604b4586cadf18112bae5808b0d01aa058412e8aea961b2c0418580db005a089c0af8aeb9dbe3bbc21a8ee89563307c5588dec95a7358c5478ad31acd2b6e17881e101b52a8e5758a3d138e2a8c438c7e31541077e0458b01064a023431681df15b621c43da8af98d721e8c3cd8af92b0121c60e082e5097a2bf43d88b0d0fc62b4c60988711bad296652c86630cd23cba586cdd9182e21c61c28871277d2c061ad94770462008406d4aff8f622b7c6ec4afd9a7e350c5478aed8f5a2b4a56dc08b03c60bd456d41df864a18b40ef87b50d721e8c3cd8aed2b020d6c57cc35d101d2bce82590690cce41b2576c6b904fe022c0f18adb83c2057c019825d00c601840da953295933e3450ecb6d07c62d5a0efc7af011a070417284bd143a2b240f1811103be097456d4ac98f5e070417284bd02be2b240f2822715b72b6c56f8c0d18162b963f18ad295bf1f9c9f24adb825a2a8477f8ef90cce3b82564c7af03820b9404584bd05e2078406d825d15921f8c55089c915a71a2c9e04ac9939e04b41228ee115412af61f78c28956f0fbc6164ab1825a0e1443881fc954b0fbc57f4aa18f5e04b4a564a1d8c5a0b9425e8a1d005a00840f181df28aa0c2c1ae8a19951e1ebc16693b3101e1f3c3e9897f14324b244a08aa10e020f8c3458d1495271c043c6868b080e349a50ec08b28ee28745494aa19a52483c68c4a938f5e0b349d9880f0f9e1f4c3dd8a7b00660bd453f8a1925ca2a3e3f387e31a5128663d78d2b1af6355468e8d770fce286253fc5e30bae355253dca5114e30f8c5134a599e56199c7c44a4d844e097250ed4770f5e287450d4a3f87f2315a511cd7b143f315c1f38d18943b1cc4172808b097a1fcca418033146e292250dc7f10f26202a50cc3890ae6532a4bdc0e712f5285e10e92cc9427039cac7484b8fde212a506c5811435282e1a393a894131c84abc482180ba2082502c81729f927ce1fd951493bb1edca7a409381c6024a4ecc35528e9274e40a8a58935708849cb496d81d625b2262c51d098925a61a48968812300d404844c18a2a13024cdc2332ad1227e39094e28e0708a4a8b45ef8fa217ba33ac22d0ce9061e02d81868c4b0e3c20845f98d9655da295c8190bf10cbe40994fa863308cc90a42cf8e1649ba166c81125050abe1ac9228816b1c9c38d872500f602d406380ab01521db400e84e0816b1c9c38d872500f6137c26e876d003a02b203dc2cf136a02a2000c3190f62020c03e808100f6000438d87210e3a287c57e828f063a228416680b51da21fa205ac2cd00021c6c03d871d15fa0c64312807d010602043908a1f051e0c7444f88eb09e6117455b889725921c0c53f927f0dea139403f82af220a45bc05a804b0c6e02b431081db15bd0abe16680010e3601ec38e8afd063201f404180810e42287c147831d112e4b243818a7f11421ec418082af1e861fa2166c0010e3601ec38e8afd063201f40408721143e0a3c18e88a10f621c1c1668ec10fd10b3600087070e3601ec38e8afd0632189403e808301021c8450f828f063a227c47584f308ba2adc44b92c90e0629fc93f86f500fe02d431b862115be18ac87c8273055f012c15740b5810601f43128081143e0c7444f88eb09e214fc44b92c90e0629fc43c88a109ca1ec419789ab016a1db456f87e50fd102d603f807d0102274c05681fb0096199c8b94001863201ec00080b50fc61ec4166899b0a55274626f84dd0af626fe22185a69373137c26e8031089e) (ReplayFast.packedGroup 6 0x50fc4c9825f0a7e06143d88e9915bf2b7c3d8880f0f9e37c65728a371be61ccc6f84e999ae237e463e89c906da3b140488e989ae31ec456f49c98f6237e45548c7c81f31bfc04584cd0992028c38187df03aa18b40ec8a7b01f24c4c08085111ae227227adc49f2b3935c63d881c105ca12f423c8adf07de1ec45728df4939307044e446ff8116133426480a30e061bfc3ef4aff86762b4e1a89313061650142b1801b287e4e540ae47df841e083431885890fbe0cec138804f1e851f7e53d835101fa0c2c989801b0496057237fc94b0e0629ec05184c9099a0b9425e81d90c5a0754569835b06fe515418587d304e209f4a41833b0f661ed4403836502021cc42888455147e1bfc4a289431262255ca77875b1ae103e63d980f90fe11f2e3458afe81f329ec1a89313061603f407c801b290650fc0ae87df0f9a1f2cacf81bc95a7070405184bd1da220444e38ad3201e3d6c19d500f951e0b9404584bd04e23d0c1518a929eb720444e381c1151e29ec05182e526260404288847915252b4e4088a3f947e35ea53dc02301a20c2a381c0a30992133404581db05ea4fdca33820d0c620454381879d0f4a48742098ad300ca0f444088a7b07de3c5e1eb8a6a95d74bf421c4ad380662764027833a92971324266808b1e2e2b4c051820f041a18c408a921d10362bac00d894b02860c2c06a825e95d73d0c0ae824b15d53c5e04584cd09922b4c05181d903aa2bac1858f4306a20cec029855d13252bae011827125ae0cea569c1db0c62204c90e405780ae2bac31887a10b122b4c26682e5011612f48078f5b2046204478b8b24a0473d6c3d886310f3a0b9425e8807203f1cc451b4f5b9bb23d6c4088b0c9eb718c43f387b10f3a0b9440584191eb5403e266900ea0370b9425e8731057228dc37189c6964b1ec4592500f85ca022c25e8f1715f93bfe346934895d7015c5758efea017253c4a287009fdf1ccc51b4fd384e21ae2575cad30c6216243d0879d099a0b9404584bd15d63ed44088f170f5e2b943f18a370fd21cc445b880f08324d541f78df49f7f39247394aeb9f6a204440a84bd099a50c431887a115a61624172808b1e2e1ebc57287e315d635cc6a6894d0bae1efc5834fb5a46a18c277fc05715a618c4a188efe9e2f2a8c78b8f429f1b175c09682452ad650e27a1c30b1e5f03440194eff9e5e1e5c7a18efe9f13156c307867c9dff1fc44088eff0ef63e240968ab69f131ebc1f794391dda37ea7adc38529093cbe3cb8f2f1e87205490e4f2f9aa22a3c3d78d670bae1fc44088d7b0f7e4b9278bc2710edd2b6e3d7896b28ae240c29f92a30b252b4e31885890f4a1e843ce879708261fc4569881515b53bfe1f78e5095b70bd4172881315b52c261eb8dba95b720443d884cd011612f45848b0d15ca0fbc55d8adb1c6d2c2621288110ff6133404584bd170637ac551815f0066019403386df07de09845788b1713aa5544584812d0e66413a6f5c7b115ca305e1f78c1387ae370a5c1c3ef16330f5c6e44b0187c6367a576c3e318092b4e31887970fe21e9420982f50b121e8426682e515a52b6e551803295a7204421289c7011612f45118ae514f600cc5518ac99ae62ac61f18d149547121c0efc2a30d71015e0ef8056939f0fbc71f49c987de1ec417289ce90770fbc58841df902a1324045883b18262c040ef49c78f561ebc6a3487187f231620efc4c901162034768835d0ac20c2c34180230333089c06d40578382132404581df0332015c438939b18263ba458089c71022272250cc3ef1c6127261f783d7079636f24e3c4bd05ca34945478d3d1ace1ebc3f48dd7116e1e342034871899213340458871138e28f440883ef15e1271e17a81e315b600cc2438510929715941b9851100a60cea482c55f0a2121c617284bd102208941f2877b87de39c2112cd63155e359a02bc19900ae4fa4112476f88f21ae2112c4bd04490f9677f83ef1cd5089617281c115d608943d88adf1bd908963d88ae515be37aa02bc19905ca12f43f887a90f6a015c7148ae51c59015e20681990992022c272830d07ca13d44e481c1002a015c030806500ce28f44e38aa3163204b411243e585ea10340f1819903be133404584e5061a14441f2847b00650f960e0801500ae01840328a3d138e2a8c58c812d10e106660ef81c105ca12f4558890507ca4e6c6098c1716322864564876f0f623c5c3778a4d096e12d40db81991f1a2b7c5c1476f9a8634843b78d450dca350434694df1bae252c3bd88b7080d2b2650c83e5182e2c6404584c918262c049cd890509ea2b242ae86e505721bbc526880f0f361f4c35c8321096e12d40db8aed15a53c5e25384b50b95375e3f193c0959328641f28c171632022c2648c1316024e6c482855d0dca0ae4377880f276629343e98a7f096e12d45644b29848a515a50cc3e5011613246098b01097a2862586c3ef1c79286660b8b1903820b9450c8ee918264e6c0e082e51bae2c343d781c105ca2b94594812d0fc6070477cc8e515f12c363d781c1161a04b40e08b0d149a091457c887b1dc21fa26ebc7af151e2a4c6eb4eb38e62203a549c7e912c622dc4a38a929baf2a3c3d78d290fd222dc20383890796346256dc2f503c62b6c019810105460cea1f2c1e1081a2414264808b0abe2b6c00a8b1907c9302e9e694f687cb))) (q (ReplayFast.packedGroup 6 0x4edc4e74d2787de37f2613c7b115ca1f8c6138777146e375c39986870f0637c40e48c24984f38d46138d271be52b7e3d887791dd2497c17284bd20d22adc56f8e5b1bbe0fbc60e4e5b87de389a6efc3850fc61ec409689851bae229c94286870f16489a56fc3ef1bd12ade5728e5f146e375c39986870f06396a3bdc057044a101456f90690ef62ada458c7d3101d1dee834877924be0b9425e8ddf03924f7445888b511fa246c9db86231c7a15c43c085771c3a1f443bd87dc9bbf1f943d88dd91bf615d40968ddf10ed37b63e7868f0dbd377e2f185d91bda261c6ef4adf80ae0894202906915bd356e16886c29a4f07249db928127b92ff62cb8a93920624d24cac77910264cd41ad830b0062138c06b93888ef314d41ae8912880b089402b82e5097a2a3c2028d211a762fcc6a181c90eef26543bb87790e025414311499592fe375c93f8994880b015c1128a9320d21ebc3768a8f1dd2497c17284bd080a24746938bfd146e375c80d87330d0e1e0c5fc4d278f5e1ed41728d27129a25fc6eb897124fe1dfc9db87dd0392178c9a08d249a4f1ebc69581c915fb48bc9db491d85ca12f46af8a371bae406c39986871ab61e0e3e786de880b34a46bd8d5d17f648e420281c9122e247440a88fd116e359c20385e30f0510166948d5d17f648e40e4891d116e101420384190712202c3e98d1895270b9425e8afd0f5e2a3c4bf927f24722b945498d271ab207245fb52399a5235745fd81c9276d41a63e488111646201c1ad853512270c2c01884e2844b015c38190691226089291ac585006548a61e78d53845e045c0f349139aa61ec448982f505e2497c17284bd24520fbc71f8a371bae1cc43998687161a38e2914cd5307de354c3d8891305ea0bc492f82e5097a48a46178a371bae1cc43998687161a30aa914c4bd05ca244c6a987b10fc604b44c28dd7114e4a14343878b0f1a489e1d185970506115435c5215a41623eca1c501f87ae372a6fcc6e50571354e48982f505e2497c17284bd138e37e46a98d45146e375c39887330d0e2c346a04d538fc61ed49a082e5097a354c5fa85e3129a375c4b8877f0fb9354e25e82e50f6a4d0480f87d10fa61f3c90682451aa628dc39991a187c6345a6a9cd5f28fa354a80fc7b52682407c4078425234248361f18d12a3431f8c17284bd0bc609141f18d110aea375c56d8687064a13f40509442a03f0b9480f517587c6346a6fccdd7146e1a1c34687311aee2c363e786df101e109416249138f6a4d044898b0d0f6a4d044898ab70f6a4d0448983ef0f6a4d0448987b11ce2399c12287e5157a37e43e88e510bae45be31c94bc9bf3203c3da85350572138c347844f0f4e2c961ca8b18957b109458c49138f6a12f46b38d7b17f609146fc87d1157a244c9d94abd884a287a489c53509c65474482c395143d0896834870300ae08923bdc5d50b910f962ea85d90b923542112c225102a1fc476887930852201c29a84e322e6110c2b1809b0a21089617a82f124be0b9425e8905044a1dec1f28b2512261ec45728abc92271ec4572812d0fc626146eb92850f161654a1c85d50bca178c72685cb179a05dc609477b961a2adc3bd812d15be1f942ba916f084a54bc0e0891315f145be09687b1130a4a142ca85e3163108963f584bd044a3c448b789c70fc62b946eb894d1ae61dfc4b885e30fb9407e25e901ea2df12f4112916f17f610941ca87d3048a203c6fc85351bd754742714905920a45d4768842505ca12f46f551858f16375a482d17505ca12f44e382251e222414a7c88070fa229fc4a58bfd17fe2fe4605cc0b29bd241676884290a6a138c8b98443013624128baced1097a0b942128b8322dd45ce271802528a945be4e38d7b044a3c446ae8d190bc61f943e092e4a27311542cb512d8382104a889c8e503fd44163448ff8a1ff250c4ab8758a1f71a346eb50f982020df2836c423079d41a602b90238f661f2440888070a6a138c227845120451c0e8248702a0a30914616504f8b0a1e9a826c7c92705412e2ba93b711f6164a824d38310264ab2823c10f07a13d0e62883f91ad52b7e1f78e668e07015c172808b097a138c012845108861c0c7a1832125ae1ae43788adf0f6241242119046a0931ec417a82f105ca12f4a979047a08e2bfa56fc2e5097a2b7a823cae5208b0f5c1f58c68a0471f248114f4380ae138c22184511e861ed435c83250ed614427a1c2f500ae138c00e82ad1e85408e3d384091015403e1eb8d9e9e87015c27180250676022c178809b01b63a6621480f895db2bb46164e8987ae36b26fccd5d1ace35eca3e8d509ae303b44214aff87d60fbc6604adf938e28fc5728d7315a70fe46294a7b914e245a4a5cae51ab2358c6b9894b1a99286e3d9941c92970914a3e47df803a0ab2381c40d01f11bfe9db83ef1cc119ee40d868281f3204c50d40578116133426480570146252c38187df038207640ea86ff0cf603e24e4c35b2a1a515233dca7b0146022c33d8aff0f620b9404584bd04e22724185835b06ba2b7a33dc08b0cf5272613882a31e8519ee53d8ad301460b9419d82711e86013c029943f1ae2264c6fc8c7d0a7e19ec1b68e89139103e637f808b099a132405187030fbe07540ec81c1129607bc17284bd061a03e419d827106163d0c062835b06ba013c02382a300a6) (q (ReplayFast.packedGroup 6 0x4bf2a21c0c501b20dc426e8337003a029aa12d02317fd50761f78d66a7e71f8c3d78d6327e634c29fbc7e30f5e0914a0787e9025a230c43d8af903fe07040468415066e10649fb540f8fc61ebc6b98d3727e725ac4b1845d11d624cc27993f328c94fde1b28438a7eb240c2cc53f38506023419c53f187de287a9f7c3d71b254fa61f18d0a9e231bb478853e587d6322a9f1c3f918914f7629485350ee54f6e2c481e30c614f2629484dc9e230b9425e881327a2286c1978f1127922abc5c148ab915622b448187e90f0e165a9e4c32f1e224f244894f119e224ea49e6c7af279a2abc50f53d1884a1f4c40553cd9ade43ec6b653c98f6243ec1f78e74a78b117447fc8ff0b314f0e2b98876a78339ac2eb8e4ca76b112429884dca75335cc5578d7aa72f076c31884a30f2e162422782f50fe2137440d80c701ae495404e820f041a050c12f535587ae4d261f78da2a65f0f5c6d152fd87d632da966c3d7180d4ab61eb8db6a547316c1ef8d1c94eb29d440552399d3248e2310c1c10c414a063989068a4df0e542118410a473015c91c84170f32558a91cc0f903ce00bc82484e2a0470fac5f240f98dda03e2552c28314831f8c3458779a4a21aa207cca1b0992015c04584bd1d32204c07c84270fe21ea43c988070e62408c3bc9069154a2902834c7e30d165422811d2d7288a036a70ec7b5268113d627a85290b4215f42bd84e29bdb1f443d34ddf8faa1b7a693c4b51325309e1f18dba95b7022c90985a10b46110c09f8032957b022c221859f0066075c1074aad87c636ca524c3ef157928de27185290a2126fe045803302ae26fa4a5c83b12962fda4e7c9070cd9265604585a10b46110c997491387de39da47dc485155922264a2893129dd20ee3d587ad1ae50f961f28111281d1dee4088b228ef320ec52443e588ee0f92203c7ab0f6229421f2d2a90b4e182c0ab4225a502101a02bc05724be089405183e5132a244c4a481ed041e083411e8a3704a606c40d185cb0ef6222456d87791dd2497c17284bd20d20fbc3d88e271c7e273c6f688fa95b712f469e8d3b1a7241a4a3e8d46911312f47168e251c3a51f48348e3c8ef71dec4444a37a8ba057419d801b139b0d441854949805a00bc18580d909c5244e06a80d71225247648a89cc8ef70fbc3bc877b20d21ebc774925f05ca12f448e8949139e37b456d88fb8fc628dc4bf873324fe4b246fb8e6d24164d5447d8e4e95b741a455bc3eb1985273e91c8a371bae2b9439986870f0639d24a4ce69139e37b451b87331cc524763bc877b20d21ebc17284bd1cce37ec73887e512fe49fc964920b26aa394447dc419276522263bc877b1112349c3d787791dd2028c92f82e5097a37b447d891d0aea25246b48fef1ac925263d785e315be1f743bf8dd691f735746b38d750aea178c61348899a4e1f6c3d787791dd2497c17284bd11f62adc44487d3101e0d6c185894904fe4ee438087830d1a35b247dca8f014635746b385750bc623ec11e8ada9a4f1ebc69387791dd2497c17284bd20d237b46bd8d7d1fde35da693c7af05ca12f48348d7b15ca35ca4cac05707ca2652381c3f91895103e01681ec87cb089402b83e50e060fbc6ef926f07ca1ec417284bd2046103c3bd8d2715ca38da937d26f0f6a4d04693526f9bbe49bc1f252838ae6253a937c2f105ca12f4811840f1162273c4a487010d16304a91cc7b115ca39e24e7c7b1139d23ee2ba80a3287e083409181c10b2a23ec9db4ddf9bbe0fbc1f24d2785ea0bc405180d30116349a069c02501a5377e6ef83e4a0371ecc40c87f09cbf160c0194ddfa046103c4588b18961b0b945724a3182ee56b24e7cae51cc10f9617a83e50f6a0bc405182e50116408c4e79341161a28c4693cddf132614a4271802f003a397c0e9930e961b12f469388b12036497c4a487010d0e1a345868d1707c635da913c94112a925262ba80a3011612f44a28949250a246c9db81c1041e048c2cb8455132614a42718025005e007472f4df98a7e264a1f2cdf924be0b9425e902307ca103c458901b0ef622248b9cd47131f0f8c6864889814622242ba8ab10d161c044a28949250a249c4c7920c911315d40518d730d161c044a28949250a246c9db81c1041e083409188890b2a165c2ea84550b96264c53f855b1ad5406e6b08ed187c63442207c2f10146022c29a82b909c61f3c012802f003a113c22884431326397c207840d0f4e1fac7684e5f841e08340ae80ff1cb7092c06d43e59bf2408c6a18d7b07ca37c64588a1e87cb35742ba8d790146497c25e87310a6a0ae427187cf089e110c1f289930a7e1d646f889569bf3028c6fc4e3588aa53ba6fcc0f920923a6420684e322e6083c106802f003a37ce128815c9be322f448a8595276e048c0e0820e81a7034c27148b1884a22c26efc08b08e6121c2718033018e035c0eb820f041a04dc12f4d278f6a4d04051925f1aba350c6bd8d670aea178c23c89930a52138c2288b0d1aea309ea7b8adf92e225e445e8927131d273e3da87f1102637e245ac81529f11dee40a93410f26201a202d2d70ee5089602b8225080a26543bd8adf0f621de4774925f05ca12f48348c27116a37b44e78a370e660fbc61549cf87de30ba45ac7e30f6222d43bb8a371bae072439986870f060fbc6fb48b59a4e07249ee88b51236) (ReplayFast.packedGroup 6 0x1f24403873115921ebc83487e30f5e25fc4a086fb07ae1a346df4ac990261f2440387310fb60cbc3d784bd2a3926be56489af10264f443d784bd1b1e1cc460b4ac995921ebc25e9281135e363e3928e8695fb1c9440993f280af1c9400080d30116015c74c904925ad2b2640993d1159126be40993d1065e000425e84df09c203649c1904d00621e7c3c987d11b1e3f4c3938305082e07043f186ff07de1f8c3d78afd135d30163f187af29063f7c4b887dd19ca301422e904a9fbf1ebc4a646ff8f5e25ac48d86fe9fa7000482484de9b1f5554a8a951b14fe35b69068d6a935f38344d78cfa95ff1a547e94a3f95fe28fa66ec45d2935335e1f78d6e91cf14a44734c0997da520c6144c0599f6520c73049c981a6022c27193a7003a03c43f8951f014a1e6420b8413049a27225fbc3fb16c12e0e49888c095db15d4a4d4aa188ba502a4dcc45d136b53f4480859280af48e402b94d891db0fac65748e987f2313a473c56109bd207e1ca841724de079a07cc381082d000625e80f90fda1fbc391872500024f440ff881f1812350a40fd17307de301471b400181f21c9439187270fde1fb425e832f27a207fc3b68001103e2bb41f78e151cee23b4683481f91ce2fea000c0f90e4e1c943b687ed0fde07fc000881f11d21c9439184bd07de30a460889af8fc622aa3b6c76d137214d44d748e9865e1ebc39384bd07de2fb4682876d05ca43ea40fc7ed0fde1c940ff93d1065e1c8c39384bd2a2a1f8c40f8d37115635ca40fc7e3103e22ac9f4481f97ee1db417293cc83ff1f24591904d100e13749f6844f0c62102c3d340b585ca4ee2000c1ef01f21fb49e887250e4602d40008727097a207c47481ff290a363a474d3d10f5e33748348731100e1f245c1481f8fc61fb49e8832f0f5e1c94391881f11d222ac9f494e891d34f443d794e11ad9207e19787af0e461c9c3f6881f2a5e334a40fc7270fda4f44a3a478d92c6261449988a707461e3435441ff811e04b43f187af27b612f44b1896b154222744748879038213c40ff863109460854075844f05ca49a44da84dd21f60c6c18e815f0a26207c7ef49458ae620923e5d3f512691e2693483cc81f31bb440989450f124f4407c900f10263a1c39893d107ae12f466b87cb1b3541160f084290c621e7440547cb8d160a3c3e586fa928b1e247438731065e03e425e8cc71a86350434686fb128a24c482286ed1a7d41161978d412b56312a3c4c6ed0f112e0e1eb83ef19c11b0649f86c08f131e2407c94cf097a411440993d114362e0a822ce870e62204c9e887af20d2411260bd069182d3a1e4098e86a99f204c9e894cf0f5e204c19784bd2a2e1f6ca97c7c9100e1cc4a8ed0691ad9545e40993d1065e545c2b0867d0baa204c9e8832f2a2a546e3f187af129a26144b889312a3651161f19444aa2f1f8c3d79515129a26144b889312a2e546e6b98d772b56316aa8bc3e31a26345c2f194f69acb178c6b25515a8ea334aa86c24728ad53b69ed84c903b61db431887a10f4a498420986b906b613f42438305041a37cc01194ecaa131f5c1e853c38f5e4f0c6d254fb8c5a1e9aa4dc7af293528ce3d78a3312d53ed60ed8fb49be702641068df3041d53d62c094e58fb205dc2e64a33920628caa71c5610d05533e50f94438de235ea719c5610cf936469348a3a984b09141208b62980309149df831108712fc63e488068f1303e440994cf0f124f445f8900f0f62204c9e884bd07de3004602c7b120d21cc440387c9265d30063f1832f102612f471994f51c6d2fc607c8813299e1e249e884bd1a8634fc68687ad07c6538c6a3478981f2364440993d10f122fc460083d71809300625e881327a236441f7832f10263094a2983d7180130963f187af184a53d46144bf18f5e36445f88bfb28fa2fda6c8c76d209226e23c4c81327a203e4a2194fb0f11337e27994e50d551e2609684bd2a1236441eb8cdf011e1e226c8c3d71b2154261eb8dc091db117404788eca9f703e4a21881327a212f41f794faa9fb24cca7754fb8f5e204ca7d945320d21cc440387c927dd53ee1eb86f11b8533761eb8cdc9b1f0f5c6c75443865e12f4a7d88e79a6a33446b78d7508ba023c34484f32886239aa7dc81327a212f4a7087af065e204ca7494531adb1f8c6b68d7329eb1a344b187c9128e201c39886faa9d334dc69994e38f924a0440354e1a7d2514c55854cfa72e4fcc26e4ae5809602b2455c45d0f5e25ac4c28ae511d624c427983131f291e263d7828f08ba22ac27983a311d21e244b153f9889e546a476c12d09e6239c476928510f6165c9fc8571295b070431854858f5e520e1478a40a8fb1174a305397806200749cb53f381b2031c9f9547587c63312a30c68b0fc63fe2a2ec45d0d4d514e22e868b0fc61ebc7fc544392621a9a9fbc9311f294fce1ba93dca72f114422192cd854e1ae250cca191a793c4602580a681f3286c07c881327a23b065248a75a65e351a524c3ef131d22a645483a281f33c444098a7527a203e45248a2281f303e478893972886204c53a842927ee4fcc9e88ec107de4b329fbc08b2092137401280db25ae15b419b93af0cf54fce78880f910264f4419784bd0dda4fcc1f793f7281f0f5c6de53f38fc61ebca0793f30bc625341f18971288b53dc68b52fd8a5219f27a1cf4307de))))) (q (q (q (ReplayFast.packedGroup 6 0x10943e982cf88220b3c3d354b38f4a22c4212887588220d7443a54af8fc636bc6c6948592fe49fc90b48758f4a1e7440584110fda286a41dc425079d131e26384b524cd131e394883b098e21d457b544d8f6a1c8cab154458f6a0e6c34a87a6a88715e4ad954238c72247490552db80b64b6a9fac1470c1616a29f9c5d50b514f360e09216a75307041728776a74f15c42d053978af217cc2d0535587de503a99fc0d5047249d299ac7b5267d4b963728e6295b7182456d52b1872a2c32937c1471fff0f5c1f68b76957b0dac44d88c1063e1e941cd808d0b4e122455e43e58c1a0f92460c36b11362304902831f05ca023420882111b1f10646c74e018f6226144b188a7113a0e8c18e808d295d37c611e820a9b231ba43a94d4d838234ce1ca8425082533b61ca842508212bb63f28aec99bf33b47128e010fca30061b58bf18a86506a4dfc3950f9a2c324d7c36b0eb526563e795869297245c485926c91cf20445f844c78b4e1edc04580d9018e131c294851100921fc4052813f040a4954a4087f724e921d695884e29077120c2d3872901a61e8c34a84511fa6138c08880d70a523ffc0f341fd809202920fdc0010f6e07f4069883b03f621d4a2181fb24de21d40fe84df0a6a37c243ac1fd24de07ec00083ef0de21ec42708451097a399c3f2897f24fe26bc66f8b18902f1f9460443e5828e16a20fec0010f6e07f440d857b0c6207849ed8a8926d626520ffcdbb07b62f020fec0010f6e07f440b81ff03fa239c00041fd83f607f46bd881327a2287a0fec001151207ec0fe87b710264f44a599555065e15ec31881c107de39dc70a8c2d1ce2341c73d8dc9051e0f943448383112a21d20fdc6f103f5239e2bd94f08f1f0a3c1458c3e83f700043db81fb01a61e3c41dc81b11ce19ec33e86071a66137c2708031005e00742278443137e169c10087f10e4e3f4c3cf93828f1f252c0fd800124de137c40993830fa21e3c6b08d371ad6355431c8577180220ec9194c018f6e52ca3c7c1fb24de138426f881327a24e0c3e8879f1296113c01880010f6e12f43f887270e463f4c0e087b10fc626144bf927f1a9a1a2ca0792ad0c46482c3c78c0119e935367308e6b24163932600c28f11292c366c8841095fb1f5c564c69b0f4d252e0fd800107de49bc26f84e10a5200c4227844310264f449c1879f0f761f444a5867b1802169c1008ac91fa5252e270801d005e00c426f80d30fc6252c57e8adb0baa302257ec0d70f5612f40f38b0d082d252e221844f0f6e12f44a585a70fe2051c3918b651ac63564ada8d4c9297110c228802f01ae12f40f38afd0e4e105c9ee82e506421ae44a54afd95fa2ac2940c3e307f62d5a937c0010f6e48e63929562a09b49a42084c178f421e7460b500f87f2313240fc395103e044420b4fff811623ec01984430a2208142d34fd3882e104c1ad83049d3348943ee4e87851e30f2699c7250f6e29e266fc39513b9305e16086de957b2af456d4c098f564b92600c0d71fa522564538931074634cc35543f5851229021f2c08f277d07f6000857b15120f9431841fb800207ec3918c1683f70004544857b0c620f940008a891d3215ec9ed863103c207f40fd87b1181200042bd8a8927b618c40f08995112a1a2c74c81fd03f612f46008d011c1e0a3c0478cdf08aa0fd42d085a70c16096c5e2815704822bfc7ff4c018f6215ec31881c10fc625ac4a69069155e204c9e88879117e1cc499a84191802333e1eb8ce0912b00045448e990af64f6c31881e103fa07ec3d887e3097a340c44a87250f621f8c4bf8941065e3a1c73a873129b9225661481c1132a38446678e6a83f707043f184bd1076334c6b9900f03f61c94345881b0ac219ec44a867c83f72ffc6b9883b0fc635ac4c2896b27520914498887903f207ec09183130b4e412622a9464a01f2ffc0e089951a6e35ac667c08f12d621e49df4bef8faa1e9a44ac60704b203f407887730a221cc422a942283fb0fbc0fe800115120f8c5f7881327a107f674c8001151215ec31881e127b60ff40fe83e58e4a11dc1f2855d0b4e012428841fd8f5607043f18755097a26544c2896b11fa24c443c88eb03fa4efc57c8ccf024641a455785a30b4e27441a485d508aa144ca7b94650e722254a2649959fa613740188025003a26fc30389949fa7206c06385290cf6558433e41fd999a34c404784f303fa34ce22a81230b4d333e699808f199d3a663938001182f1edcab14aff8af6014c02785a695fb1c8c9cb4a2387de350a000c6f10001286e57f8304922715dc67340019226000440993d126a9263e1eb8d98922700046a3881327a2263a000c6ed0de2000202bc3d71b650006000832f10264f4402b8a230f5e244c50d8e7b1b92399c34487c50fca15d4ab84a1b80ae204c9e893f0935f39c4728920b1ccd015e40989af00ae27263da94b2935f000482684df0dff1c9450d4057800226bc47388130dfe1c9402b867b15fa272249ad4b512691bfe00089af11ce137c27080d90062305c18286fe9b7f15d4602c5731c851bfe9c187bb0f3e1f8c40984bd1b7e19f420b85d503821f8c60286fe9b7f4e0c3cf881327a20cbc25e867d082e17540e087af12d6253448d8971276e51146b04d8f847a10e260bc00109be2b2640993830f2655524d7c6ed10264f4419784bd135e) (q (ReplayFast.packedGroup 6 0x704a489217025e2e5222bce710bca175c5e98e51163204be0bb904c824b224c2ba87b1284625ac48d890315da16540918125025e567cadf94b3279a115c67094cb0dca341222bc7b107ae0b9e2ba942312d6246c0f783fd1b2629a4536921708ae12fc919863b0dca072c6e2886b21f60b9c41153cd87020e0cadd93cd1b2556fe3d8813f284625ac48d95b7038256f6699940eab3f224c3d894b31631224e09f959f265d0bae133882311260baa1edc27107b552ce3f287b51a6607044b58aed12361154adc8637296652d207cc68d21f6209417280f8a30b18dc40546218c6e1882279c4bf09de13cc3318313230a1872addcfd3003656d2adcc5750c3d56de70794ed1cb2485c73855b58416083c07880a8aabb05dcaae559fa846389c71e8e05097e4ea669993a919d9555e2ba9216a88f1f943f18e54a68f1e04a4d52f58f6a1a3ca23526f85ca023418e40d38d2a1a4ca9740d181a6034443ac65328cd0346394847924de4cd4069813f2b1617cc042809901a233b4aab86b9268e0a9c97a81c103a6008c21380db0a9e142425e887528464a8cacf932e90eb1ca423c926f2b1617cc04280d119da21d2aabc7a30d2a1044a9787fd2aad56ce23986b890eb21d4ad8c3e307f23112712c7e50fc63892acfc7af12fe49fc9db92acab171ca400e809f090e17caabcc36928354bd697a82a70736104200fc413082a007c1cd92ccaa270574ab354ed9cb215d47184f2f87d62d2250ed2f91439034e99a8729027e034c0ed94ed0ffa104c20a87a50f460e7404486351e5e027c2439513041d4cfe064933ea9db1ca4a7688e2aac70daca0d40d388f2034aa9dc5732935538629e80da803f021c00f9560a887546c208533180460a0417d80daa59b55e4a97528d80c601840dd4a37810e00a47e940d38e5204fc069926f146e2944a0b8a7087bb03fc95240d38e5204fc93785f3146e027c04c8021019e034ca0b83dd0a1214fc946815d299e097c0e0953b134626ec4d285dd03fd4a3639480d30a12018c030926f0be64a3495d84b5037528de99a87290be628dc042809f0f3e1fdc0688410a51b12d40de43dd95e20f74531526f8062007434992cc946f1ca42f98a37010a027ca22952e9a3700049984a1b972e4bac5cc40d19436034417d952e946f1e843d2858b0d72075c930413f88fa04fa48ec4bf23e90f660a3928d2916083a09fc6ef027d07fe9758639123904feac3944d03fe0f642bd8a071512076c32c86530b42169c31b86351a664d5c263813f028e05447978a37100a35b425a86e51a3635ec68e8d7d1a6e35545b68d770e66150c0b290e09a374fcc9f487dd12f2249c33585431af21f8c5b043d9a8860f625b0cb611a350f660ff83d9098f17542d481472aee35ac6aa85df16d90f66a2681ff098e0f646b694e11af635846be8d3724de3552a70d3f329023022a60c68d0e661bf2a40c7e50fc635729f9c7c10f7e343a263d35b098d2fde5b683e11a392d863e08c08957b03542149274898f131cab193f31579131e2d088fb098d2af61ec93f50e5251340ff85710f421e942be857f29c2558c57b85f302fe16a4ab38283097212d41018509097a034c55e8bf716c22db468e94c11aa92d86a4087bf0fba25c44b7891524ee482c2dc8d1102ca2d825fbcbf71ac218e46aa4bf7a90218e45fb548187f62d7a55ec1ff199a35ac6b494810fba23f455e5587871e56060a983a8aaf303441825577aad62d8c2f08d4aaad717a42ee8b5eaad3355c69892171acd559ea6784130456082aab1c7290f421e942be8af724c208142f9556188261054044951aaaab021c0448414aaa32eec2ef8e42a93b02fc064825f293954bea8d80332a3f075c7e9551d9a66075c699904d03a605f20ffc47d03fd546e1cd839d0065545e0438085041d5456128821101de06daa78c395161b10943e98b0c83ff07fc2bd81db0b4e34cc0a3939787ae0fb41f58b32946f49d420a80c500f6097c10641ff83fe4e5c94594f083ff1bbc0ff83d90b4e051c97c41ff946e07faa78c3d925f30fbc1eb83ed170107fe2b883d903fe1ec41f783d725f1533e105820f01e2097a937c54324dd52be0a3820f1fa64a3400d80a8a923485c9758e08a8471f943f18e66a5f336dc6d68d931b9218e4919526f897e508a51bc3d9266a204443ac3ef0dc70f5c1f58c708be728dc28743d98f6a0e5421287d31a6610440e983d9060a533c13e43d9884a0e54208904d01b20d7445894f10cbe17042d041ff83fe15ec0ed85a71a6649ba0ffc3ef0dc607fc2d085a7027e051c97c904d2a2a0f621edc35106090f6631b87b10be60f641ed8b3e8be736ec6d78dbd1b1a17cc91985771b4907fe2bc86e329e208e432f80c729c2533c3ce857107de1ec4a0783e52922097c2cd81fe8dc70fbc37187b5296a1bbca0746e38f3a1e943718875101d1b8ea8b944d0f3a52cc2b883ef0f62109c214940f11ce0f94a48859b0dc61d4c063825f03ff082c0e081ff07ae52baa8bd4b32a2b0fbc99a8811281d53c62bc94f0a9fb0d7440454818f7e1f046d24f2f83b64cd426687f50ffa52047979274a09b0e5421287d3209a0f52a78c7a50f3a104420982330cbe036429d8a1b29d31fb440454e18f4a1e84394933515ee1ff493084110466286ca6ec0d90cbd533e3d2879d084a2c32a5ac3951162) (ReplayFast.packedGroup 6 0x38c2069cc3d06f64cd44088125071e28dc394958b027e07fc52d8abb01a61dbc09f933510222aec1c78a3701a61ed414e952f1936573c71085df174a4a7c642c3df1b45296e2ea837b266a2044092838f146e562c09f85dd14b6008c012806300ce2b0c96685cb0ffa189252dcc3d06f64cd44088125071e28dcac5813f01a6296c394876e94b70e3c51b80d30f6a0a74a9795cf12330fe464641ffa4ae0e3c51b958b266a204452d8abb01a6513471f87290f6a498414e86b7038254bcae78e2103fe4bac372853f123238e42848947097a537a52dcc85282e0f8c52d4c85871e28dc06987e30f6a30243dd87bf0f4e0fec91b9435172d30f61bd9335102204946428c3d06f64cd44088ca71cb130f699a88111b4230f467d4da1a89a1ebc3f1838f266a20444a689571b42178c4df4da19cd20dac3ad873325c926fe3d7896b120630243c089be990b1f8c1bd9335102236843c495131a011e261bd933510221e24578941707c6298a3c4c7af06f64cd44088125071e28dca2687292b1604fc3da80d30f1225344bf896b12ae49fc4818c8524c20a7435b81c12a5e4edcae784bd0a1214fc9088fbe8f130dec99a8811024a1ebc4b589030f11371e2ba95c925d536863f189a98f5e0dec99a8811024a0e3c51b87292b1625fc4b5927f12061e242f28da1075632140a289a901a536861c7872924c21adc0e093b7097a143c66fc205075132162ba83ab0d72048c89c47898aea3a221bdc6ed0f1201ea080d479020203641bd4b8d8e6218dc47347898f12511c5c6838f027e32147168e54990b1e245c6813f2ad21e245c68ca70f122e3466f83f91909337e5c68789288e1eac5dc4c018b0617125dcc38f12fe49fc9e69556956b09c492b4789971a1eac09f8789156a337c5dc83f919552ee62ba87e50bc62ee255ac7ab027e399471d85e307c652cc6e34789971a1eac09f87e30f122ad46d08ce9180237fa6d0c7ab071e29b451b85e31b422a1c06983e3129a25ac6c5897112064a7ca7b951d2b82382a6d0d5c7187b0fe461e4ab58f122e3409f950d156a0fe46404ab5827e4abc1b585430fc61eaca0d4789971a0e3c55a83e31b6a4a7c67684252a3a1f643c44ab58fc62e343d5838f14da28dc09f87b52a1a380c55a84bf01a625fc93f920b1c3e37b42c285710b06485c2e281c1075634cc0a28da107d22e8aa86cb8d0bc615d43f18bb98f560e3ca4f4b8d971a04fc5dc9447071e38c43d7897f24fe4f34adb4bb9a52221ac5dc8b3f17a30f7c5bb4bb990d60fdc1f08c66971b2f445c68e6710d636cc1ef8caa971b1f8c5e8813f171a383467d8e271cd2150c3d79562971b04fc9488b8d1733323c1fb8b98971b4a445c6929110d62ee459e83df16e92ee694895bf17712f46ade8bd0997f257c3354bd18fca0e3c09f8bd11cfa38f470a85431906321ea1a8bd299071ebc6414bd1827e21ac9488bd12b8632fc2a18c8707ee2e4265fccbf16fa0f7c5a24cbf8bca1ebc3f2950c97a32f441fb8cbeaba71f3c40455cd81ae15baaded5bd071e04fcae695d3286a2e92ae9c86b25222dc41ef8b38ab9b56f409f86ef07ee326aadec38f2b9a56f437795d1a86a2d52aded5cd2b7a0e3c37795d32ba1575620c82e50c49574e2a187af0fca558aae8d43517295736ade86ef07ee322c2f287af0fca5712adec13f2b7a38fc4358da107be3262adec38f14da28dc3da95cd028a4a441d58b172b7a0a7406986392a5e394cae7c5831bd957363778bd507ee330aae5c36b12b538b671685750f562614a4885e7286a2f02ae4d491122d57063da95c0ab8f150c3d59562ab8b150ca8655c3992e0fdc5d055c18faa1e9c2b885850b0616542e28123075556fe3d7854319071794a864b8d99060fdc5c6475d86d61d725dcccad07ee2ee2adec5750f5e48cc70b55bb86d21d6aacfc5830f4d55a61fc8c90994f0fe4653551387f230faa4fc98529234a144df53cd8382345a744c38f137f26fc2ca4d2d871e345e9309256981749fc30f4b61848e52f2536c14f054a0eaa4dfc1230751257e493895e9127076c4494955ab6a013410749398e62239a453c01b005a544a449c7a50b123f4c00d951290d710944df463b9272255203dc6ef00f513c60468283063d034623c850880f704fc068812503b61bb427889c70c7634dc6a38d6b1af635f42a187e32b3629fc03d463b824a13c40ed8d332b6113c6068812503b604fc37683ef09e21ec4acd8d33265e407c9f785430c761f8c03d84a38bae3a2203dc94d1242076ca2b866b047a18dc10684a300f618ca31dc12503b60fbc6998b1889e30fbc09281db2b79115e29984dc870f048c1054125824a0e1c6b083e329e234421c3c13f024a0e1c0688d371ad652044e38cd312c620ac376845f1af90e1e0688125027e271c1c39481027e115c278863b245e520425f86ed0bc64edc0e08d330dca2d846048c0b0f82345a411c53f0c6e19aa31dc5e307c652cc68544f19a5a331c4b1882b0dda351422fc5432421115e09f8d430bc60f8ca598d18870f04fc69e8575290225ac48d9569038234cc90642e78256527a092c0d107de0494a7892ac824b508c3d8896b11d6246c4498575024a115cadf85e50c764fbc25f92330cc613bc27885910dca0f5c670845f097e1ec4a118985114e0b9c6e2838721f60c4c1d1463b9a66))) (q (ReplayFast.packedGroup 6 0x1ecc449857b140e18d430687c91cba004470d815107362b6a449c7ad06f6224c94884ff1a7a51f4698489390d6076c34587e30f5a0dec987813f1126352c4538d1316c626cc3e381650ae6176c1c0863712ca24242dc530f9b320f845cd4e8785163a1a700c28f07063802972c3830f8e253a941c3830f8e4a0a455c4bf115549d60918283075549762a19456a4a3179405a496185060e9a461c9571186258233cc4bd06d61eb43f488a1063e023490289631266519437c84550cf21d72905c08d1495230e44c88c320970dac21c95d51f7f36849024e65a45e4baa306c1470c1a168a72ec20b299e035411592749c771a2c37e4e239bfe52a270dd47f1fa537fe45089369ab31334a8d4a118286027c10748938af6224a460c2891661226e47d84712a3513fe94888110f661fc43e481db0992302c3d281ff0c6a26cc20a808b09fe1964213820d0022094406d46798a7e142a0ffc39b081207fa1bdc8110f9253141bd889b10221ecc3f8886b282a26243048a110fca1f8c33c81db00ad19e650887870baa0e7c45386790f4a0e7431a89b301a613fc31b823d041e19b40918921117a16544604a118baa1ec41cf8a0f0cf20704508896b1206246c6ac857525d6165409583d716e535661f683d716e928463d8896b12360fb450d4679a93a229c1ce8678941f0e7c3d881db1126229c4d9839d0c6e034c11e94bc91830fb41eb8b7086f7226c40887b30fe21c9403d837b118235e46688d6f06d61eb43748d750552315c1bb82892b5627c679c92509183226c40887b30fe21c9443587c900f60e3c9488e2d146e04fc69681c103ae074c0bd83771ab2570c50787af0bfa1ba44d68a1105961d4c16688e7081a18dc0088baf01b627c404c845508d611ec25284b3020600cc92e82012a620a0c46087e519f348bcadc48c19cba33e473286ad126223026acc60902a650ba507c7c910221f84ae185d51bfe2bb422a8a0e86f70dec5ccc61513112d7e34687c50e662af615a86c287eb204406c8d5886f70dec55e81db1022505403d87e3131217543048b990f5e07041fa8add16be0fdc6264d9190220b3429d8b2295bb2b749754b9996ba091c5cc49f183a6021c5d789f128c52af640887c9298a2af26acc4270cbe2c8a69fc47727e9302e2648a371fa6105c209801b004600b41ad827d0852036c2bd8df28993195c2648632957b0dec3f1889b10d652744c485d50c12229c1ce894b0cf32af406994cf04be19e40ae8207018e007423d84e30a152e6669f8d3b1a721eb48b7494b914e0e74069823d0f4a26cc31b894b0f5e52f24a5cb5d07c23432453c8a71fa5153e3e487b31c750dee716838f2522226c40887b30fe21c94435807b06f634b40ed81d31732153c9ad8d588a9f07042a78477173a366c711894b1c35153e3e4904b0f664abc66f854f1b212e663d9886b1a5a074c94881d702f6076c0e0837b1c5a0e3c51b889b10221fc439287c91f7e4d6c2fe86e9142226b45cc875311ce18dc0088baf01b6337c22a84a529de4974496857118153efe69681d303ae076c716838f146e226c507847708d611ec008858b071e28dc3d987c91f7e54ba507c7c9141e412e473865f0a9e14cc66f4a0f8f664abc66f8011175d27c604c850a935b196c24d85ca86f738b41c78a3725221f8c3d9889b10d61f2403d8d2d03b6075c0e9817b141e0dec4f889ad19be38ee95788e7190714cc32f49ad8a7e2ebc64189ac93e34a4422a89f10bae54ea4f8cba907c2369a1bdc1c10f5e1f243d985fd06f615d44f88baf1422337c25285cb0c6e482a56ec91b0249284692f8deb0cb6172a4f8c9ad07ee27c2507c7b310d634b40e9929103ae05ec0ed87af1c5a0e3c51b87e3113620443f887250f9238ec82588e70e62283c9578a1119be115492b87e305064944a324a118a7e2ebc56e875d14214abe29a93f909c52ebe2a7930e941f1cc434581c10f5e1f8c9578639141e2b2c25e8cdf08aa4b942f2866316a21d745d752e58aea26d2565d3b72a0a1bea507c53f0a9e157c06d8acb0eba283a957c5750f5e482e3f18e88a27300c42c5504b913620443d987f10e4a0e3c9488a371c5a34b40ed81d310d6075c0bd8e3b0b1a1f2432f80110a9e14cc66f846b08f654bc2c58fbfa49e495a66fccdf0a153a26917861e9c7717f43748e3b0f5e1f8c3e487b30cb600446f580db0132157c285845524a253ba71dc8e70b96126c3a94e2d884e0b341ae86249c3f165c54994ee9c1707049754e03a7ee26126ffcbb707c236ca6d0c28324ad02d625f845d2ada412c48081c1128e02d420b4d5999260fdc5ce43f59ab2332c1fa8c4e99ff1174a9d4ca98706329e2bb8c3d8f8e48b25dac7ad2905226e03d86f11135252e2bb894a93533f4c20b802d1351252e31c894b25d5296e22684a0935300c42c5827c91371ecc408872f0fe11e263d68a4089e31174ab68a930d590dee5da83f7195107fe166835d0609034e105820d0092057203dc07b01a604fe0ed8d2c824b1f8c4b540d3827e0dec99a881101a6049471e83f9192d0496069837b266a2044092838f289a1ca40ff8e5519f23994733836b0bc626fc3be87870fba524492b8adf113613c20ffc0d30fca07fc3c48cfe83ff1f944d440d386f64cd4408813f187a07fc0698e2707f2323a0ffcc3d06f64cd4408813f2ad2) (q (ReplayFast.packedGroup 6 0x18dc32d87ed2b7237ac48b893129de52a422a845d050633941d582050a1d2226683868b19f60b940e087b90e624abc1ae8acb11121d6418284bf08aa14fc1388ce5075608142854ad19126189417295a10382034c43a94230fa21eb45688c871cce39f42ba881312d6202c48d89c2990f21d43e887ad024a25fc48d89411c761cc49d988090c6e204cadc8e6895b71cc456d4ad190ea508c31282e50f5a258c44e8fbe9127034c449838f2ba2224c069842507c23382449c0d3084a21d4a11838f0f721eb44498dc91b6e22ac4a689631b2622fc44e92391b96412c12394351701224e1c787ad11262b42520c7ad129a25fc520895712821d6c1878e3a95a30f846434a199cd248e470644ff827e034c27f8a1919be1f449588ad099bf1094568c3e326923432444c8891c75286627f813f0fa2252c50c4a1f922a250c30f8e3b143718dc7594a19871e0f8c1fd943516e113fe09f88751c4a034c6778e3d1c4e13fc6a3828f0f5a26144b18931113a0f5ca328da308aa33b49d482e5097a12fc56892051c0a023471f87250a1d13fe3e884ff1297109495844ff9b460e3c1fad43519bd0e1e3d68cef1c7a049448d838f0f720a0c93081c1242e188c7028679247238fa09fc13f070e034c50c83f507de53c4069813f070e286490683f581a639c47258d6b07ea53c46de43f58ae61a2c3f187ad07e9128e3e388a2870f0e1c1f7813f09fe0e1ca7893f309465204453c5e31811128e1f781db1a66178c50f87e303b634cc9f98c08870f13fc09f80d309460e1c45385d707ae53c46d648a781a60e1ca7887ad284625ac48192ad0aea165409183d7284636b456e8639038237c4a5e4387a8461eb46aa8d6114fe35ec09286391206246ca5e95b9287208f40e08386894713fc09f80d303b634cc6ac8b1901a604fc27f8d5903b634cc25180d3027e13fc6ac81db1a661eb43f1868b130a24c4453828f19ea4a0c67048a78fc6034c0ed8d3309fe04fc7ca83d71b2629bc5358a1b12961e9445386349ab3076c69987ad1a3a355453f8d7b0f8e15cc3f1868b293648b422e8381143634da696c7ad0fc6380a67bc7450cbd13fe069813f09fe53c45244a0f87de331a4a5c1db1a66283c4a54a1b83b6132451b854f24c2105c2098fd324d210a400d827f1be64cc227fc7ad1c4238f46a387e309fe07040ed8e651c4d13fe699932e87d31f7491294a8827f04fc1f4838f0f72034c50d84ff10264dac6969435288e0e3c3d6951d174e33da696ce711cb234044558e0e89ff0e3ca1a838f027e0fa450d84ff2a3a2e9ca2387ad19ef33dc689c575293d2e9e2f385d9174d33de1f18dae89ff04fc1f49447071e1eb40698d011ce625344b188bf113a412ca1a80d32a3a13fc5e24a1b87d20e3ca1a80d31c620fec5cd43e9827e0e3c3dc80d307d2204c9b58a1b286a0e3ca8e8cf70bc634b40e083e31a26371c6d58b7324a23622689c3fb16e933de3d6942319ee344c2f2824722de38249288e509a272e545e98bb10bae02d267bce432aa2302e67f8e0c943704fc1c787ad286a3894069951d143634b40e083e319ed2ee61f18d9694372e947108e27048e55cc8b7496fa4ee25ba1f4c38f286a04fc605838f0f5a034ca8e8bb907d2178c1f183fb16de2dd405a8b7c87d3389469681c114360fa467b4bb98f5a508c6898d2d03822b741f08b9517a62ee45dd4d139c4238fc5d28e052ae65712605c38f286a302c09f838f01a6547469681c11a26178c1f18d589a2707043d68d1315b935661fd8b751b8e2dca56ecdc91b5a2b746db4d13a8460f841d383a917aa2f4c5d88bbb16aa0a0c09186792429302e1c79435181533de6cb8d9515ba367a50dd22f1435302ea8e80d31816337e1f183e11749302e6d183fb16e12c260ed95a1071e1ee470d880313652a4e5498f9495df2a4ca3244efa7be13ba1bdc1db0af6302c31a88fb1ab1034e1bd807b01a62bbc4358db895df034c1bd807b15de4a441f08bbc95df0f5c6b140d386f6034c5778d6710d62c22577c37b01a64a445e0886b07c236ea56dc4bf159522ae3f188aa942b1f8c3d6867920d1034e069898f8bfa2622449cda114811d8e1b695912951153e016951e8a0f2a941d344ff87c206740c993c31b31034e06983e58c1226220ffc8111646364432f40d386f61eb43f1868b09fe21ac06981ff07ca333467b8cdb19e615d41fad2e513090f965cc837b10d61eb4a4183e483ff263c69e40d390221ecc3f8807b121213fc06981d3071e153c94883f506f607fc675850716a5183604f821083ff0dec27f80d303a60e3c2a786ff071e074c1fa87e30f5a258c499860d15de32d40ff8289209118363f187ad12c624cc1c795630a7e38d466f450799e6176c67b8575142a07fc22a89b483ff021c5d78cde81a721ac1bd80d30ec607fc3d2860d1ffe0f9668983e116c507fe40887b30fe2224c1f281ff0a0e52ba449c7b30f92386c40895670b361f823b1c38f2522054cab340d389fe2e6406941ff8f922044107820d03621f82036c08b00d9034e40887b30fe21f244d481ff082a10a41ce838f00f6527472e80d31126057407880ff018e0074028865f09c6239c28587630e5d13fe43a84fe914f076c2668a112a35224e12f80d289ff224c3d9807b10221fc445384ff12131bc439748a790d60dec7ff489383b6) (ReplayFast.packedGroup 6 0x4be42798395071e04bc3d281db1366195c31a84c7028e0dec9f9957706f61f8c604437b825e0dec94584f3072a034c97c84f3025e0dec9458395071e034c5fb437b81a60dec2798395199e0dec097868b0fc613cc1c087a50f5a0a3c44a8984898f169c10784fd13a10dee09787e309e60e541c7879f0f321e943d680d314aa29444868d611512076c31a86370cae0dec26e89d10886051c2638b6116d9346e3f1948489e7346c2794d598faa1e9c56dc6992b0913ce06984f315b653c4a074d2f893e18dc5184d1b87de2b6a686cafd0065321e0ed841295bb11549d34adb825e13cc069958129e235b2475c4710b4d13ce6868add184e2b6c2ee85e90bc623ac279812f1aa24a2c5b448eb9992331c9458b4a89e71a2c56e8adb0bd2175464387e5184e1eb4069812f1a2a4a2c2bc85a1024a4d6c22a88eb123626142798b5a9a2b1a2c2ee87e50f5a55ac2638d3f08aa04944c28d2f11d6246c279c93109e61aaa56dcadb025e2b74613815125164a0256dd4f1190e2b746138817a7e6205a0a8d41713ba15e494587b70fb228dc676904d15b652d413f85c102a21684223952e99cf17742f18ce69a1b0fbc56e4c87a9e204bc56e8c27190e287a56ecadd1a1a04bc56e928b01a6309c654d2f917ed2b76a788d1501a6309c4868add038232a256ec6190f5a0f5c56e4ca981a6309c68a890d0fca1eb420b82e51a361a2c3c4828f19c232a467a4d1b9a0e38046e4490d825e034c3d68d7b1a3a355409286390aee2434919926d1a6e34fc5b64d15a9e2309c68a812f01a6321c9564d15825e034c6438d609a1b1f644a54c8783b6104c3db857b1512200c70d4c27ab0204ba584c5f127752b6e826951d0af24eec2e094b495a311549fa4a4b84020ea24dfc3e318c12516392855d1a36142431b84bd0c3922264a2892c8ebb1f6495346f78b061a645f7429188ba1f2c7ca413f8b065122097c13f00f60a4409782e785ce0fbc6b142e7871e01eca1a83fb17790a46097807b027e0a4417394f10cf30f8c1f78d1485cf01ec17383e329e23702173c5e300f653c43d587e3130a0f8c1c782e7137e36c2173c38f161215c4a48429187c653c46cd412f827e034c03d8e3700f6034c1488d731cee1f8c73587af12d6240c48d83b71cc20b9c5e68c13025e34cc7058e4c89ff109460943b783b634cc60942918f7201ec0698d031cee1f8c73587af024a25344b18903123622fc44e82911cc215d41db8e4d0fa213fcad0862503820b94aab93b72b72222470886f7247239e482586670eb913fe1c784251b860f84a1a8bcc876f0e3ca1c92eb0246070493083aa85230e3c0ed887524c239341d58123287104fe1db829109fe19e409f8875288e1f44525941d0d161eb41f78d570aea2b6c9064a4b876e19e4148842507de4832148c3b7027e1f441488a4b1296336a525c3e30cf10a4627f8679027e21d41db94470fa21eb461395a103820a4472a857512d6253448d89570c3e18dc405880f10261cc44d78e6e85231a2c31282e50f5a07bc4bf89410dfa1cc440488130126395c2ba8ad081272abc34587ad12fe250437e8521129a255c1b58c87149651843b0829101c6024c22e92e90a91309e2128c27071e141e3d68506990f388c9024679827e21d41db94470fa2034c72c94ed0cf2034c738868b0f5a2b446b5868b0f5a503c56dcd33143633b2568d5a10c4a286e0e082e5111304944bf891b1282187c50d86fc8cf30edc06984250cf2503c6b54679876e034c2128dbd071e0f84a1a8bc4876f04fc27f88890cf20edc56887d107de0f8c9588cc495a310941f79474876f13fc33c813f11122b441f788750fa2520456d92b10bc61eb44a6897129ee0f8c68c91a1255645d41db8a41297a1cc46ac4adba562287a568c4ff0cf204fc44488750832109450f83ef0bc61eb43f2894d12e253dc1f18d1923422b44373917495a31eb43f2894d117e0dac1db8438943f0fbc7684679827e13fc44488750f5a034ca11867919a633ec4c2928505ce2d540978cce8cf3321c069813f10ea508c27f88890fa21eb4686898512d64a1448d8ad1115619e4a418d7d1a6e204c91c880b0f3218dc50f841295a335ec17383d717a604bc6e446798f5a21d4a118963113a15d43e888ab15a20a3c90282e519da19e45654ad18d160dac3d68575076e0ec49588d1c876f1eb44b5891b130a4a144a689570aea08f4568859502462b6c90843b1929a22fc21c83b1076e48b233cc7ad12d6246c50a86790e6218746acc63727653436069887511121f449588892990f034c09f84ff111210946438ccf19a5321e21280d3027e21d427f88891126337c2128875083210a42138c870f5a34344558acb24721c943cc8a37290651845288455175e346c952865b28c5343680f8d7c990f508c4498c8719bf2c646bd4c878aea1eb41b58125129a240c48d88bf087208f456885950246506c56dc20b0cce287a568c23d024a246c2ba86650cd256e430e875d03821be4905820c95974fbc69b4893a55a3582444c8931111287e0e095b8937f15d4a4849179b6a48e46c5459988ba34b493a85989127178c1c789bf0efa3684ac14889871e1ee443a87d101a6224cad0862503822b446838cfb0d16222468488132472202456d8ce491131f4417281c119f615d46838a1f12ae1ee444493b31012)))) (q (q (ReplayFast.packedGroup 6 0x2a7e1478a9f08ba4fba586d4230f5a34dc6bd8d1d1ac21174345857511461f1c3e28d551aee2bbe324832e8707015c558879900f60e0c543c72f26810e0e03d8aef150e508c1ca838f0f321eb453a8b0d255a15d4576896b08aa240c48d859502460e0c10582110382187c9db8637097a2d843f6855b0a112d863f885050d052c961ca838f073a1e7c3d28649130e4dec2138429081649c45888b178bf6094c4e94b11959605ec2e98a1b25a92c36a118d7b1afa334c5208731130d2bbe1ca838f07021e9403d881515822b6445492f895b3508c3d68d611af6355468e876d0d1630f2251c45d09452b2e00b815d2a2d2b0632189b2956301ec3cf8386954b20549c24a878c7e519a02bca8700ad2a7e577956c952f0a243b14a87946e01ec52fc8150c92242450a951094373c5c52845999206166250cc1d3267d25166ff831e8c8b1c9403d881b03b619140118fd28c8b076c7da8413082e49c4320864528a9243640c86138c261f821fac7cd070d0b9e4a582e71b460fd46a349098852074c209476b8ac20b3c32680db0132540a1dbc4270e8e2022173c94b265d03e6307898880af015c06982e70f920edc3b680d30f92508c3e787d30f761eb43b580f9016a0494481859502460ea456540f99c0a38e425f8d1b12fe070407c43b78f92508c3c9890d1c4e33fc72142e785ce015c484876d0fca1eb43b5868b076e0e7c4c28945016a2b2c6998ced084a286a4a2c76d0fca388470292e51a3635346d1476b9c7a337470a43b785ce015c484876d01a601ec40a8a370f5a0edc05a8d37152e1ee409287f11352246c39781c103a61daa1dbc76d1a8e38143dc83b71351242603d890920351dae30f8637059d0b9e02b80d305ce508c7138c0b1c850b9e06982e715b22a1c54f8ac10fc633fa173c0d30f6626a40e9807b20361cbc40a8a37059e19341738a050ed6109c3f7d4050d090b9e307807a859f2054a03880680af034c27282cf00ae1e4c3e4890d0eda034c3e494230fa61eec3d682e71a0e3384345957085cf1eb406987c9284625fc93f84e50f2624343e9807b102a28dc14787ef0382074c30f86230c6e12f44a28455142a3c5c1734a15884e10441ae880c928b1eb44b189332936519471e47ef8f921f4c03d8815146e104c7e984270852200c011812f0d060e0e12992f880af0b3c03d881500ae1f941c187ef19de33d45198b551153094c435c55b26411fbe3f287ad12fe49fc4b1889d12661db4069807b102a153c51b828f10d607040e9861f0c4618dc25e93d11016201c213873111521fbc4a28f17025d2516341891384061432454c1d324720dec3d386870d5611541738b11142a2c5a435c0d300f6205451b84131fa6105c93889a9084e10a401182e528aa1fbc097831d0c9a023440385350a190e0e03d87b3146e153c06989a906f61e9c343838310d615d4489486b83821f9440a87ad12fe49fc30f86371f110e0e3f287ad051e1de202bc2cf01a61eb403d80572846399c7138cfb1c8604944b18a33051e15cc481889d177616549568253024633b4937821080af034c03d854f146e1eb43d9886b13520dec3d3868700ae1f8c5da8cd919d233c41c184c98f8e4c7a167c4c90fca0b3c45487930f921f3c91c8d7b19a635dc4828d7c9153132416787e500f6205451b87ad1152351c6bd8cd314a21db40928903123625345768595117e115409189451afa0dac50c81c103a64edc30f84bd0c6e0b9c213880a9433104c6c7820a915301ec1c3c81529710b3e16787c90eda1f241d383a902461f943d68877070d1db62ba85771c410b3e3dc80d313521bfc167850716210b3e03d88150f7228dc2a780d313520dec16784270eda1e9c0e988a92a5e09d41d348a9888e1144173476d829e0ea237fc76d0046005415583a68993034c03d88a91ac235746a494811a761bfc435868b0ae6357c6888ccb102a1eb41b59563076214fc11e84c89153269445442cf859e20224d2d29f2a3922a606988a915c2297c94883e1134924363e487cf2846399c50c8cfb1cc624163998a409153034c3d68d170eda399c7138e43024a15cc481859502462a941d5476d83a628dc03d8e2d075204bc40a82010993183c342437b83a620543ce858b004a111c22782e7084e53f420842e7902a04bc285820301321a0c32680da825f158c2a880da81a701ec40a8a3703b6190c2098fd3208a238c7da842700461db493884c901b501ee1bd807b025e034c1738e6a91371e9444d4817977a178472244f3aa0a485a097c07b01a60dec0978e7709e6335a0a8c5dd02a113fe138929282a317a45d4412f82a201ec1bd812f072a0e3c33c415182a20fbc09743b78382346a0a8cb0d025e0dec03d8c27156104be03d837b01a613cc6b9812f072a304a097c37b01a601ec27983b71cc235cc09784ff1c9a4a2c0a892f889ff1f8c3d8897f24fe4bac27f912c876f01ec1bd80d3076e35ca279c38f184d0dee1bd84f3072a034c9aa84f3072a0e3c0698d6d06f7205c1f7881706f6034c59284f2912b051ca58481786f613cc1c780d3120a35ea263c28f115251921bdc4c706f613cc1ca80d3025e4a2c97c928b072a0e3c94044c786f60fbc1bd84f3072a0e3ca3a812f098e0dec2798395071e034c50f8d15102d131e27983950f4a034c0ed812f136618d432b84c7028e) (q (ReplayFast.packedGroup 6 0x1432302c177079516660a283ac8aa31e941e6454f84a619fa282c60513e63cba27bc9f307f22cc2263c4c707be0f845a444c797020fdc63843fd87f60f8c1fc8b32873b326c1f58d4686f74e5c62283e116610bee08981150f4d0b9e1288e5a84ab501406d80972a1d09362c4863081a7009437192a280db35f41b68c5a80af0be4676402587de56c200fc58709b9004e00985d5003e0e5451b807b102a33b4212952312120d7402b401f8026175403d801f10361584342867d00f6206c9b587990c8a093412a87930ac21c941db864d00da244c1bd401f8026007c2ea807b004a034c2ea807b05ce19249bd89d328be10a42138253073a009c56542e7902a22a417d82e707de34e217dc7db0bce2872173c5e107de2d72069c5d5071e242403d88150ab619f4342864d04aa292c1bd409389ee1fc2012d42d1349007e00f80130baa01ec069802514422894173809311361e942d042e7944a288440a85d505ce2c94324898713a62a9450a852f28090b9e45482e681a7007c009802519be175417d807b102a131c2b185511436034c592864926f6242450a946281a701ec2ea82fb098e205406987a507021e645608ad90fe2224c14785050eda32a41298681041a084431b81c10246187c53d83a281a701ec2ea82fb0fc6131c50d85510ac6205451b80d312120dec0978893038228543b6863707fa187a263c07b102a1754310868487fb1eb4917437b88263f4c3b2841685f7024c3d283810b46168450d812308aa226c58a84c714a9024e1fe82fa804b01ec40a80130baa490a00fc07b0ab60e3c51b95870f72004c2ea8815154a1a1411e825301260094173801f1c7a39442ed8bd285cf33bc67a85db16a900961c789090f721f2471686e90f4e0e7401180250d41007eac380130b32007c6d18dad0bb62e0200fc38f01a6007c3b6868b0fc61eb42a7838f1c7e0dac461875b05ce1ccc1bd45998f720e3c06987c90dfe26a22a7c5990bb6153c5ea45999ca6153e1b583b086f71f3c71c409381a6153c51b807b0f3a0dec4d4401f9c4e390c2ed8bba8027004c00f80930f4a0e542cc85a3028e245a380c5cf26f21722049c0130ed6007c04987b700f6206c9b585ef29e223ec455807b04a61c0247dc8fb00f51dae00987b700f62a1c2cc801300f61dac4d2c4770ab64aa42d4857d102a1a1433e8207129749342854917812622aa47dc60711571f6c1fd8a1c8a030b9428047ef83b618d23b5c07b03b62a242098fd3082e49c450c86410ecb008ca2a4701828e52bc2d4821128825454a45462184a632a2302c9f316d91666009860300f5140625e870087170a3c1458c42803f024c00987b700f620543f8838b003e140430287a50f3e0e6c2d183b710120c143b285990829181603d87b7102a1fc42808a0529e218143ce85a3028e32a2302c411146e01ec40a83b710162024182864d0eca008c3f745018f6e01ec40a936b084a181428087a5081616841ec8ca88a0301ec3db85010b46188410093188c4310a4213807b102a3f4c70d802310060e0c33e45018a0201ec2f784250852153c0c187b70c0a20549b5859d1952094c0db9515287a0842302c8152485141e12986848a0301ec21288150b4216a43ce81470fc232a200fc38b00f6004c3db88150fe21cbc28382fb0f4a168c2d088fb08e2140400f859984021a1217dc07b102a28dc484841100ae0bec1ae88090f3a168447d84712599015e02b839c8a0f01ec00987b7102a1fc4397838b012610941fe87a50b46051c654879f0fc10ff62148427084a01ec3db88150fe228dc1ce80231fa60ff410085a30f3a1f8450d43fd902a1a142808a2f14350e7640a812f0cfa1a143269404871701ec00985ef01261814303951d19510e0e2ac856d28c5042e34586fa8127561c009405780460c12009c05700260e3c1ca93f10216004c1ca838f0f320e0402b807b0126206c9b5838307de1f8c34587ad27d211741c58ccb198a15d43e088a2871722ac50f40938216004c1ca838f00ae0fbca3a807b03de024c8ba43838f4a2b0403d410b80ae004c1c78395149102d621194628027004c02b810b29e20e0c9f894f1021624240698a37143e02d41f7807b10364fa4538838a870753c41c1438ba6d61c943c983b70ed50e0e02b801302162922092c4252555042e06983830216049455685750fca1eb4a4f41258f5a1f8c68987550f721eb41f181250b32245a085c07b0706034c7128b0110361ee49b58bb90f5a0f8c092898512c6361c48d88fd128e12fca7b93b91b3a0b941978621082d004e1ce805700260fbca7891748027034c1ce80570a0e004c1f183ef29e23462009ca3700f60fbc0f780930d161f8c3d683fd1402280c6658575136a118422d8a5f19921efc3ee83e912e222f44b2859504d2042c00983e30715024e3f187ad0cc2024c520948318120b943988ced130e4fca283ca23141e0dac1f7807b102a1f6c283864927a245ca283c7db1a721efc3ee897710561d6c3998d410f9e252c8b9439d80ae141c1c183e307f650d45be438380f610949bd89a480af015c558839d0705128e3089318873b01ec3cc881b0fe24dac1ca838f073a1e7c1c087a500f6206c56083b7284629d45868b19094619244c3937b0eca10a455286830bf6095458844a38f5a1a2c9568575153e33d467284a319c1) (ReplayFast.packedGroup 6 0x179c5e14d738f261e5c03180670b9d2a6e1f58d72946b095c34249c58f6e1ee454d89c5025a28d293bc7210d2e1c4a93ac2f906020aaa55ec7c5157949be3a48712a4d3025c19d52638472197a6a6c3651a99489636f9225077a1e9a912c35f2a41488e9119224a4a3113c31384e2a4870bec019522fa8162c1a912c6e91789488e1fc8b3ea42b0124056520d89061682489c9130065332e29d8ccaa4171344471465d8fa21974405431184660c428f3c21b042a087c84951a180b2016c02f8fa6a30b086c10a8f98a2eb15e48b9c7d902ee173a8b8c7b70fe103be3df863924c5010e02180eea2df012ca0c512d80a2168287fc577294541dea7d84168e771a5c39d504f82220454318504d899a114a2a8c79d0aa1412e13783c306be0b12002c525000941263a9853b101540961ae830a882b0b940e083ff082a376a7d6c67d01fe1a020cec18b033606747d6501f84fa0c0a80ec231081a4e1a807c5332a49403613e926a9fff086483b4fbf888214742484fb58c06168a7cac11b0305100e1c484029f1308cc0f24181846e0602797c193047a40d4a9e4f17810201fc7f84ed18a3614948134eb381d64d4a1acc27706b20b12737cd89008e03149674aada99e08a41054117822e2ab2732c04502b911262988449094139762fc948d0d7116ae38e85aa89831d64260810a9cb7190c3184e57821e05fa72ac3610595391611a81808c83190497e862e9a170f8c1f78d0a9c6b1f5424f86de9c5b05dc0de4e25829a0eb2711c6390cd9383628a854a9c1722ac019813907512e061c68b81144138263d694970efe1df43bc4e03829a182c2d24e0182a64a3a228c7a10c6218d422884569bff14cc26d4df38f4a1e7c2e64deb9bd62d4c2f18b4e9be333bc68085e516a937ae2f485e719d52d863dc8b608e7f4f7439f87109b8f159496f4dc189b218ba2a7c6110a9d35363458933128e35343544dbba1fe1bea6dac053062536c627c94269b57194c9ce4da185fe0bc403d4d9f844e07926cec0ed262d366e02c93049b1309bc1624c0b806e04240f880e5039a302c9804ac38a464d6255dc5170b624d62513c08906b2036a4f7c51d0882123a13fc307060609fc38845ab8d221c4a130c9ef1b36367456185ab2a66289c032806307ae098453549ef87de366a130c3d10f4a09823d8c73d0e2516ae6ce8d9b2a66289c4f785ab00ca018c1f783d7157629aca0b83cb07a22a0c20c87a50fce367c3f387b100c6018409181b5047a52f43f486370c7222dc57094ad1b11367e3d894ba9b3b2e64a994d9baa66276c1fc8b9914a10986305806300c206f49fe82609b2f10648c24d918d2e298a6c7c8d524b205a2561c3ef1599268e4f785e90bba175456193fd134526ce3cf879d03b64f1c4d94a27944e004452887d31e2d289e1f783e30fa6289a6c5c1c925d536261c284029b0f182ca094d6d82be06ea6afc06500c60e3451ec7d307a127be51e89ee9abb204ca914d4d9c760a0c172833495e325c445e954494c71c849f54a3d87f20fac1ef8af1147a550c53145ab8b562b0c55d85d715e1352636e88929a774a3c1564a0b843a282a28fc6370a3d1cee38d873a876f204c1db4d1781464e62551c72d15452bde3948af69a2b1c7ca734b2390222c8a486c7cd1219344e018946a9a231f8ca654cff8f5a52f2339c22b0ce5212602d88488013016c0044cfb8b22119a67ac7ad1299335e3d69494999320546644b238f92201c1b18b228c27184c07c8cd699d31f3c3a888088c272df467488150f92184a678c6070b4533a66e48cdf87f231b266cc7452801335e1fd8dc8999f17646044ccb86ae51c2664c6430d053316122866c99530214045850e988b021c04586349227226c4894c3d82e20f42077c0ef0151309e3ec85ce98271e8c3cd83ce981721a441846db8db61e9a602c22703d930061cc81ec97ef12fc87d4bd38066075cab04bbb8b06114a282c7d92b3d13de28283ef09ed245e152891697734f9469b4bb591da35825d4c2a7170309bc3ae4b61871a512218bc2e9062d18fe31f9430964b11d42be85a68e771cec3894b198faa413a588c3df19c129c60438089082d103e0a18054862b103c1814313811629c2188c23908250c3e1879191204a0c4c8bb430f86220c3c18a901c86234034188917086eb02fc0658374961b04f40ec820e849b07641264b018b0253ca544c0d915112b661a883570e252b2e1a8830295630ba42004aad845e05f254fc0d525dd2a26063837482f708bc08b817a94f708c40f64a75805a4eb2538c4430065147e28f91e694bf0d6c1854a4b889e136a524c7a5075129061e883cd046a05f251bc7af244528be3da8a1d0f6a244c6004a23997a0fac6bb49c78f62271a510c1770eba4f9c50fc35f058d21b6084936710da282a50ec38d29e5286e2668508943336dc1ef8cae942b1db46028e26941f075431849178b8a22ac48b4a058fae226c3d346fd92821bf2501cd5514030fac652470387de1c0a4d4c3d102361e9a4d2cd2b05d235ea48bc13d0751244e3ec904e91f70fbc61847418e2e1d0418148c3827a00ca455c391072600ca44dc3971135140e026850291370e64019489386c20b1a3b5c203040a06fa3b2c3ef201d1bfe1f783f9188d1b8e0ea824b041519163ec858507321e9a310c211041e092c0f6461f8146))) (q (ReplayFast.packedGroup 6 0x1edc190884b09161394982830d0eaa4fbc039959712a63afc75e8ead068a00dc980882f1072223c47c82ed12da152c50986f51dae02e4758924d0c32302a039c7b50f6e212c24584e5061a07bc10680911d7a284c479883300e5284e3aa896d0a963b5c2898233280d21be3db87b91e3a3cf475d819b012207bc0fb8ee310cf01440af400382ba1ed43db832b1e7a0134001861b88864b7a001c15d06563cf402683231e6a020478e819b00b24c143db87b90eaa3d0428a8a132602000c01b8ee302be08140f78f0d142e085479d886710de21340e683490c363d2c4028f4890cf14544334a138a2a20e4433c8f9142612c47a3415d8ee20dc4186875508aa00eca07941706563d140cd9301106620e4479815d1c1a3d020aec32b03364c0441788671e8a0c8c79a93050f6e1ee4393875511f225b47a4853302ba3acc27289930142152c0af899b0a363b8c7868f4b267a20141ff8f3a9d671e5426f88358ece1c4a0aec6190c563c3410a87b70f724c04605882f106a3b8c433887f0092057c0ae81ef1d6607347a3810d034e3c12a0bc30d06e21dc4a07803b08aa4c143db87b90e4e1d5428894171da63aec19093ef10964c0441c88f912da3b5ca0c853b1c1a3b3c26d86190c563ac410682151816565c7564e0d89ce3832a0cc7951db21c4c28d84570a96139c7675417a60a0c3401d94171e8a4e3441f883303364c02a0bc03b0f6e1ee49f79301012220c40f781f7107a565c9c68ef6a81f00ec3d987b91e3a3c9c9738eb7271a20fc41989f326014ca63da87b700364ca2a03c7b50f720dcc39392d7262602149b28338a7ef496441a8070a60b1ee401687b306e24ba437382c7280e4f92977c7b30f6e1ee498292ef0bae17746a352efa60a1ecc3dc93f725dd4c163da87b3260a4bbc2ec8e6b051632da982c7b50f661edc2eb85dd26094f963c987990f661ee49f252e5a81a4b947a1540d8f661ee47c08a591e85501e0b880d293b327641e75401879e034a9fbc5d91ad54fce0ca9300a7e3523ca468338909700c400e884aa7df1ecc9ef53eb875e034a9f4c1ad27cb0f4406953df8f7227ca39bc3490e6d07860f095a0817b02f400493dd801e123a9e6c4170462104260ac24f0cfd2fe61278680964f2c9c60a812b17f14f1e9e693c6910f00f444353cd848e09045ef53c7967e091458e5035823a0792797d0351e5e54e29e1c24525412fbe2bc8beea76f09740df53ad84a6128a9d4c1532a2d4e9e0a29516958b0e2420d8a5c94fb1f9c3f18a7c954f2a9c2ec85e315892a9e54e85dd154d277e1f789dea73b032405f825ca72f150c33853858ae617642ca53798e524de27f8c2e9011602140448087011e40647f884bf039229f2555c9b10bce2aaa9bcc48319514dae30193ca94e71f943f38a72a6c702140449362a6cb005c01482aca6bb1f6c27b5355810a02243f68338a6a70d1c42452ed8e424d72834c7ad20d1225e17490fa8dfb0c5c17486fd112d2116964920e838b021404492ec8387070c0e28844a6931ca423c8ca894ab27fc1f58a549f9f022404393649f8b3f1437c8fcea67f07cc12453318112021ca06532f8906556c57b4ac98f9e2b2298fc02f0b0e3e2631a8f890c5d3a6674c94eea61f4c3c17a9442a61f00cc0f19560a6130224045885c83bf1cac24481de94130be450492cd867203cc05352a78d2a0a6c57b52a38baa262294dc65326114a4e3d5895a9ecb495c9fd804f24e917e6a4785f90e2533f62ee8cfc959b4a4c1f7929307424ba44d187b307d62b349538f46959b3d94566929307d64a6c091812d259a4a8c10852cd8f662f92951c7b50f724a8a7b2d29307d64ba456689a30f663d94953c5ff19494a4e9748acd0f661ee494992a71aa93d967b284371e554a9e09187b30f72034c0bb92a6a5631174a7752a78bfe06e2951c32b05514a6e3d987b70f720e72666cccd1a8d4a4e1f792e902461ecc3dc83f901a631340bb85ff0f261e5c94d4d7388ba3122566c7b3159a35cc500c3ef140135ce3d987b90eca3552666c45d1a6d2b3609187b30f7213dc2ff80f78f261ecc3dc84f70f32034c9538065259a03da4d1c1230baa4ba467e92b113462b3407bcccd25261ecc3dc80d304ba05dc07b81ba999b1e4c3cc87b30f721e5ca8b825101a605dc57492a729ca173c1af853725452b3695887b3138b1ee49878ccd1e86178c50049a3a56217543d987971ae627144d18acc999b1ecc3db87b9199a34e298cc49b0b9d05ae083816aa62f3d143b88f36a5634ba42ea87b30f724ac496680d2a60b38dc1458c9aa56333f497482530f721d949584d638f661ee40694cfda5d217540919305037d333653f8d4a8f1f31446b1828919990a1e3c78cfd050e32c2982d2e90baa048c3d987b903724c14987817701a54c3e3d987b70f72323471083f31a714c162c884b7261e17543f586850f661ee4982530f89663c92982c4b31ee24bf63348f42a5f319a47a252ef8f6a1edc3dc8e2919220a2c69e52e98f661ee427b488b91161a9a972c5d514b23c9c33286691f094b7e27e848aa5ab039c97f52b18f661ee495852cd8f2e1924a7252b19aaa1ecc3db8e21025a306a956c65b270515b62b68a34a5470b9c06d823304154a4e3c98797045a08a42e64e2b9c5617a45cf52918bc6179c5df5283983204ac5ff52818bc6) (q (ReplayFast.packedGroup 6 0x29c02c8eb70d0a4bf202cd2e904a60162053c7b30f722f641f78be480b31ee43d980d3075e4ba47a192ef0cc62b3476b8ead045a068c12e8eaf04020162039c0e700724c0441c88f9106221443dc85ff0c2209840398eb7036206ac7568eaf020e0f1a039c0e70eaa25b42198ed71d9208e4a2a85130a6612c42a58ecf09ce3b2a02cd2d31d6100de0f7800725d2000c073800100724fbc980883911f220c444088510a7e1c9c03493050f261e643d987b70f720c343aa80d305be00dc22a8e0d0a223b3c0268ead02be006c37393f1144211241e881a7097501363da87b9258a0e840068c531ae604d201bc1ef1cfe1ecc3db87a90f723b2c4338ead258a0e84566800d04d609a409a8c5b0ae61efc2ec88a2800f000c073800100724fbc98088311102214441e882f25a21c9c141833905ca1ecc3d487b9061a254c048938d09ca13a40f782df006e001c96283a1159a00341358269026a316c2b987bf1bae48b462b87e705f21bfa01bc7b90f66034c1d7872705060ce498287b70f2e057c00e80511ede01343868f750dce4fc47a7834d056d001e9f7830d012207bc00180e712a613a4272800100724c04418883d271a20bc968872705060ce498287b70f721e5c7788ef5088601343868f01094a1b9c77993f11dca0b4ca9540038f661ee44f987b30f7213dc393800105060ce498287b70f720dcc1868003000e01cc0af801d00a2057406e895301224dbc417803728ee1dc479381f31e3100de27280dd00fa01643db87b90f2e1dc47b48f27032e08640f9804d1e321c344cd8f871f0a0d3c2938928800f06c40d18037000e01ce0f7809102b9001e3db87b902be00540288006806f1e4c3cc87b30f725002003c7eb0456515412e85591da619f406e89530a66065a001c72700020a0c19c8059260a1e4c3f5830d00063bdc756876901ba02449b78f0103de20bc0038edf0cea201a003c1ef00fa07cc76e94771dde08641a789292762149c77a899b1df9000e393800105060ce41b9830d000e000a011c5b11345001e04480690f261e643d987b901a60e8416f855713b64c4c0b989d90369000e3d987b70f723b4c04881ef03ee07d47938f19149a0e8456682df18b6312c30885d91f01000600080e7004600dc190884b0f6a1ee49b2800306e21c9c3aa807325d2061405380071d964bfc41c88f90a96144c28c85171dae4e8ca3840078e4e008c01b83211096000403992e9014e061407387b50f721d5402982ad04de3af43b38ed90a3612942a58ecd11e61af44698833000e2572053c7b50f6e139405380b380a6122a053c4e5030a039c02c87551d96139c97f8ecf105e20e447c8767119e3afc04087950e263b64a0c93b50a360d2476b8ecd0a9a24a421e863d091d01ce000853f004600dc190884b0f724c143ca87b70f2e1c9c18680a70a2201cc27484ed1ede4ba40c2809103de20d4026407381ce1ecc3dc8072814f039c3da87b30f6e1ee4029848b09ca01ca000c023006e0c8442587b50f6e0c349f7800100a6122c272855d1da603744a940018f6a1ee401b93650046000c1b880b900023b4c3b48ed90a4e149476b93a32635000605c80b3260a000c01b93ef00460c84425830d014e254c04884e503de00040cb87690cea084c7bf85271ef9084e29084eb1ee9065e7b884eb1ef102e6011815d27de0c3406e8953004602e40aec7711da502e62728023006e0c844258003260a1ecc3dc8373061a1d540538001017213ac7b88f570ed23dd44f98035260220bc46d8736817300d403e80591ef23d643b48f7f06924ba40c29301012220bc0f789290426159c12e40018f6e1ee43cb845709c24f2402680010c6207bc9c88091032a3bda053c3210f2a1c9c41a404d89ba115c27080d70002079431840378172008c75d803501ba4ba40c29301107223e4186809103de254c27280030f6a1edc1b9875509d213b47a08f3d088612942458f3f00a2145c771854d03ea19845268f0c8047065c0ae802306560c8c3938755006e028c3b384a50a623cf201bc19700ce0574011832b06463cd404080850006016498287b70f720dc4393875505da3b8c01b80a7003602840268f3d0a6214e46658d49275e3d2479993f3042614641a292bc8a633cd43ca87131e964ed428d8f41087e223a053c19700ce057429f802306560c8c79a8081000601641b983710e4e1d5405384e50ece12947a585090a360d24298884304264eba0cbc767032d0bb6024815e832f05741958f3f0a2e008c1918f3500060dcc1b887551e960bb430d8f410df211040cb84e510de152a0cbd329275612c43738203040e3d1c1638f0d1dc6065c799803702124c0441088308c3701343da87b70c350bb619583231e6a3d2c0ae8f3f0a2e008c04280030f660dc43aa8f3d087a223c7a082ed00ca3ccc35e93df22a10bb6176853328e1223e2738e0d0df221be47888dd09850bb63c987eb100d057619580b986ca4c5a011c32b06ca039c98b400386e2000c07280dd1e3a4b9c75b400382ba1dc43da87b706e20c340018f451ee24b9c190805327de3b4c425954b12a5000e0ae8771260a1edc3dc830d000621bc0118f251d964fbc04881ef03ee565c77840238642212c3da87b30f6e1ee4393830d00a6122c272850d00463adc039c9f312a5008e3da87b900a60ab413782630046) (ReplayFast.packedGroup 6 0x63c8484071833e54fa035d3cd03d501766f58df0807f226c9f34037806e00fc5f4812b17cd00fe0938129198d00de5a78b1f025a2d2a011c8130cb9001e3f287e71bcd000600080231ac60ebc02e8e910f261e6401f800707a23a540318229280e144c2ab87671d560d3401b85370a663a7c75086bd0882124446b92c3056e0af474983211d2d00de7518ea50fd61ecc3dc867d1d52198c7a140078ee200fc02e800100463a44982837306e21c9c3738ea51ac64ba43ca87990fd61edc3dc879727e2523ca468085006e3a5c74981bb1d1603dc00383a104524cac1e1867d04a6190474d84110a7614cc0f38eab0e263a8474786f907fe34a201fc02300024ba40c2805d1d22358c3c9879906e206c40d58e8b07a20f3c032822b280e2b342548e9f007e3a4c373948c807f3a2c1d0803f1d1a041c02d85b31d5219cc29981ef1d421b9c098808308820b1c42782631039008e3d987b901a601ac02e87b30f7213dc25c8023035201c476f80a71e55008e25c84ab0f721ecc27b806b0f261e643cb81b907a20f3c2e78197004601841159407075e01ac1b987270aae12cc37393f101ba0572011cf471e0a3cfc0118ee281bb1ee43d984f704a6001c77d80dd1e1105763f5939f04ba38cc299850881bb041c1d0803f0f721ecc27b818503de080c1298131000e213c9208f1a80d7018402e93050f261e643d987b70f721e5c73281af034a06cc2518f2b01a60f441e781971e3a001c2e685cf093608e4a03405d8f661ee49f5823d00d6068c97481b50002068c974818500d63a343b88ea31ac6037402e8065260a1e4c3cc837306e21c9c1e7815d0dae4fc416381f30062144c2ff84a082bb1e4c3cc806b0002068c6b192e9079e061474687711d460174032930506e63a7c28b81f302ba01720f9c21701d61edc3dc808506460bb41028e9703de3a3c040810d25a6212442d834910fa3aac124924b0cce3aa20d1c4b901b9065e023807880d7037402e800100d6358c1e184331d35037697487710fd608f434280dd00ba01940cb81a31ac60f0c0f941a38f661ee403a807901a605dc0d141f38fd608f434280dd0eaa358c7b58f81281a05cc10c80eb280e144c29b853b0a663ddc2598f8b1ef6017c7b9834f0106139c4214197847a037402e93050f261e643d987b70f720dcc1b88727037201140af807926c6057419180a3280208f40dc804500f21fac34287950f261e5c3aa86e7058e00c499487670e2612ac2e781970472115c988851303463e047bb8f5f1ee63e2c7bd80eb087a223a0d1c7b30f723d0c00392f8832f1fac11e86850f661ee4972415d8e4e1b9c9f840dd847a4ba40ae81bc80f31ed43dc826f0559017611e805d00023a5406e8f530f261e643d987b906e6034c1e8807900e23b94053c0a71e8503763c987990f661ee49f484f680bb08f400087930f320dcc9f2806301ba4ba46b18173280e05741e684a30a26033402e87b30f721d547a185571d4603ac3338ea90a66492c2588ea11d563a7404184e7069a08fc421415d80c600049748d6302e6501c11e87b30f723a94038855725fa3a8a06ed3e500c608f43d987b906e601e403592e900e2037477d80d31e8605cc33494070aae3bda06ec23d27ca1c9c1b9806b00e24ba403181630f661ee40698f4302e6501c0538acd0f261edc3dc80dd0e061efc2b993830c6e04d641685b881bb03343da87950f261ecc3db8cd927063e2c29685330a6e12cc2848f770f063dcc35e80b9ab2639d2053c7b30f6e1ee44d18cfd00e7175c1ce407180c61fac34286810ab208dca03406b8f661ee40d684f680b3085c2d8816c809b145cac7400d81024d4a001c64d2705000697487b90f6e4c14001800d006e0c8c04280010f660dcc1b8830d030a034c16f804d03564cac114817700b207bc1018253000e3d7c77d8f1b04ce4b149bf88551105016628982df00721fac12e86610ab219f429b806b27561394038897b1062220402c406b80d212ea026c7b90f66034c3db8037010a01a43c98799079e0f441159311009a19cc9c1404d8f721ecc06983af05be061401c82030dce0b1c0388263105e20c442b8881258a3b6c9698edc806f081c176400d801a128c974400d80060c8c000803900d24c143d987b70f720dcc186875509ee034c16f8f43030a003417680a7036a018c0b994070a26155c03888311072214444088f900b2039c2a584e52756091476f804d1e4900363dc87b301a60ebc27b818500020b7c0018323007201a418681ef014600dc2ea800d036a048c102806b04ce01cc7858f0327ee4b4a039c2df00721ecc3db87a92afe20c44408295052602e47408072817355fc41788570f661edc3d492d31d0601ce1f78c8b278a326a035cf0f1e0e3c7c072898a801b061416f8039034e01c4417883125a22144440806b1dce4b1400683c680d70ebc16f8267257e4b147728edf078610cc77740599eba4b1c77b40378f721ecc27b81851e86000416f80d300060c8c042803900d21e643f583710ed606f420b806302e605dca0380071e563d7c01b84331f023dac3b4931d271100de1d787930fd6039c52c806b0a7614dc41792d110120f0c7a98f8b12d23dda003c7b325de2712001c00100720a0c3f587b30f720dcc3938339000614fc07393ef260220bc42b800725d200dc16f80731daa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b0a3d8c71b0f61289e0328a269d7717c49f04c83902a320a75cc7d125593ade03e8f169a2700ac68948a38f5e228a3bbc7e50eed26a61cc89a88e831c6c3a0486d843a21b2482c7e3120928763dc8a1c9d6b0ff426346598cb2411257ec39715f93ace07893aa904318ac4104e7f809e4a5a6bdc0df267d0b2616482c7075e0cf44244d798d0a1fb42844315881a030c0628a7b062a04440cf4d758f3a568a068c7290ab603426b7c4b70966264a165c35f0595359e3f38aea9aa311742f1922e8ed305343b44d43a68e229a69ac1470c164f2a68cc53f097a14222fec5fd147d334620c87312765315e1b2853f0ec117f640885fd1a6a35ec6b38c570a861bc46bc4c5799a2350c2fe8d3525461bc43778d7918ae35bc1b68aa129d533466bd8d670bfa34d43788d790a864a8c66886ef18ae35bc1b687ad2835334630494811f0612b4a154bfb8e4e45c22fecd7b0f6617f45b48a8f0dde35bc3d686f10dd235e462b8d7506da258c882941b1266115429f8e7f132633425b4d21b00f517f65cc8b691a3235ec12d8b691ace2fec12292a30bfa18246a88d4302b615cc0948ee110953ac696484029d5f17fc7ad4ead8f7a3022755c65727053aa660487dd0f0a53fa752c57b11293a8e0a5847f0b493a8616082809af7397c6bd83871cbe1f246bd4e9f8f5e21da74ecf9526ae168a74dc60729113a5e23685a09d2b051c0df4e938c0e4ff2748cd5308253a3e3e98d33072a10949144e8983923a22425c7af10953a360948a8c9a330f843f087cd1a313a2e3448abc9d071ed4aa3452f8a5e186a66cce651036093c12b8cd9100e1e4c4b44e818bf6172a73fc6e91aea56ac62b4e659036538a72fc7db147d32ce65983f91ce12bfe2bd8aff269912be34284af036d26ae4d592fb26cd04761ca811d1b3d38ce7058149251d38ae26887ed0e2e1c543d087f90c5d38a632c86330c5e08c43ce880e941f036c32b874b0c6618bc9c3879d0f4222c4407837f0e31195632a8a0e9c3f023c90f831e9c331d2407087190e420aba706c7d31481224604088909be303f412f4deb86020a026f3c3850745375e0ed8fd284f30f3c1e8835f04f10dce38e87a50afa15fc2e283730b3a0eaa37dc4bf09e61bea6dac1c9080535ce02181b4945f0e345174b8197024e026b8c3eb1885358e32994f49a931c741b94ba982ee4acc437889b175125963f3838912c928363298a0c9a53194c2c08a469a1b256449e8abc99fb4a3c9c08149264d33e62ee83e89997170408b4cc7896a040a33ac6910dae1ca41b98d1504e2012c192867499071f3c326874f100d23fe3d788fe8ab314842ac4c17a9864332605c01b005a0562600c35f26d12e7e0a7813d15b52c9e5938b9f025204b45b34b9f973e049c6a04be981e202aa5f3c7e712992f4e3e7880a978f4ce44054bb1846a0d7c2174ba78a52136a5cdc06f0a2e55225a7c04f0096083a58fc22b04ba03142174b1385d25302566c9850f0a1a9a53cc45d1c3d298608a8e5e94b30e345b08d0c949b299c150873691cb23949504a178222079a509d15b09d640124f9c5890b0e17124f7c7b911561e9a4edc5ff2649276639e87d1102620224e2c717067214d4a9348af8836483c457843893471c7c98a430980620c0c184835d17d5266e2689372931700b400c82aa928b2514354497b8e420be419c496d8a861d624b4c72514f1213e0a7884e92bb053c29849538e7a2022478c173072a41b246dc8ab0755235e24285a6911b0e341d393e7053e05e401948858f021df443b4883911a52a2437c04f008e06ea42ac38d0eb9213e14f8530909704a443b4157805e00740ab48439a1234042a18ce4906b55cc41a85e70bd2386241cd2911c5520d6ab988351c9520de2ad8510906b55cc2f28e20905b20b482081951f5520b60c4818f1f251fae3f58bc5174a175c5d848218466320a40ec39518011fae3f58ba717351fae2f18b128f531e743d283ce8ee30354163456d9d6a3ae488944ef897e13bc87f419d902a000c2b680da80e3067403847698bea4eea3b3c393027a500a39bc72b0d711c362b9845d0b251bf600c813d2b691b6e39082f90e2d1b660aa8aff0a611b5e26893768d9b0a7c0aa83aa8ceb029406280f524ca0c12060c0c107ba03fc6da850c8ce71fb4287c5090a1e03d405246638fca1ebc67c461f8e5a187a32ec7a30f360f32320c7330d1a1bf230dc36328e5123e074848e8ab310fca2d4537810a027c5e94531871e0eaa296c03b00dd06ae0d5817c89870d441be426386a2098a251c7210fe1126e442883684f309e4163448f8686211a220c517042e06342d88441001602f2220c18d042e0f1e2d8800886f3145c98543738d221ae21b8c35524f905be0b7925b13dd0d3e36c86da868f200438587a685db201c3cd8710857b0e5c60b8afc856f149435e84908013002424742958b6202f2149c27d061509ae43088d9092909a692d816c84cf16cc24a426386420de2124c515087e130a0c8c5b1032205b211fc7571ae108de28c923c842702041a38846840f111ca2741f7846e05f20fac4251dd1039e115957c80df039c03741f38a6649420d4c173079d068e3668a60833f025c1084197828e0582003c7e3000d05761d3928f0257013c0ac40f787f62f1a06ec5e70bd238a2053d08f0cc6424a038c0711f72) (q (ReplayFast.packedGroup 6 0x1b4437380e1084a565433bcee9066d00f61c683cf253e01dc9ca82390f4e0c64aca830d007a022404283370fda1a1201ec661253e1aec0c280611c66036c21d89ef0a2635e49cf8841012a423c87090b721aa433c83e8feb00be00f4aa74095812a038c0758fe2812b20fc2a488f311ea234c43f84911af6432c7f3809521a5085684890d72172434486d907f1fda085402f93a0882b046402386e504de0ab436886cb0dd204fc37386d5097212dc259807900c225cc16292b90196035406c8cab0cee10541d288f71ade1ce45dd491f8cce424220ac6d125721b5420a88f78c6e203a20ac061008e09bc259813f0dca0ab416280cb082a19de9098e02882b0184023813f02321b9499386d106b249dc36586bb097212ac25b84b31b66105433b4739902a33a233bc66104de0b1419e80d901960ab44b9932700f206e47a78e0b0f4a114c26f8f6b26a219dc86f90bb0e72439a20acdb304de0b1406a80cb2572011c37282ad06b2189436586d500f2018420a83310f4e40d472d473981da146c3ab8f4511ee247c39c4db384de04fc08c82c501aa01dc25c841504ba06e26b7c7a7066316241984cab8882160c91a4bbb8cbe180687190df21763d1c873441584de0b1406592b9008e1b94156835912e6046436886cb0dd204fc37384b9095612dc259806103723d641298e0b0f4a114c2208601104210545b0d0c3215e43147a390c8882b10c485c9075207242b485892090b221052300d0c7086242ea198c5870065046613780470dca0ab499386d10d961ba409f86d5097212ac25b84b300c24b8c82581a51a764fec7a7835912e60b1430087a5023222ac93b80d501b2060c5dd85c90c6e2d841988d6f09be18ac1054331866212f49fd8283273e286c0038f710f5a1e244c2897f126249fc354878b0c3a36cc65583e71ccd3dc67b88dc307f231a27b8c3e307be32ea7b7cdcb083637f260bcc1707be0fe46034c1797b60f8c5f24b61866e0c563f68ce8827f011c03c826f1cde4b3c05f80c528f61f5c18a83c10dca1b2c7a78f3d027e01124f7c44f16c123e6017811f13dd2106a618c1710823fa218ace6f008e4b3c062947b0fae030c05f946900f209bc03088f909561b9436586d1055a0e347b783cf022248940198d130b0e0c5467681ec91f339bc02392cf018a51ec9a1946900f209bc03086e5055a0e349478f71041a344a420c4ed21b120fe41f884111a623e4248854921ae19a48464f719cde011c96780c528f61f5c05f807904de1b2c0224f6f8dca3d3a7b5c72d106d3da60b1821723ce088c87a4f5f886e45627aec81510113cfe79f81669af746d48a09111204219a46bd4f5b8bb2178c64e4f59808e260c7a74f579b960f7c66145158a2e146c28a91e89ea706348dc4f4f84de4d827a5d0b70862430a7a4ccc306d6310a7a3c7571ce53d1628d87570a993d06292826a801b08840064f3f8b6209aa79ec1a5021e4b640be4f3b8d0a08b433e4f358b3a4922297c8152b321a04297867c9e67565c43386b89e57035c26d4f2784ae040a739ce491ce6394c2eb8e3e9e4b3c9410a821b21053c9687490729e3f46147d982171f2d3c76390869f05ee1c4a78dc18d222d087610e821b042e0884876421d9e36085410e90889e373ffc8384f199e32425410a90809e33086c10b90f69e2f063c0c48f909e1f40ec0ca8fa2991332240478be2824316240904bb197623c369d2938c931b01fc4c64f0b8de612a44c4440b8462102c81a4823a4ca208c523404580c201149214f09826e082211fc51b047d3c1e2358a1a9e0b319c63885e318c1141e3f68506928b0d9c14489448f9711743e5945c8df715dc0e486fa9e071f4c321959895ef48343d08af69e03182ca17428185ee1a7c1404efd8c1650b2691c7e50fce348a77dc1c91dad3bde3d68be69deb1eb4a3048778aea07243f3866310ee19944724ee58a861d82089c5ff02ee06e4772802d0b0a044c2208a209de7178ca494ef18e920382777c4791a91274e3e886491016274c1158bc69dcf106c2014ee1893e36c26b6c02f003a057a010c7d91dc1005600a802100c235b2772c177037238b4022815e880707242ba950708053b8e88b83ff23213b862e78edf8f520d7c6ba4ed98196226c76c4edda22e1d5c89b4edb8c924d1276cc7d9258200fa5d2cfad04b21a025b6c3fb16b9049e5b692830252049c6a34b6d974a2cb40968b6c9daf106c2014ed5848a52f2569c3ef15a53b4e73985e51c7d3b3e55b8d7c95372a6c65d4b6b96d62d1c1f68c5896d70fac1fb8b6a9d9b0fbc9f14ecb8b02194cacd87d1273617325e1c231178d2cae5e1824516553b267398245185d314e9f6862e94af0fac63f43a394ae0e8a5b2cb6518a60fb45a04b6587ee0fac5b24ebf8b824e6ca184ac783822b1a45dc73d25351e663cf87990f4a0a4a32dc65b117525be3a495a48b6f1efc2bb86390fba25bc2db44ef8c72150c2774e198276052c0194d7b842a35ea5b4c6971c3114be07f852e93b74b2c5b444418faa276a133c52304cd0636075844080b3063402c404d81d601325f7c7b717dd3af6266931e9b3b146c6ce473f8e361cfa009c6a30025092627382489d47182c7514bb18a2e4d624a9c72d29490f0e1e18bb089ff204c4a94229864a13fa0d5c229035536c62fa91748a5314a46d84ac38b5a) (ReplayFast.packedGroup 6 0x12ac8d4411982d6046400684b300d2569c1378a1f1126548c2d48813102a0b3402382c7019600f40b1807900c212dc25591cb0a0a3d1a0b5c16b0232003413780692aea523cad38a1f1126548c3f68047058e0314967803d02c61f4c1e482a7066e12cc2d48813102a0b3406a80cb075e01e403081b9096e12ac12e850503de080c73987572246418c436919a82d700f4006826f00d255d4a4795a7143e224ca9187ed008e0b1c06292cf02c61f4c1e482a7066e20540c280d5037212ac12e9057231e07bc10181071356444208cc00d04de01a4aba8a1f095646d421891cc801b09bc0349575291e569c50f88932a461fb402382c7018a4b3c01e81630fa60f241538337096616a44098815101e0b3469d818501b2035406583af00f201842468505082a0cc4006811925a605ac1108167020a041c5338033208618ac229416ba0b644640c3914d0406097208cc4b3007a09bc0349575291e0b1c50f95a7075e011c69d8893059a1f4c40795230fda2054409816307920a9c2d4833700c201e4065848d0a0a035406c8415001a1864351885910d223744648119238e416c8c9843d020e0104262846523a21394315939f223207bc10d81cc8233217c45c885911ba12cc01e826f00d255d4a4782c7143e569c1d780471a76224c16687d3101e548c40a881302c616a403080790196123428280d501b210540068619067a0884210843123223b8c262862b2375003629286a3008e031496781851ce616c4006816b087a4d6446888d51192496408c816d0442414a0b5d1a720aa4634110810702d605bc42f91af117218ac505910e801b149402380c5259e06143ab8889096e417c8cb91c5020e0dbc00648898b621a8c21e935911a223544649259023205b411084b720b1221e2d88889110e47248d8919923c2088407680810a2e02f2444c16b02da088482e4887887a216443088c911b2046455d906a910712ac28242498df20922282c7d90b9e554c3d2850490ff224c50f948f23fe470c8ea906f234a47c428b80ed0442041c04082c89083216446484648323496c0c8483586ce0db4684481f8f5a1ebc71b47eb810201f40419018856735bc15940e381c603ac8034669a426169a300c43d00bd141628289128b5f20d43f543b59ea64522159c8f903d901a613780470dca0ab47a78069071a39ba034c0470dca3d3c3d2826f055a4c9c368803d02c612cc14182b30dd212e43738d3b06b249dc2208e0300d10b8e17185b11ce616bc8db91ed0eae47ca171c05b076a16cc8fe913524060b8c8e043b5a3d644948f891b505c701fc11f406982c606e411e838100d23dc417183b507d318041f183bb87be32921dac3b507d231c46e48dcb06da52a45c18438876b1eb41dd83e307be330464d87e30d162224a5442e3876a180421883e918e2372444182e287d31efc2f683f90bb20fa4636460198c60fe46d645ed87f23182070c5b11761029e27281ef273d017e02f852525b902563eb83c8807b00f4ad387d301c20254137803d058e224c50f948f2b4e55d425c84ab096e12cc02383c107920a9c156872b0d5e1bb42f6866101b2035406583af00c23b7c01083cf0cbe226ca158a1b08a6208419b939f03de2d840538431215a41d44369087130640e22f6c26f007a287c449880e87930e341e743c18dde0f3c1c682ac81c309bc01e82c701b203540658893143e569c09f804700f201840d283c9078205c40bb8d3b14ce152204ac26f007a0b1c06c80d50196224c50f95a7027e011c03c8061012a34ec35780e107920f040bb85499ade119e40784159eba197a070c13f007a569c023826f012a34ec3768893291e16ac3518a1f058e55d425c84ab096e06142598edf0b4a3d2c07090b3217240e485890bd008210f42c88467118e2334467890f06f217b41fc8c990e66325a070c0ed01c2232c4798f4508624322070c43101c104662c8804108cd038681d90c1218a42fc020843d19f50256137803d143e55d409f8983034a0254053c433086e42ba04ad0870862422201ec13f00ee12e425584b70966011c13780610d761b5437486e50da20ab408c8415058634ec4c1814d007a18dcad69395012a029c86e90d721a2146441f837921b6234c27388f30a9203ac84840a78c6e0e341e780a715ea10b441f94e0814f029c1fc8c9c814f1764ab440958c6e025433280a6812b247c86e403d882a046413780470dca0ab409f86d51a7605344c182c3264e1b4436586e90dce12e425584b7096601e4030803d012a021419583251c6632ac93b89ef01c108563df8cf881c3038410a90b7210e42e43348cb2842b10dc84790911e8e4252070c0e1042a180421b90948c031be486d8f4721b1085621b908481c342b485e86f921690256137804700f212cc09f84b7095601dc25c86d50dce1ba437286cb0da24c9c1568119082a0b0c69d8983007a0c34141806101c20cb439083270e5a20fc420809515161e24548409590820e341e7814d02724a7c35d81851c6632ac6b7843b103e29ec300823901b6144c4438215216e421c04a90b8842b21041a1887f1ce60852443c84121c2425487280958cd2025243fc3430eae423c86a90cf20fa3fac02f888681c309bc023813f0dca0ab420a806101c220fe04589ef1c65038620a811904de011c37282ad0daa0e341e782c3264e))) (q (ReplayFast.packedGroup 6 0x32c4c1804d042e088410e823f229e044431582b2809b0ebc4c1804d01da03ac8a29141227e064455d404d8a36260c0b180211dbe036406a80cb075e1cc40c28047052a08fc0268145028e0a9c156889f0e561bb426f8337040a05bc3ab8083199239ca041c43721e501360c2851b075e0a540b1805b008e01849cf807d1d6e05bc49488490eae23bc082854d0cc2013432f87d328560f24acb404da1ea44d4026912680fb04441598161006650ac3128d6c801f003409f804700f209bc03086d50dca1b2c1568139028a0e943d3800f010e0dbc6b78359257210440f5400f80d6139402c8731008e01e4259803d001a260c25c813f030a12dc25586bb0daa1b2c13786e5055a05141d2939f01be146c0c6821703ea03ac993800f075e0d644b982c52572105c18a816a801f016c14a807d109a212446c800f092244842748ff280fb01f40418ff4852b01fc96d41f5801a09bc02386e5055a0e9436586d500f201120c6c18d2006011604587a7089e01120c6c4e909ce400206fc4e501be454c8b087a70266284a06fc21701be409c768902f205a16c40b487a7021a0c647fb40df842e01f406f818d23ba475c2928294831b01f427284eb0c0247b48f287a70267189c2998a4a80b301ac27284ab096e04fc0c284b9001a260c01e84b3008e01e413780590daa1b9436586d1055a05141d2939f026648048ff91ef22c6478481887a70b62085c21e80df09d600248fc85130c4e292a099c13303ea06348f184ed206507d68ec84ed205104ce8aa84ed2011016625584b7001a04fc25c8983007a058c259804700f209bcaba95a7291e0b1c50f88930196035476f8059078101ae25584b7001a04fc25c8983007a12cc137804700c201ac09982c903ea0ed450f88930783474c2199162876b061413786e50da20ab48ff91ef22c646fc8f0883f0b62085c074843d23f2147400442c9801a04fc01e8163008e01e41378061265a0b1495c95a70196035406c86d50dca1b2c65582ad074a15220fac06b026612ac006813f0972260c01e81630966011c03c826f00c20734a4782c7143e224c06580d51dbe01660fa805923aa10d48b24059875e061411f805902220acc3159167031a47ca159c81d082207b202cc0ed02c6087415980590a2e3d7a02cc05b1092211c086885b2252016487b42b3810201fc886423f82c6304c22987d3008907361d7818502c601e413786bb0daa1b9436586d1055a05141d287a7107e0dbc28a8f1903ea03b40e691fb23d206348ae41f5876a470a0e6c08300b6213442488d9021a3efc894416b8e2219da099d48d06a61b9caca406b8956003409f84b9130600f4259804704de01840b586d50dca1b9c36582ad00d607d499183a50e62058c03c826f03e60b1495c80cb01aa03643128cab1ade105415981cd1ed204ca0f9c51b028a1aec0c283af0f4e20fc1b781f3047e12547df83790b62476a11fc23f2242446c21f82c886df021c90c8d6f142d0b2628d816f2206448488d875701da223a11fc51b00b601fc10d810d047e2124135c0eb228107d613780470dca0ab409f93270d961cc401e816300c20d641938095107e1c440fa41f391aa234c92c88f325a636740b7406b801a09bc023816b0dca0ab41d2813f028a04e4993830d0d961b9c36a86bb0e6212ac25b8077030a12e44c1803d02c612cc03c806100d602241318359064e08a402283af012a20fc388843b28ee3ba42118a270a2601a424888d524b24b4c897805921e101a603491d682cf447488a8ff7274244aa035c6bb0e6209bc93b8167010e35bc03581e682cf0b240f9821b02cd07ce8979107224644742d885250f4e12540f988d104d644aa0b3c05b00fe04341b7919b23ae455c3d381f323ca14842ac88df11c2216c426816701d20ebc4b991b286df14940b485b123ba468c3d3843d03e612448fa88d104d723742ac416984d605a2164d1ed23fa477c8988f690b62124c0868d8e82d700f40b1826f008e569c50f816b0dda0ab43e983c88267016c11f8132839b020403f910a82d7011c137803d02c604fcad38a1f039e003460989832aea12e425582c700423b7c06c80d501960ebca478731096e061425980790de61ad43e9880f0792011420a84531436186431581cd02d62ee20e6c163043a061c0e6843721e1073e3e683c0839b016c03f810d25a62164430885b10d223640e781cd0a4a06e4247915e839b466c1ff91ca8373016c29285b126b2123c8a94187a28610cc8d5416b943e058c10e805b0a3605ac0b7807f021a4b4c164886101d623648a29141157644fa0b7d1111e3643aa0b5c23f0eae0fe44fd4133a36e47040c6914682332364561410787c630ca053c7ed29f101a602d91b3204e47948ab83430a42085c9d0400d897212ac01e826f008e01e425980692aea569c50f8893058e032c06282cd2a46205440985a9001a0464110948f0fda4b3c0b187d307920a9c19b8d3b0d46061419e83af02d6029c8309065110e14fc29488890a3a419a053c221020e059c42c88c910a2029c21891b0814f16440208133014e11a20b5c2c701b20314449887f23e2478c837856f087a041c02084e51082059a08cc163008e01848ea905d235a47242c88119110639ca08cd1d502c6011c03084ab0a0a473c2d8836d19190036034826f143e55d4006816b0232) (q (ReplayFast.packedGroup 6 0x1cf432181b903ea4cdc3ce87d30f620dfc72d436f8382566a1afc38107550d0e9c3863286531174a05892112ae0ca45c6896c867f11746a8877f0f0224d4353433d95422c1a195c41909fd0c663cf87a3072213fc93587b0838b204c90d879300020184a6c8271038a0c2e185902506b620220e2c0111026486c00081c529b21e543c987250e7a13fc39f82f30ee6371c40343158c6e059a171c71f24dd002e00594a885bb072475842c9913a24cc90286a905ca1a1c38942c58e5a028c19c42b3905635343ad42a7ab560a241b3800b801624da143c3891a2109ae008881300064ef4202423f86b609fc11f900c83234dcc0c887b084d31e6c27f42678f4650d2131c573136909860169138847f1e74525813326e908de34b87490e31088e3e7874929d23bc2110c0ad29aa012c6a4421d948e482c3d084d10dae4074319420580220cc46e0803283eb190c3d0879b0c5e1c240dc41f3802247da0e7c0110c86529c29781b8839b095c66441cb8e9236420dcc6432895066626b8a0e832f2084388405f8f0a0db402f8abc83231a746ff418d8e9253e20c3c95f12d905be32188150d0105b632985cc82d7075c78440a78d2e1d24053871282d3301410841678fca48c209fc4710b410476008814f1185046607e84c2821b043c0be410585b2420a076c43d08c503863be87871519037e2b98e9e819f1c948b8406380c60eaa033c15300c64ffa032c2e101bd018e3d285a680c3028c396833a802b2054ae9401180220f8c1fc89e101c201940318d7500ce00543088d5f04c10056070806300ca35d4033801107de1eac0678061251a06f4091823d0fa654d41e88261072a00541298a2b032e27043f38e5b11ca28e2008c0e100220194031806101da101c52883d714d635d403382610c22005494681bd1d26048c51e89d5047a0e5408e8a831cb61f9c4728ae080cf019c03185ff184d03b600889fd07be357c53540e18022038407683fb07da357c52840ed802203844dd83ef1abe266200ac06300c200540de40e9903602da071c1531492169a00ac2530029038607083e307f62672070ca6b07c226ea008c0111311037e16a8fca817b0b547de40bba4ea189205bc727294900463078010816b268c3d08a4681630b747e640af8f5a441204ac5771b59020e388871706ba407a03ec35b0f3101e610894411ae501aea478a3a80d3047cada405f8c761d6a02cc7d300b1016e216802280b301ec026c42509fd011e6738cf30bb233aa022c5fb182900f6143878e801f214c0e5400d810e0662005c8a1062d0026023807904de0184259803d02c6003425c813f030a01dc25b84ab00120cf405b80bb28f6362435d86d50dca1b9c36586d1075e4c9c1568145074a0254007805b001602141958325273e25d4272843b13de011402685b104d21242026c04d23720d248c7404d867e0d0c8cf4045817602c4022804d236a0cfc8ce404591aa234c92c88f325a63b742a5400b80c2011c1378079001a04fc2558009067a51ec6c486d50d961b4437282ad028a0e9401e8163012a016c25c818500ee12dc373800f264e0c341d786bb017602dc4c184b30016011402c91f123c640cc786804c80b3016408692d31e7e21648ec9029107a4e3202cd129223e03847fe4045817602dc1a4834300b2017c03485b1008901a688882632205017e08692d31e7e216442d883d10fa35ec1319017271a465202cc05925a6218442d88d910fa01346bd82632339016e1b7922480b3445c1319108809b0de47df91da808b3d040b6400f875e1aec05d80b700f209bc912836f009a0d241a1804504c646cc8de800f2229013689991ff001e47ba022d1a3220e466c007c10d1e7d002e09f8009067a51ec6c4826f008e1b941568061107d00261378009143e1b9c991800f027e003413780470012287c37282ad028a04e40a693270da21b2c37386e90d764ae41d783bd078a12dc4c1800b0c6e4e54255803d02c656b41118185097212cc03c8061244a01141b7805912ea10ec02d939f09ca0b8c0b6885910c2237446c8267009a47941da91d70ab2466a02dc26f0dca0ab40a686d10d961b9c37486bb075e18dc9ca81632b5a088c0c280790fd6016c0e6804d03e6017c2a28e7301c5016e28f86e5264e0c3435d8223030a016c1da816700d204342d9816880b300ac319858a801f003413780470012287c37293270da21b2c37392b9077a0f141af800b0c6e12ac25b813f00ee01e4030822904c60c9c022816b0a7a02d2004c03d02c609bc0238009291e0d64372809505590026005863700121b54368880e801304fc255803d0016088c25b800d030a12e44c184b304de011c03095752b4e0b1c44983af0196035403e800f0a3201342d9800902da03b40758861228a046489f404d809a03b4135404d8a32088c02d8295225205bc87791030eae020411b400f830a0f040c3800f086e455a007c527044616cc004816d015e03a4430885b22be23640dc400b895612dc006813f030a12e44c1803d02c612cc023807904de01ac2728059001e55d4ad3948f058e287c0e7804d0016061c0748431229501f603e8205028a0a9c156872b066d002e04180df017a002c21b91bc817b10cc8e5400b8a4a16c4004c0bd0016002206fd15f22a6455c292843d078d020e10b8221229501360b18edf01aa) (ReplayFast.packedGroup 6 0x113a2a6c6431906205445a87510a9932ce2fb88e099570e4c24a4c91805e137263ec7cf039d31b662885e318952eee6368bbb1b3131b62f185dd1b29315e096938498a7178c2ec8d4a987b4dec9a58986986706fc08781bc984f17c49e94c1391be0ea2602c47f009e16a25fcc60b0b46182c74b863a83a7568431281d31b42036a5ddc5d91b492ec60d893fa975f0f8c6334ba9853e052429848c3871e230c9fd4ba387c631725cfc7e70fc631f232ac6550ca62f1a011c42900451f063de87c0935735946a040dd81ba26aa205c40b046205841d44b8d875211fc23684ea970711744514b6d874e0eb40a784ea96c308e411a85ca960f13ac08e83a895d70e3c92b93d708212b860a68d8682570e9c1d4898b02552b6e305942a8c470e2431147c18f7e1f046d44ac387c631aa4e0c9c10669298e3cd8a62957b1cb48b84abb8c86102cacc48618f6e2182550c7b50e524d020eac83d03aa190c5e34a8b8f0e164a541c3ef1a1d08961c4822494d7013c9fd4a67946a204c3e989b50c0e0672531c7a10c86314c0dc4043808608420d4c42d035129862d5885d14b31d2c26d4a0ba91e282a08bc7d3084a33b4a47811694a30bec0ac4a4d8e563872525c04b009e0842523c8690c9a14ba1b0c7d310da20241b083d4947b1e8c13c4a3982ee3a0251ac42b0e8e3572517c4350b4104860b88137024128ae9408e2f0bd22e8a513c1b10cf9284e0d28d74941f044493049e18f361e8c3d087b504f2043c0be80d5046a2782505c2c706a60cd2502c0c501b215ba494cf5b125127f61f78b6c8c8b1ed4348864493f7523c449871293e705e413c49e18d2a0b1c32e49d58bfe4c6244fc2c71126227a4e0cf11066d159622786930a25154e2b2855301b526ee06380d704b926d63e9842d0c9e202a4d7c12d1d3d236e305941311b650aa4d5cbbd0bc62e724d4c3ef1a9d26763f394bd1b2e2baa4cdc031003a0aaa4ccc5790ba519562c08654932b09fc38a49758af625ce7c481110c69251621a87a6926f3a1c627456b8f6e15ec3d345578aae15ac06d49358142142a494cc8d0bba324248fc1730795245e21580da892700742494117871a0f5408b95a091bf055446f4913890a168c2d084710c7512162be84350c7612142d443ff872a0ffa36ec6dd0b95243e08e821091f344b42d148f784a63a5247ad327119523ce641873910d123be12b852691c3192429748df828200ca425c573109521a6308881510fa10ec43448db88da18ea46cc399187914be40a852e91ab1094a96412183b20482469c7510e9e036a466c2830246379a465c9a914810e8e2b9812d07461652463c38d251e230e23183a68b07160c2a448b982220562455c4cf0ce5179e2f38e8c878f0e3c4278ad703ae0f1a44dc4d90e21223e39294a4844b0ba4112488d8c7249ea444cd5307a9101e9e88425253a101c66595a08adb0914047856c910f1eb47fc419190261cf438d819109fd214619788512555220e32f8bc6832f1cf438d89d909fe4cdc3cf879b032e104a43fc6390aee49ea311c2e9201508fe0e48577047d089625f857703920894311487d8c9e2fe2279c45502464f4a11fc4f31d8d064611f819090db41244044869946a036a430c5790a91217e22a92528a5f14bc403485b839215dc68d48598f9e152c3d34853829a4e4a428c23929ba10ba031c5a700c615fc2be829f053200ca424c0c5247d211e3e78749101d210606380d704b120fe1498336907b29ec0f6864f2b3105a60b4820e90771d2c36a41ff872a10944848c8703fd20761be83328a07051c40a82530c0e084434285030b511fae62b89928f2b0ba439994c1244e26ba39cc42b0e711e4e3e4852f11cd1e3e91582b1101d1cfe0df81bb0496060a310c0a30c4103ce19a833901e60df2384c11715591b5e029938e8dab153423480db01ea08420f3c1e7142e262c29840ab81e602aa334c689011e2512008c0110cd10036008800c8a0b00442824681802235ba198c011066114be008852e8cff004441f4677802232aa330c0111cfd18ee0088e188c57004476c437380220dca313c0111751186e0088cd88c33004446d45c5802227ca2d8c01114991566008888c8aab0044530454d8022542a2a5c01115b515260088d588a8b00445cf453d802229620cec011033914de0088536840f004410345278022186a01fc011007d1486008930e8a3f0044502451d8022299a28cc0111c150b9e00882e68627004418945158022245a289c011145d0b3e00882ce89d70044455412f802204ba1c1c011070513a6008889a84ab004412a44c580222eba261c0111329125600894d689270044689449180224b5a247c011275d11a6008940488c700444ba444f8022171221fc011246d036e00880da887700442aa4033802200ca21ac011242510ce40987d3084a4f44a968cf71011108e212937a884300441c787d11d7219249bd85fb076e10a41c1946304ae19fa203c38f0f9220ea202c42507ff34cc08b83ce87af0e542128ae8878f07cc53143c5848a24847114013a4364b2c00943c185061e2200fc6431cb6007c319419980221c94409873d14ca13444cd8199078238a417992d7250e283a1e0c7250e7a13444cd89a304fe1e6c1dec35b09fd066600880d9018e035c0cc43b580221f4cacc842d059d0ebe3dc942883eb)))) (q (q (ReplayFast.packedGroup 6 0x1ec180862499b3014404584431825333e065947a982713ac60944d589aa036a15dc341057532feac682d697931ebc70f42d78e261c5404581f2816302c4aa08fc305ae45da058d181016245b256fc04f249e1e9c330869305551be616a82d90df12a9655282e115bd2ede5db82d505b23f5a5dbcfcd05c246025d0cba107720ecc8624ba1a14e461a5c8c7c1181113c65d08bc9176e13c45c84c15805e00740ac4c038f5e49721edc32107b52c5e06c841495f30b8416f82d922d11be69998fd90df23f4256fd179230645f2552cfc51f91014602880530759278e77b95ae92db1e8c229494b991612fc657487598c205946464403985237d46e184031cc11f2e65f87608eeb0e9c1d4804f248919e63f38e9e87e30fc41508ceb075917ce686896c89c71a243e543b58c920ed2241c7d3039d029628e84e913b90046997937909061ca459285f30096004495380a5018e03d42719266835f205423b92a9129650bc90e81ae833b207c3e994ab146a06721a1c81f0fa619e432181b9068614d426e801f005e079233cc4251e0517b63e981b8839b207c6418739025e073406d44eda892152c28f40418fa60102273c775181110fe27384ed205504c61f1813119bd05ae43a816a82632a9401289e30cf217b41fe8d7b0bf620543e8937b0c92073c098843f266248ea552c3fd13c62c5c2f64563a57602942b186848cf3305433c83fd0f120a0c2f689e324ae339c1d349e39a9e278c3f187db150730241fc8a49937e17641f4467993c61f6c76085ed07c60ff433c8d0b149217ec2ad8aa494931f8c54187bf199d19e6a29867893c717b41fe80250eef05345248cf08bdb0f8c2f689e30bc62b722f6c77707c617b256ec3f918cd1dde0128add0eed2b0e3df85dd18111dde1f1877713c61f6c1fc8f0493c72b7c3f18c0907f21ef43728ac28eef2b7c1f183fd004a053457c80e32512278c2ea941319b2300c6c68cdb1b5e360425f81c905d21dda66cc14d0bba3aec66c49e387c60ff456f8025029a1f8c60483f91a9e17d49e9847509120ea44f184ea9a9f1efc66cc7db07d110de92e8437283533166338c5f067e318256fcadf182b1f6c7b84adf804a0f8c56f83f90fc61f6c3c48283075a048c78283e318121dd46304adf87fa00943ed8e2507823dc256ec3fd029a3c02353c97111fa24bc472465586fa0cda0b6c5810fa205b230ec60b08fa1ae43d085a48b2f1a9c3c585968c33178c33845cd8bb20cf2210c57315bd0ede04480850671067ea6682a1033e052409c85b108e6353a0cfc2a10e5a0eac0cf87a32b65067e15094cd075618643d18aa282eb09440cf416b8fa21952011c0a30e4a1f440e292391d720edc011800115ba0b9c2a994d9149605ac1388d1082631f443dc85cd02ea354c5e3838f1c35042640d85fb0c9204242b38c1482131f443248421178d0106409880a801f15d4a49956d2aae12fc30e80410212087c007813099670a842cc4adda6c6124493480da835f156c40a886b0cfa4aec0d7864315ba142a57cc14d196523ae40a81d486931a3c66c42eba7aa042c9dc834905d520de9d4814d11d6235ca1a40d18e521844372847901a2156c41b8449104e12ea563ccc5158e2be2629cc531a72177469e4a7188f6015231dc14714e20e6c31d4d7b854253341f883a708de12042754d798f9e35ce46d87a692c30e044b04d6f889212ea56ed25f097522d632188b4904b1f8c34586a715ba20926b2c483281132cea6682a11966500c592848909d50e6e1cd82f51abf105c9e68a168ecf5334150876728061e8c1c884950e6d252e40a942f285a4aa423b855b0afa19f479d868507a6252a6acc2a108fa32ca6a8c04f2b191b5e07186d69a9f13ac1d34bef8d1e2fba610c2411841353614e83a68233018408c82c481c7038c9d484750a29273619c89cd0675350e6e685431ba9350623a84ea9a771e74acc4d13a5720d643124d1193260c4c30f46d7a79e054c36b80e28fd71fac0304d0fa4ae2f1a447c813111d33ee2fb8cfa816f204c05b4cfb91c2033461e4c258e6625b2590cc25164133e64098bfa9843091c6104cb392fa16c439b87a30d99235e3d288d68a9b529c2a64abb8fa232ca1e3d331078d21f640a887c91ef181c47b48e18fa22382203c811080d0cfe2f1833e8b6f17742db40ef8bba03ba46dc79f1575192e50388da808b192c0224445888a3cd245dc8131175196e3e8865a936b1f8c2fe481f902a26d2204c7ab103d01f6204807c91d715f447541c380fe070a67bc7e71d112b362f18d42938b271438948e58f5a2b32442c7e711c9030604c80c08eeb1dd4442453d8f7214f20aec38d02b92bfe3db8afe94131c845044005869a00125fac38d14410dce98483728b6353342d84521aaaa148228ac51516d9140616285011a2d2c865908bf499d701449af4ce78bf620549bd86491db608d46f94c0d846218ca55dc7a51576396a4a2c4470917014424547d58f9e2512380c7d5093e15e42f8870088db11b458249458a9625122a4ca290b0215225ddc8150af6190c72d8bc32b31235e1c888df11ae13aa4e9c81513a52e26214831117a5179e3f3877d0f0e1f8c6068dd90bce2e2240bc3e3177511b623f846d11be10d47da40698f4e0bec034415182a2205a34cc699093211ac2c3904c99b31f3c3404ccb8afa) (q (ReplayFast.packedGroup 6 0x2ff473b8dbf0f8a0e2477f4a859a1a26143f48dd312d5100e7308e4d080618e473549d793ae2afc5428ae310ee2bd26cccd991b45365668689630fd224cc45b8d9493a717ec4e94acf959e2afc55380de9e23111c35c4e439856393c7318d8b1cd9374e942891b116e374c7218c19183650e46114e439cf6390c43b81c91dae36f2721ce432872396273dce211c4e362c7184dd39bb63784a1c8dee9b6b30bc6fe8f6f1b9636d47344d959c0e3654a1d8c288807374c2014d959c0e50ec6fa8dc31df639822b1c57502cd06be301942f102a11dc30181af0ac63652575c7332b95289e73f8d9e877b204c78483bd174d25ce59187528c63545c329820482c3204c9fd838f0c86289c0b08427070513763f18ef888af3db42188f66881b105c206841082c32bac3a3880c81af25cc26e845701ae05843184b8d9cee39d468590fa910b10ec25d45a58be215e45c685a48f0b1e144424e0b9bee30ac7278e631b8a384c1128d04974f204c39e8ba709fd381e6fb8c2b1cc63bec6e242dd9a1a37d46148dc31cc2374c16e897e9ba737d420d8dc29b9f39dc73c8e751a165302523c611148d2b1673b8df51b862b146814d0b9c0e39da5fecbfd1b8533c67088e771bea30a46e18e611a0608947264bfd9cee37d4aac8d028df738e434686fa96ab2b2c0194a098e2e1c443a6946c8adb096c7868123242a15b45048d0a83ef1f4c1e781f710152a6658a89d7150a289454c8ff115c5282670587ad16aa28241b5941b07c2150c6de4a6194c2110c42e4845908a25fa4deca63294e1a02442c7e50fce1e1c6788dcf17fa374a120c9d7137a2a145818ae30482221252cc2d714b21c5a737c45d015d37565e68e611c6e3c442ba8e9e9b3f20546ea4c918fd23a7c45b8e2488a326cc0ed841708a20bd43404bd59e2e2f325e2cd851b8633846db8ec71b912e0e321824d0f4a1e7c5ea46ab8d5651943448e7a8e331a242b98b82881b1034400871896ab39bc6704b2d9922367a2b6cb55172a2cb42b68bc49c2f39f470b8dcb1ca634246178e69044a37f278cc733290d3c5e71b8e4d1b7e176c74f4f119c6e179473547578fc63cc47948f230eae39f2787c64f085d37060578dc09e1b1f9c3f18dfa9e1348ac15888089e072f1c115880a9dc70ba44574dd5987a4dec32480d726891fce3cd87f30e213646409942897ab20540ea8e5a8e0b1fcc40087049087521cae58842941336445ea4467860649ac06a80d90e9a119a119d5171ba903de00e879b01ee08cc176871312f62032119c01d00361d343a5830309b61c5a0c0c181101507a60f482310466202a4bdd26b06b610bc0188f2a89ab11ac68b4049941201244bd423b8fe61fd43fb87110476135276ec7211b3a1c5c389801d14b12e9e9b4880690732e9c3414447888e55923ffc8150f4a1e7c041844311b6136c80780d7178d03de3ff8dff0e21037600380dd01ee302206ec8391b1e037207bc77f0f7a1de407b4da98fa6383493988ca95970cc46d44a27944e19ea44dc2d7011207cc44d80328e831c6c409873d0e823a1c3b9879b15961ec23a0ce87174e1d02517c14102aa1ee40198447145d25d64ba88de9db307cc01993f90e221c5c3a683029da705349474bab98121ef43df83fb17553b467478d3303c60572361c6890d853b062fd88e09adf35bc2844eb791b605bc0e783ab1d631e749c88e5a9d2f1a5c3a487cf055e029c3898c0129d13a5625a84b124c93a4e9ad8e951d262e4274ac7e50fce0f8c6bf4e9387c60fec5bb85dd16e53a362f88eca8323204c39e87d111760642743c8130e7a06460c888069d03190c9ed82049cff1c7c9a041d38182074a238d33102aa237c38f8470843b08743fe92ca9cdf0f845aa4e339fa60c1450b4e2f8e4a157423b8510860b035418293cc97fb11745fe945c9c4b38f46778ddb2ab2368a521c08f1485015605080548d0b12b43424e1b9e7609643424e1981fe4caa517c155145d35062448d409c17370c1f08bcc9c0f37d41748d029b8f371c6e84a5b889a495452d4df3a98e0cc431840a9815205a26f1cf171e1d37561c98169115656d4054c0a91b9b030c0f6470588221c143f84dc79b263394aac8e149b833bd473d496d8f4a25b26d9d3a729390c2634e830919cd36be12b81bc9b5313642294da59c6238fc2a18e049b3b4b3419a4d999dae389c0e48c188e831e6c3a043139a921c7418980829b2f0ea43d285a29b2b156c38f8510973b1eb43d78b9c857743cc89e9091057645126c8c3e11b95363e34487789a170f846c948ab871e13ac1848d0a8ef31eb43bc447188e222ac8b847418e361d043884d8d805e13647c44d8982f64c1c2094d87a95250ec73d4d4f9b7e3a7a5d6cbc115862eb24bac4d912e9128625084ba8807100c71b4d0d8fca1f9c6f44d0b8f46339c2754cf18fca1f9c6f14ceb9cfa1e2473c4aa7954e2afc57a85d7159d1bee60c8e271bb6381437d8e2099cf133c9bb44e389c63852583ced317a9135e26b865093f3127434b95a489c738f473d84e31ced279e2f085e91c0d0a464f389f513f20a444f44aa596da0a6414f8b06910b1eb444246f98df22a9266fccdf05be0b648b545c98b92174a66fcfc105a23f2a2e4c1a70b9116fe2df93b51fc12c661a995209293252c66044fd89fa0cdc38789488b072c642c1803299b7) (ReplayFast.packedGroup 6 0x33e0678dad0f863712067c7c50f8e393a055cc9716263202008c01101561e94189817f0262033c75e8c4511ae11b2067c01106260c6c3798813019e2d7a18dc3130f7225a400886f286270044055879f02fe04c4189831b1d560f14236c88d08123c6a1e2c13107261e947c489d1074b0534263431b82fe04c4786801119e2089460b87ad1e1e0d9c1ef82891c3e364a189c31302fe04c47868011115e11b43d68dc112fe11549648dc708ba3894a048ae10ad90c4e00880ab11b605fc098866919e105fe055801106321bca008c0ab02fe0c4c14183a5054a0c6c09880110dda0f12008cd6500210c6e98488aa86271ca43d1876e82ff02ac18d8313050605fc37681310be60f163208bdc82ff0c4c141831b01560e4c3d1831926121c74504844f09b205fc5c78d0d078a2f220bfc0ab0f461c74189839314124c2422784d906360e947238d9704b605fc2ea84b91e5e131c5c28baa86270c6c05583130e4631741d6472382621e8c2f987230d7235045038a988be71e942368c451a821db4a04446d826208942f982a686270e4c1c887a30f3e1e943dc8d4909020c4a18dc0ab0726236c23683a516a204c454c844f164a0c6a236c7b901561ffc46d846d06351ffe3d1871d0ffe3522236c3910f4a2afc0988a9908d92afe9848d411a9126fe7288e710bae38f2070c7e70fc603846ec40ab957e02ac4df83a898bb04c44468f0d02460fa41ef8da31b7a1ebc2b985d7192126fe09189bf07d231741ef8da31b0a36f43d78eed2871317656c8c7f193a326a4dfc3e924120fe41f189bf18ba32763f380de957f0ea40a684c7029a0ff23b6c14d1ba6281c4ba829d08fa3522153c131182102ae1d480ab054e184475a42a782de3ac40e740ab993a0ea43dc8eb50292053420483a72b4e266cac682ab04ea33844b487b10262138455f82251e1e0d9c3b680ab18220a9c7054669844a3c3c1b382890cd2002c6084ce18de6327664e80d116a532761d48b53029a2d4418d8611191f529c0b78eb72722171472d431b82623c341128f0f1bda1ebc3b68c1106361bb470b431b86ce0c6c4b14bc99936322c7a48c4317922f925a9cdd316a31c743dc93408bc3054414485e10bd217745a845e196a617846794b87970e17a42ee8b3a970f32742f08b3e96bf0dc478b46699bee303c3348dd08d5739ac1228c2881730a2405c86aa962731d47638c8e92b3508476340b9ab5602e24a1cce11a0a34045d98ce48be7385c705868d0e6622746708d010be6339244ec3690e661d6c4ab8959128624f45898b5f1b090c6e415831b0eb60ba43998df6863722744a3831b29822e1a78dcac507be33846e28d85054e372278bc131078a223277fcc7f1ccf0f7c6c24a5d99c2368c6c98367179119063208dfd1b9638fc1c487af14b919061b683df19c237146c286411b910f161e28e4187d237b41ef8bdf8bae36f21e2cc1707d234346f683df1fbe36f41e28db690d721ac60b4b919c9e175c71c486b86ee21ac1f483df0bae368a3c3c7dd181225c43f38787117a164c63a4b8f87f22e3c56c8b90844b08946214bdd9cce330a5ebccc11dea32ea56cc929196e32942eb8c9a953f32ec6528c7f1916326c2b987e719b925ee1ef8dbc911b04c45cf8eff188521ae6808dbd1cda3904707472597ba2f8c5ef845f17ad1586344888c86e31c94409873d0aba1dcc5448a9f0cbe4cdc1aa938884d31c6c39e8e870f361ec4388897b266e14cc6ff865f0062035418140f79026299438d873d01ee15843b98a8910d621a41b8826915b103de38d88130f723a1c3cd80f70f6256341d54ee78c723b525c7ccaf196e329431c8b8e844b32bc6608be5194a31c463f8225191530461ef8dc8971f32bc64d8be518e23b9c63f476d9a1a30746088c1b181e30ac6038c2d0eda12fc3e18b8e815737dc6c28de91ba237ec15a84bf011e45f405590129e1f2c446214eff9982326c6388c7f05d21ebc4224e67998232f46218c7f1e92190272cc5d71835391e1b986b71c0536666cc8dfa9c830ad404790109bdb368c1ef8c9a9bbb41447384dd5983a30b487f8c1a997f262c65f4bc19baa34025d9c7330d1a17ca37dc6fb1c792e3e3468622970f023c709423f847e34024f3cbc1295224b44a089e7170e2d4c5c78ec71765279e4f385e119e637747638e409783391c2f08bc0847f392c6f78e591ce2308c11f8e0e9bab32dc7368def06d219020c3c187272d2e465c887e50fce31e26e9c131098d10a6718845d1c1d078621481e090c305544304dcf9a1a375231fd37b102a18fc1188eda8e0325f43804dbf81922aea685c7490e42226a457cc291cf2340c6858e6b1bea370c122836b115d112e6de92eb1b590736a5385ed039a1d241a143bf8d2e1d241df87830896162a6ccc613185a3bec7334d4f9b32376a5e1c8150e9249dc0c6801505e63c3a4afc81519061f3c4af48a38f8e15cc34588a292bf190c00f8bc317a51d7e335895f0ebd2e163f287e717092576998853112ba04f408e8cdb06021fec16b4ceb8b0237b250dc72d2662189429081e105e2131450d4bfd930a33ac4988d871bea39d46818e7706d6190252ecdfd1a123dbc52e8e7c91672ff44598dce95eb34346a74ae38e3e1ee43d2879f0f460e4c4558083013e13440b441a98fa606a255fcd0d081237d473a8e371b86))) (q (ReplayFast.packedGroup 6 0x25635d82eb012a30746118c1b0c72375204aca190392485c76b809485d7304466042d3847e004400a86c51ab234346c28de11bf637a46fa87c70aee1eb4345878912c248b20e3c015002220544a9879112be071c11f8011002a20544a987910dca10241698f0d130a1fa449888b71a9e366495886ba85a700440e386e5081208fc16e41c78022005411f881512a61e446ac87b905d60c8c18681c7002a20544a987b900220bac1694323902a1f3c0f48c8309be39dc6fa8c291cc238440e484bf1e2a0b72175c57b14c635e2169c7ad002a1e4440a895305a636b43098c071b6e216c6c942d3802a1e441c482d30f8e0eea169cf0d0f5a1fa445b8985126225fc6cc860310490a3677d8cae838f3c3463f8c0f1bc237ec5408de91ba215dc25f87ad12fe1e2477a8d1b12820a3422c81c705d508fe098873b0df6205c39d80110f9e005411f87210e921a5c38983590dbe12a425586e5183e1bec4d1920706460b4c3df83e885a7382460487e71eaa3e0c7538d4305a60cf4639432387c636e46c18da70fce2b0a11fc1310e761bec40b80110f9e005439d87210d2e1d2438986e506b2307c36f84a51de2174419184a909561bec2d1823e86470c8c288473b802a1cec0084791902a1db63dc84a28e772f0c09846fb802a004409886c58f9e1a5c39092ed0e923bc43898f1d06b21b7c25284a9093250ac46f942f0ba113262048f0d198231c463f8ca5193632ec3458389099115ae65b8ca517ca1bec65742bb89521b7a0ccc7490d2e0aea00ac0110dce005400881990ad61b144468b111e1a30440f586e5115d1c6617491908df718e467b46c583320054008856b0f9e1ee434b87491d2e1b7c37284990956127425486411346193c1bb8e41176d1aee3b68d928c9f2b6454f46418d2e1f3c4b7846705fa407c016858a8ad70ddc3e781310d2e1d2474b86df0ad612ac25485a3902e2eda2b5cad9047f0fa43df8c090fce2e8a0ccc0110f9e08fc0cc84af8c22073a0ccc7cf102a0664784813106ee07a432783bd182e2c441b483df0c2636143208db6877b34246fe8c2f1cfa39a417481c906ce440211fc1991ba5005600886e7002907ae34582890ef100560f5801515c2131a112ca070d1e35042b54015802a0ef40f58f0d0022131c0a682250dca22bc3d6897f259236d4780823f1b8e0db45f84225829a3c04112401580221f3c1de88151e12320c0f58bbb03d2193c35284c70c0e053443e8e9d0b4616a45e387a1095e095c35d80151802129436f46bb8e621d4406d8b1b162a289454b8b028d4b1b94008464f86ee310c6608c7f17ca3d24657864185d2072488043bd802207ac3e787490d2e3a5c36f8499094a1274254942b12de119c1388391074a0eaa0f5c1eb02610e066588ac3193d0aee24e853316d21e0a0f5c0110f9e07ac1de873a83d700443a487cf0d2e3a5c36f83810d760ddc24c84a5093a12a4255942b12de119c138802d072207ac1d582bb241202c215dc14d1cae096c9e38b8700e20aea1c0c131033320540c6864f0f9e1d240dc80150d2e3a5c21786df06b612644fc417f8d161a3465c40cf9c7238fc39986fa802306640bf80110702204c07480cf12a604c46d18dad0ae61ec478686ed1b2633746e140cf802205fc0cc8381102603a44a980ce87e3067c1f840cf82621bb40678de11bf637d46f78ddb1ba215cc2eb89b88b5b04c47868cc1197a31c463f8be5195e1a341c481c90f2222dc76b43139c7a385473889bf1cfa37746014199802202dc0bf8199062600422b0ce771cf239ac73a8dc317663842189cd590ac23dc41ef8dc51b0a37246e58733062515866ac89ff17ae31c422a83e100c605345a4431386da278a0ccc13102ff00443dc872102fe0c4c9a0838103321bb420486411dfe1f9c0678dc31b4637143348d92819f1f9c06783891ee20f7c65e8ca519362b6438c8c8a88074f0471b438180220d7e6bd86f2862705fc00883811af60c4c2048d0d03e2100c2b0835f15b216b472c8c228b5b15843d88389019e2854352893b0f3e16b4a648b908b5b39b47258689056a49ec2d686c48f632f7c6d6479fa992398a352c0cf122a390c34489651b5a36dc6c58dbc8ac3033c50a8e391c6230646d18e210ac2389a1afc0cf142a34342048ded1b2a2a144c2949b05061a94091835f129d07c66868c0f1bd237846fa8def1bb618e42eb8af519fe07c4331476f898a142a391c2a11ddd0e0632083810f7239fc0bf87231bda11b40678a151a1a10243b78dc51cde364a3b7cd0d07121db422e888b0d124d3c703476d87be322a391c64102fe34341c084090f7239fc6fb8df51bb63744334c45d2209190633487e70f8205fc54145f38f461e7c5d382f30f610e063dc80111cfe0a843488edd05ee0a846a494cd19560a841d3417f8c821e941c98391002205fc50389751f123364031417f8c820e04008817f0f721c849a083131a1a033c2b68eff08da1eb42f98dad1b6e371460385771b161a2493c45f387be033c63885f3195d19a61fc8ba28c830044320857b140e363436683a70532304a320c3132866131a2f9c7ad197a32945f2868910fd15b64bd8cb688db32ec1e2c3df1b850c4e18980108637318c6378c5f0a8603ba189c7b90e424d041f18add07f21f046328bdb18c609142ee8639139d05fe1508abf074d) (q (ReplayFast.packedGroup 6 0x32ec22e864f12a207c44a4406384fa01e40088eb5002a1f3c0e381d5028a4a2c9d486c500c6115414682a71a1a37f46e58e691cf239f472983890f5a1a2c65342a79a1a0a9c3d68e6b1cc2384472684ef1ced0a9e1b68f711dea506c70a85431ce10a366618c8b196e32bc65284ef198109f603c81c71a1a004475a80150f9e0754119840912c6251c143897f2592371c5e283df04f90a1e00a87cf0f721a5c3a4810703e21b7c24c849d0c8109f66388c7f0c9e310caac81f1198108ce36b801083ab05143dc881504a6084410581d507260eac9a8898a838f1b9400a41098f9e1d240838ef10ba21b7a04acf5702120f7c1b68d931b7a02546d141099916326c65b8f49012b1ebc5f8400f8f5e37bc6f48dfb0aea48cc332800e802b01e40088eb5046600540a2883708123d5ca1a83930212188404a81c6833f2054454401580223ad41198079033e0514a8b8f570b320054141809517b908ce37980111d6a16640a28767286a01e407182a51eae08cc04a810a80f3004475a8145026201e41d48109828a545c1c9862115c501e603c8eb50022042413e8f7107f20f8c662427da5160fe41f18baf06363192084c13100223ad40a28767286a1664152823280f304c40088eb5028a1ee49a082531cfe0424105872100f107a667c86d6838f32f46388c7f193632bc1438cc082134dec40a8dbf1db5005639183090a29004600887d1002a204c084865310162f1c1189430821300543738015002209f408481c70262001c40987d10ada1da46f687af051a0a9c2ff86ed08da07a460e8c0f1856301c143c575050d07a63d781e91cce0f7c6db82450aea072443b8ef51d12164431b8f0321e50a363d78131197a31c465787c50aea16b2142c367133909f600a8813002209f43e886531016102ca18427d9ba6071e00a881300221f4438d8ba713b21cf40e383550aba1dca11ac27d0615071e3e887b9016e3a1a0e1ce0f1c0a17945ca40b3891602cc1d5410b9e1a32f46388c7f1982326c657894918861f1434687af0aea188a00ac015046a3d5a00ac10b09ca08d41468011002a07c478682b31dfe071c20482eb129a1fa445f895710f622dc169836d182e0f7c2b68a691b86368c12281eb08723bd43c4941b0eb6107420f846108b60a142a085472b12070c9df42d398e20b4c1b78ed682170a3411a8011002a07c4786810b1dfe0b74204898505d624c419e83df1b26370c9588da2867b1fa445b8be5191632dc16985431d96175459442dd8022005411a828d03e21f4416e86531d9616fc75f899885bb0b743d68f7085bb3c342bc898505d60b74498868b29de1aa422a82831c061c02085c9870bde18fc39887490812001c16e894d0fd225fc4ab88b712823664085929912950ace00889d3098d0a363728014846b0054008813103e31a5c3a48e35020f1d241ac92771d2d00560838f57020e00540f8823f0e5a08d4786828d1ee21eb4175896305661ccc191c3df1b890a3665e8cc119761ccc3d682b312c508fe6ac83f0846b1ee4008801503e2289c0838d290e4615b4686846d0f5a1fa46ca8eff10f622dc14182d307be305c6db94d3278507c60838011046a07c41b683df1b8a36146c98dc30fce1eb4a0d86690a86368c2f78dbc846b041c0088c71191607c45f28c7f0fce32f465d87ad12fe19a49648c9b1d1a0a32083c3f9020d07c66bd8014820f041c3d5801107fa1da45d187e707c6261447e8234820f005400885ef102a18fc4a98d7b07f21eac1f18c6b18c231946348c5f0fca19a200ac011002a367c09881071a12372c6fe8cc31d9239f41b38ee2820f004400a8d9f0262041c04ac131162230441ef889d1b89005604a80151ead071e3b484c6802b005404a81070022071c6948b1106d234342b684c7182e0f7c3b48ded048a36146db87af0aea3a246b395cb0c6e33420e3c095002a041c1b681c707be368c6c28dbd1b261ebc3f38bf0838f005404a81070022131c1ef814d14de1692083c377196e31c463f8be51e92106c1228d671e422c7c7b04095a40e0fe400a8011020e071c6948094838f00545d187e70f56261447e81c703e20f8c11acc6b1e0a53da0f8c01500221da474941c7802a041c04acba30fce1eac4a6895724220f8c633854318bd005600a8f57002217bc31f8ded0f5e34349bd88150c924d1411a87d103d2261c72a8731012a572c588409586ee31c463f8be51e9232bc0e49075077243f200ac015240d017e1b69292802b004400a87e70f561f4440a86491e06261c39894a10d050056903863f130e1cc400a87e51bca31e402f8d7e802b00541f38cd506ce4a4a00ac7ab2b9630d2008c015016e08fc0e381f1012a005400886a50646132478682eb07be368c6d687b11b8615cc74f868b024650443bc432388121a5c39087490e26268c172864f1dfe1f9c4228dcb0fce0db4422941b1b7a150c6c941f180221f3c00a823f012a1b140f88a070af61ee417587891dea0a0c22a897d28123e240aa84bd0a962abc83483a705ca1cc427584991d7a4894a748d9c83e335647b84095802208fc0e3809503e2285468686e5081225fc2b5927f182e28641ef81c9089507c637281f085a731c41468be4812b08fc00880150d8a071c1698d591ee21eb468687e912fe22dc93f8095157a0bac3c48ef5050611549aa83a500c5) (ReplayFast.packedGroup 6 0x1aac0c3416b80a2003c1c781031abe1b946a8819882170e3c0b58fd280a3014405b801102060144007839b17524cc409c803302161bca0c1c9bf09c5042e23785b080a3003c028810a82d70c140f3410b8022003c1c781031abe0534172810b02d6066414181828333495c0074183906a2c441ef8da3146e36da0b5cc4319362f946578c8b1e921ebc3f28a4282170e3c6af81490272053409183f9266204c4180803305ca04263e081310de611bc6a48283021225c452487dc8213226445e8107240a322418e410798764e1461c4103a7f6003a04ac6390cc5020e17f80da8023003c1c793fb1abe004400e800f00a30e3c92b93fb1abe013c376958c8023003c9fd838f1abe004400ec2f91ba500460079257071e4fec6af8271009e1ee4ac68e330d22004452883730f4d00460079257071e4fec6af82711c66013cac6871d0f72004445c87f10fee104a008c0110f76007426383f904b64f1c5c38f2d181100760079257071e4fec6af82712662237c008825b009e56343dd8e3305fe1a4438e8377015a395c09187b90baa12d425c87f1020608ec0e084c70fba0fe44bb882b12e221cc9e381f90e490046007838f27f6357c92b804f2b1a09c45a88e32801f007400780511d5e003c04a80510022194c1268dab099a28a44478199089e1bca028c011012a223c0078051003a0514a8b8083038e50fc08c8299053e1a6401940838022003c00e81450dc601443e780950106041c0ea898b03060424437938e82131f3c25884b5271e284404f850b0a2220843f68bc6820f1b94028408380220254007801d00a20e9c0a295170d3213ac04f807514e1007600e808280a3004404a888f001e01444a980a3102a2c346d98107028a50fc08c8299053e00cc26684d4820f0074028c08300a2025444781070506042409888b30f5a3c345fe4109854a004404a800f0d6e0424a1a81452a2e0e4c275873f099a12ac4b641098e520514a8b84b51e0e1452083c0110b32020a07bd24f2715020e6e98051812a004400787b91cfe4b2c6d98e2b0612020c5b6958d0452014468a4095812a003c75a8dab01ee4ed42ff959c81ef003c00880950ca6093475a816b0fda16043e881452a2e1b8c3dc84d70332493c3188a4b04a20b9c102880f06b6099c389409580223ad40078095021208cc083826301ee051437181c70306545c0859515036e0a6414f83310066152c24c873f09660024229878309a61d4406d41b780223ad400781450dc602540e381830216545405b81090466041c13180f72a2e0e9c3d287a3072208d41be835506a20a1c67493b509561fb431a81b704060ce211ac7cf0f7209a43f68bc7046a195c19980db013a1d44674803309324892134c335067609a404e849900650a1e3d187a50f9e1ee458c92f70f0509a61ac90250f05042e0088eb5001e02540848233020e098c07b87cf02623c340a286e3038e060c20495170f72175425884a90972042c0cc8299053e0cc4019854b08a6134c0da823d05ce1d44912880f0c6e52f20ccc0110b323ad207bc13103323c3420480f684c7004475a8145001e1ee440a8253170608449a883a6838f0514a8b81c6820f0254008800f1d6a0514a8b8599038e1ee414c829f020d08ce0088eb519660252084c011001e3a9475a41078e4206443f84095820e08cc04a810883333c3456c819918fd04260988409158a3c3408484c8812b098c0838233289a02520f8c37719822b646218c7f1e921c6204ac1311e1a0252083c00f00223ad40a286e303b2060ca8b87b91b2207c41349515040a1bcc34b81070f0612ac39f427d969e56d2134c1f10f72364437987cf0d2e1d2408382ba84c7004475a8145001e094c5c18cc9042245bc1d341f18022003c0f88eb483b3076437e42058e9a1d2c06d41f1828a545c04141e9872235320cccc71191632ec6528c9b19820e2422e88a2803b374c008800f0f721c849a087f1293a2a94018802f003a064610287f91135042e7188e6b1ce2392c214826281071ee438e86910a2a1fc426c85870fe6020a080c959017101e668489431a0d019e6d28e3f1c72019c1b482b51e9a04047a840679b4a55e471f40638f9e1d240c688090332498a00ad5b512aa012c033400f802a204c4478191001e2fec03181310dce001c204807901ef0f1407b8c850cd20c8a07bc3df1b2501e66868409197a31c463f8c9b195e32ec34487c5071215d4916406380223ad40a2800f002a17cc1d4400f8322004400a888f1d6a01e4098800f0f9e0754428928b0812001c4b1897f128e4b246e3806307be2f12007c01100f204c400a888f03223ad40c281ef01ee07a40858409073e003a0f4c01103d200520f5ccbd18fe32ec621894919821eb444b40f7802200549d68eb480f306440088015111e3ad40a287b900f20c6407b4191a89a0052007c00712fe4b246088e251b8e003c588955905d237145fb8db6801f37a42ba8007182225fc93f8985250a37dc6c28ce3001e1a341b383b080f30644134401580223ad40a280152a2e01e431081c7805e2a9203cc01500223ad40e380791a1a34fc2048287158a25fc9648063021330440f58b1080c731c463f8c432ab2330200ac0111d6a00543e781c703aa01e413e806303e204247b88c1107821662084c6970e4204220f8c4091a1a330c6458c9b196e))))) (q (q (q (ReplayFast.packedGroup 6 0xe3c00894351d69004600887d1001e0e3c99887b900ce00742c086530092105c0f1807927f6172422688c280f30e3c99887b902f6495c9fd85d3089a1982024c00f00221f4400e86530b02019c1c793310f720bd402493fb0b9211340e3404985f21ee41c7925727f60a846c485d3089a4adc07b401d801e0e3c024806700221f44007838f26621ee417a8103003a2ea40e38555089a17241888a1708261ff492b83270fe10076007801d00cf00443e8800f071e4cc43dc8067082e01e42c081e302062b7c92b4079801e0e3c024806780221f44007838f26621ee492b93fb009e09c42aa958d0f4e2b7c3488a0e8093357c9fd402f970e2d2465285df196d0046007838f26621ee4008802f074e321c0ed89b3082e09cc5a78681066237cc56087ef0ffa1c3c4ed84511bad00be008800f071e4cc43dc810703320a6414f833100f2254c0248859005e4f6c3fe85208093041c00880790092003c0cc806712a61cb4998829f05320cc40f0838f0f7203a421387f7098a3c1c07b40e98a4211ac50d40ad99821f8c0b54079820e02dc00793fb0246019c02480e903320a0c03c9331020e0a7c008829906620e3c3dc80ad10b204e46e940ad826202b42b08789030503a60079331020e066414f801105320cc4033838f0f7203a432193db10b21bca083c0490262019c008800f071e05840cb812b03320a0c0d88f7127f6048c0838789182106c60f09331102a190c0d88427025e33245d8867c836318949ec880c832f0584024813100ce003c008838f24ae1b642bd8aff2b1a10443fb880322e23f8427d83a50b4d0586033804902620044007838f03320a0c93081c100f210240958161015a4fec0918c171ee2304426e8e311c1e34b473841918f1226fa056cad9015905860f087b92682058439740ad9982322c65d8c9b194a2a4c3864079801e01240989289098d01260338011001e0e3c3dc80ad05f22b5c390841103c60874024829f00f101260248530815b003c0338011071e1ee40c886971eca02b20c8c06703221c6c3794191801e00440338199131629ac03c41098e7a204c2ab877280f3003c1c793310f7249d40f98078815b1f3c83b823680f3104438b82d7100241da033c011001e0e3c99887b903320a8415280ad24c2078c22780670e52133423981d480cf066435a86ed032202b4098819905420a943dc800f071e4cc400885c524c2078c28e87a7089e0a741a48d13032e019c20887f70fe1019e1418131021201e41bb82e527ae019c502884906ba1f8c6ee8756832f0e945924191833205163dc86b52681042666087e3179102b60079331002206642e2838f0f721c7434887a7015a4b2c26887f2815b003c0088199054a0a7438e80ad028a4fec09c8eb4815b003c0cc82a5053a00449988e810e3a1ee41c785c50d221e9c0c882a1015a065c1a48d13050607841bb810903964fec9ab84c70272226c102834703622e8460b8c7108ae29720d8c1b30362331a0e5cad9106a21aa084c1990542003c152829d00224cc4740871d0f720e3c2e286910f4e06440cb82e50692344c0f0810302460ff409c8519113612541028acb00ee12a49048377176e04220cbc411100216aa0c8d17103221fd49ed41458e7a226a083ccc10fc6072a05dce111cc212fc73b40118022003c1c783a7020e065c05d8131028a040a05dc299001e213c1c793310f722b5c1e380bb03ae200401981f327f21b6a0cbc1e7020e003c1c78011074e4cc43dc899b032e040c0a9811d24922b24379419780f60e3c48493310f7248e4409871b0e7a065c21385570ee62a2432f84db05d907a634b87490da61e0a0f3c107001e0e3c00883a712124cc43dc881503ce55ec1d7899b24c2040c0a9814f023a4924100958d249e10444018427070619ea0f3c00f0f72004440a810703ce004c7b841e7801e1ee4008934103ce1c8409893fb028b051426341e7801e1ee40089341102a041c1c783a72662262c4cd872f0206054c0a7811d249256340f98273249e10442068201100620e2083c6ed020d077693e82088217132c06d41078dca003c998838f0022040c0f4811d074e054c0a282a105061ee4085807b020e16ac42e870527f1041e17284c702461f04083410b8022040c0a28b5280cf20d491087af00ce368a028cc8b1936330c6578cb700a22b643d787e5297d0046008888f0215072e64d8ca515b2037a0e3c139029200ca0bfd49b1935042e007838f0206357c1ac801126621ee40e381dd0f9e042c0e5839b05e2066402782291ba604e4231854b040e11349fc86df0a1605fc5c484c483bb071c379410b838e003c1c781031abe077455a810a83bb3d9400741c78dca004411f81c7001e0e3c0818d5f24ae09c4719804f0e524cc43dc84c70a3211cc26781d58ce61fc20e3c00f0206004411f838f1abe495c1388e330f822a84238828305ca048c083c3f915b21f744b88899117a041c9028c99195a3bcc65a417f8e5a1fec95784132732143410381dd098905ae660817f0ef232ea028ccaf194a18e465b401182d602dc0818199009e0a0c007805102d60e6c0ea838f0f9e071c6af82f106b2072c09893310f72004409c84630a96113436f8731148e06da0eac38f26621ee436681410fa9071e3dc872b05421a3c6ac82fb1e2106dea1183130f1239ac2018e111cf2) (q (ReplayFast.packedGroup 6 0x12ec29f8aa88367001c2048e9f036625fc60c8ddb24fe39ea02fc02f001e06649478139029a048c0d7829f05420a6414180490fa60e343dc83cd2a1210ac1df81a7034a297c0e5805f038e02fc0318aa706fa1cb40dbcbb70521017e017800f03324a3c0a681cb0f721f4c1c683cd02720124a8483bf000e06940d3842b035e0a84091828303521cc436381a30d9e111c2b88151097613140db81b315b2017c73941b3800e3a7c0d941cb835e066414c800f0fa60e3401783cd0f724a3c0a68139009254241df8a5f000e06940d3842b054219fc091829f050606a440a8953128a072c0e380bf02a20df43d3868703c207544ff41e18df21de457d41d593d627a42ec8290838f04e43dc854b038e11343c141cb83461b3c0a888848367001c60487bf123106660d78049005e003c3e9801d029a05240d98199249106ce1c681b1a5ea05aa0ccc049035e1b944cd41878dca01220c1c3310a7905e65538acf1d3e30243df8a9c82bb003c3e9838d0f721b2c3d3815111e5033e26285108093003c0178b810de60124007838d005e06a43e987b9035e4ad414e947b054a0f2444980cb01b205c4407844f0a3a10542c387a680a32b641878c41187e061c61b40498de6003c3e9838d005e0f4400e81a5034e052446c87b90092323c0d7829d14b60142020c71d0081014614e800f0fa60e343dc86af0d6e1a0425d80bf019a4d242b740498f7200bc00e8149001e1f4c46c838d035e0a7452d814d009235ec1e6842b28da0a0c1e881a5034e06a40f286af0d6a1e9c25d804102a210ec262805080a714743404051800e0ddc0298051019e0c4c1de836d0f5e2f0442187332836150c709405380a605561fc8ad880a7001c60487bf0f7a0fe465040498d66111a020d3091db100be00787d3071a00bc02484251a6633b402992ab0082523c329888880a7012400793311a6600bc1c6801d0222014c4308ed080a733b469984250fa60e343dc948f07aa354c580865311620d7438582b90ca21d4a024c1550f72003c017804900a606bc14f801d0fa605743658a5082bb0e3436589dc82ab0124007838d02aa1dd4a844155805e01240d780530542041c14c82830f72003c1c686f713ba17bc343801d0246237c5148a7d04821eac095c96b0ef221e44e58a7715aa4f0c5734053835e00bc024812b1316014c0ae800e82571b940244053801e1f4c1c68bef0af205ac0aa8052822b28742e18dde820f1a5c3a48e34809300bc00787d3071a045402481af04de51ec95a80cb020e04ac00e8c150ab1041e1c6856502f20f3a024c115291e00bc00787d3071a27742bc827b00920b1c50f80cb018a0d4c40487ed0306041c9ad89c0820f003c017838d13ba09ec083932702aa2c22083c00f005e0e344ee869311be041a0c1c00f0fa60e3401789dd04f60b1c06583ad0be228ba08ac02f001e1f4c1c6801d022a06bc1e8877513ba02dc13a804f0d5e0aaa08ac35f003a00bc00787d3071a06bc02783d10eea27742bc86af02d5043e3d595cb1455014e0298c26820f3aec017c00f0fa600bc1c68404805f007400787d3071a1ee401781af009e041c0ac8a510eea04541e886cb04f1041e0278a350fa60e340a08a4128f609bc37080b70555021640983ae805f007400787d3071a1ee40178085035e013c52887750d965422053c0a703d10216007801d005e302c3e9838d010a0b1c50f80d5021a0f3a042c01d001e1f4c1c687b9010a04540878278810b003c3e9838d1481018e04280bf0ca900be3dc800f071a00740318493005e35640aa8141020e06bc14182991c1a304c00480bf01924bb40be825900e226c43c489b682c3022404280bf01962072083c063003a050400787d3071a1ee42cd808b8f4e1b2c7064063805e3564379402f803a055400787d3071a1ee40458161005e4aa43d088f5035d00be3dc800f071a00740cc849302c2060c3e981070f4215ec031802f0582232a017c02f11bd05ee915830705621e3c06a8b1680c71e843a480a7055e119c031878305fa1fb42e8827e820f06640b08183001e00740aa81410fa60e343dc87a710b21a5c503802f953205ec08385e1005d06663798161801e060c12d808b003a05043e9838d0f7206c40cc849325ea1a3c2bd859d02c206bc22788cb019200240be80711342265c4db8991134e3fc44cf41b1a41a2bdc9bc8cca833300740a0800f0fa60e343dc81990f4e15f40d7844f199e232a0d7d381001d066600789e10039060e00e8155035e022c007801d071a060c3dc814503321e84543800f09061ee41c6801d0926205440f8ba50c9a136c3e98b69119506660aa881502821ee42d084c3017e12b470d4145801e05149c041838de6003c3e987b9102a207c045838d003a05040be8483032e1e84222857d02c20d840c19380832f11f42d04183a56a232a0b0d309089e3522045c00f003a05540a087d3071a1ee42ea859f0b361e9c0b0869715921f54042808b02f612d4285417b94fa281c54c8c0907f21efc4f5416182c21bca0b5c7b92699058600787b9071a1f4c00e859b13c21e9a0a8c0270056162a083c00702a2279c2f487891759033e0678e3c814f029c099823682074c2410240e98f420e343dc88cb1dbe0b1a03cc7b913361a843a086f280931ee40244067940a43e2024c34f11250076947800f801e) (ReplayFast.packedGroup 6 0xe34015801d027a053c0c182c1148100ae017800f00820e343dc802b027a054c042402b801e00bc00a929f0fa60e341d6870900f2262c0b480d7009610b499383d480130054007802f253e52740078041005e0124004801d027a053c1c687b910b2161c5524009802a003c017929f293a003c0178041009200243dc838d0dee2a92004c0410dce012400a8041001e00bc94f87d3071a1ee40048017005602fc06693a9299a054405992cf0ade185c3d386c90975002602480150082003c017929f0fa60e343dc81af05060a8414c80690c2e0074091813d128a047470689ef089a00245b484bb011201c406195cc80e305f4a0f807081131e1420485af09e2488c044878917a902260438215171651f45cb408787f22d02034c00f1c0200ba024c02f00920764034802f0082003c1c687b90a92053c9474069805e003c94f8015009252740ec8041071a021c0d7801d029e01a2043c38d25ea161c28a4049809200a400b81af055601e6372804080930104017800f071a1ee404386f7003201241978743003a151408e82c1022900660078041005e1f4c1c68019027a16140d883ac8093005400787b900820e3404386f70fa600bc024929f003a048c0a78545023a216416085710dca10240838e35000e1384398874f0ea225344ab83d1079a4df42de807900ba043c0cc875b160d01e6204800712fe25041bb8e9f00f22edc07d83f9014d021e007838d005e012402087b9003a04f4042c14f10b209840d786e5055501260a993ff01c6262c0564015801e00bc94f838d102a00542128d330846075c0fb4015902a003c3e9838d0f7200544a98049053e0a644de8145005e1ee49a080150e4255ec02482830082320c007881f0e7209541c6929f102a4d44a87802700564ea4a8b898312a602144c387310112048c19681a30da215c499d85f70a7e021c0db408996362c54581876313fd021e55580870eb2255c49786ad29522a4422e8ab2810f2c3c54a8a79157102163e9858b011501263dc802f002a55ec0208c83001e1ce440f816108d2095421d8cc8802b05140208c83001e1ce440f802f002a06bc4c58049010e07b4097854c80932d3c93882ab0052036a00ac7b926821f4c9c080ab1336262c00a872f065e2bbc321858b107a2d3c0b54041801e1f4c1c68041084a33b4a4783cc80830124020888f0de501a69938e0c809300bc02081af001e4a7c9a4801d027a0212020c069016e00740178153001e1f4c1c680bb035e01a451a947b027a4a7c520814f02460104070828302d615c42c080dd03d6012404481c281771bb403440898812001c04480bb1719038651a947b10264a7c3e9838d0f72207cabd89c91336262c07b80e1029e0aac6d4802907690386a8b827d015a18a4167406980d21bca06bc1ed299d01a60d7800f005e4a7c034801d027a5274042c29d05421f4c1c687b90aca2b7c706877101ad01a60d7829d054200bc00787d3071a29b4020929f0f724d0440f86b10f4e01a40428cfb01af04340744085815a545c0294041835e003c017929f0fa6010499884251a66045c27f81d70aca1bca020c085005e003c0d780410de502e63dc92cb0e3e02ac94f87d3071a02e4a1f80a302d2083c0e8811f04be1e9c1ee80fd01fe13f430f40b9a93a1c7c3e9898b02d202640259327197e1fec10283d5045e2ab2056c27d02d2012c054404181564a7c3e9838d0f7229b4150829d0e3a1a4402089fb0f4e04f408d83d5023e10b4a6740aba53e1f4c1c687b9268239fc390871d131602ac0a782ab264e05ac01483d1148216f447040ab903e20543e9951704fa20f432185ed0e9a20ea00ac98b02a62bfc0b4883d0029029e6d28e271c0a247471e405f85ee2712024cf0d00923a7c7138e3719de38146ed81011c7901266458cbb198226e464d402f801e1f4c017804926621094699925727f63a3c6768a3b03c609bc0a48183291d012602486e7005e003c5c0805e811310244b18933017234143348cee80f330e40558c9280bf01243738049016e06bc00787d300be0e3406b804900f2262c51a947b07a2022457f8283014e2b641fc8154814f102440980a70159035e0428048815b02b478689631266361c73586ab1bea0a1468140a787f22e7c0e340898fa6190c0fa81cf068606ac732407980be0124007802f0fa60e343dc81af1316266c04480a70b161e9c92780f706e201e2053c02f1da6003a044c99b1316003c1c687d30f7218440ce8e8701ee1ddc2c540638f7e04d202fc6ed0093003c017838d0f72012402f8ed310aa05dc37b806301124a3c4638123074e28a453994cd273a0a0c00484091c5a275c2ea8c090efe04aa044c02f0092017c007885502ee0b040c381af055617fc4374063930e19242fd86dc80bf0124007802f035e017c0e680a7251e0a6414f8123029a04e40c18d0b011200ac065806314fa1cb406b857102f1029e00787d3005e01240d7805f02ba0734141838d0f72061c00e812302924c9cac69509014e069c0d2837701c207c45db81558322100a070c15501c2072a0ccc8351e91029e34b82e3014d05760a68aff044a502202fc02f001e0664947814d035e0a8402482990cfe04e4091838d0fa61ee402f82c300122da4a9486cb0f4e111c2b8815d0365072e1fc81c79c120e020d9c007081206cc2ea8ad91ce6))) (q (ReplayFast.packedGroup 6 0x440a280b7027e31b20a2c011026a006405b8703027f3b84031413580224e049ae411d802204d402888531d36181c3ed87ab07de0fe43e9811d016e1d94627852f0aee18dc9198a3f027320543e98a47018a04ca09ac01100a24e043ed8703016e205422e80191dea026451f811304ae04ce40f87d3040a201ca91864d122d04ae38d9498823f1edc2bd8afd0c9503a640d87d3103e1cf453280e8823b1edc2bd8a631ae5046e34b851e81d328d40748806822f1c6c8b84011804a1f6c00841159a7a2b6c6ab410f8d1224c449e8d5b287502ce3d5925d272e1df4483401988ba0062017c7ab12e202cc017410796622d9cad58b4a82031a7c6f5404b8d36012a07fc69705c503ee203800881ef1a7467340f38afa04fa074c72704d5039ea55861a81c7176c42540e186aa039a06ec7e7015d035e10d829481773b345dc40b98ea6412429a853b1ff502ce3d5897101660cfc698845d0d4d02ce5f38d1e815735a419f8d4480c71edc2bc87d902ee36c475182790093125c274404786d23b92015c56900ee3c9a00ec6e5001e1f6c27b801d1a6a011a00ec00f0fb613dc0158049008e00742ea800f0f6a1f6c38180990bc61f640bb8f430112094c35c8e2d096e141a015c00f0092352437687db0f5628fc3f180631e8625344ab83f907de00aa031c00f0fb601246a48a3f0fc602dc55d80b88093003c3ed84f701560124395801d001e11bc24086ed016e005403180988157003c3ed84f7090211bc024872b08aa007400786ed0e0602dc00a84e90eba02b43b28af10fb9018e274875c80931154023800f00c6012403d80dd0fb61c0c5668f428093012400780b715760262024c455001e02cc0238253102a0122031c455001e1f6c03187031e86178c00c40638d221c74023801d001e1f6c25984a5095a12c427b87030a9e02ac12986370eca02640de857302c6018a059c01913f902ae0bb91730b9602ac3d4409d813a103a00ac0151415017604e851c808f0144023801d001e035c02e808b016602ec06ec3ef151d02ce3e98395084a3f3c1e780b31d21022e2bc85f5032d017606b8047003a1c7402e808a81af011c00e800f0fa611f49b58b05029602dc21a8a4708560afc2a840bb8fb61d945618f42816f0fe44ef40b38af651145fc405f8fa60e54212952310da0d74208405da6123524322805c808f003c02f8047013201e605680c080d71f4c212806b19d9011e0078703008e1f6c007801d00be1bb42f184f701663d0a023c00f00be1f6c00e8079008e179c05b89fc808f017c00e80470bfe02ea03cc395084a2ba427b40198f5600644b887dd0efa4d1a02fc00f00be02640078703001e017c0568d4908aa1eac3ee801912e1017e6a4801d0c8a4c2434880470e5601e402f4019917a006205dc72b02ee358c7418e8f01761ae43d18695248e282c3fe955c81774d540bb872b08de12046ce84e91dd255743fe84a50b9501e6322869126121ed403c8cea80bf017c24a40b79812139c3de8b26808f011c028c00f26b9011e028800f0f5602dc37680bb015a0304724804707de17f44da8aeb1355030660487e31cbd02ee05b800f0132003c028801d068602dc05280b9815a302205bc051001e00743ed87ab0bfe05dc6b189ad09be1bb405980a5022625ac11e8be9124e3d0c3818acd0c32178c21f8ecc8167205461e86490cb628e2056c7bf0f7a26a2052c3ef2901014600787db09ee02943488d4926121c7400e800f0f6a01443e9842b084a1bb404284a5090211bc25884e90f4e02ac51880ad005a3ccc05380b3078606ea059c3771a92115400780b10f0e1efc3b240ad8d224c243da83030d022982055c80502661c42028c0a504421a446a493090e3a00743da87d309fe120423784e90f4e02ac05687310aa2523c1bb84b1001e1f6c020823d07f20142056c7110266203a055d30909d21a4438e87b50c8a2c04aae948f14b1029e1fc8928814b1c7470e40998e0617643b2408b8c161bb423e87b50c3a1ae40a5813b0f461e6c34a86930112147492a8a5b034a02fcab740898f4228f2042c4b30d7101e61cb849480e31ae4505865c80d312c439b405d891211d4052404b872e3a82024c4b10d09010625984b1037e30cc433402f97ce3482015cc4918b217f46128c54803b003c01240199516253200ad48f057e03ca007c7db00131ee4007838d005e010400a8009266234cc67681d70032213c17a854b0b061f4c212929f07fd006669981d719da235421293310fa601ec66d87490446211c40489ef0e0e14cc6ff8537121e074c4ae4009802a003c017929f293a00bc004888f0082003c3e9838d0f720064051801d027a053c42c804902320184162802b041a0d441be85491b99012609e838d0f720a6408e820713de345a015c0a302320184162820d06a243e44c9861f0c5a111200ec009005e0064051872d001e005494f87d3071a1ee41d69403287e083c14c822704be031406080fd161a047ca6c80b90525006600a802f0012223c0078041253e1f4c1c687b906ee00ac37b8019003a048c0a9814f0a8a04742a48859058215c40d782830aca38d408383cd07a21cc43a78751000e10b453d937d0b7a171c04c820d098a260c25d84550092017402592531b9d012e003810e8093001c5db817f1c1223fc649402b8082003c017929f0fa6) (q (ReplayFast.packedGroup 6 0x2c61b586891e721de201ec03d07ee0fac5b1403d967e0fb462840378de20a0c3e687ad0d4600dc9c080b1007a2dac1f6824707ee30c41b58811131250542ea81ff133a311a01bc2830f9a20444c494150c121ba425c8037071a04049c9403784b60ddc35180b116d62f8401b815b07da30c46258c4d06d604a477580e28203302c07bc0f7143e411c52040f7879e0f343b8810c806f056c351803d17c202c414482df048600dc7c740bd81ee02f207fcb3708ba2ce205ecaf9017a3eea07bc2db05a20b7c7e340b181622cbc1458b4a81e31eb48828d7701d31eb49298985074224c49428596818f0e6409040c18ef20e8474f40299ad629fc6a340218fa6051200bcad124a5003e00780170052008435182ab270202da058c28f118102ae279801081070a3c008404d82ee110433b82c11ae900463d6878c801f003c008935c80331f4c1ca84048023006401086a30022012e67e885480230044760801880231a8c010801900221c0c3ed8f430096178c3d683ef07f22f6412283d70dfe1f9c75694bd1a5e029a025c7db1e861a8c010801900221c0c2f181770f5a0f5c37f87e70bfe26b475688a712d6029c3c089030882127c2ca8edf1462048c17385ba80234d6c2bc85f525161edc0bb87d9002221bc9a64019801e012c3b2809900321efc1f787dd12e20fe43088cf50fca1f4c0e78c4e8033012c3ed8f4300320fe401080990e061d943df87dd12e222f4aa2845512ee20ac3ed88a72b063bdc3f287e30fa61bfc49b8a3f084a235404184ff0155012e00c8021009a012c3058f011c5e11dc079882703fa1b9c054404b8fb61a8c37980190c164aa43ce8913072e11dc77e802106ee1d9435182a90582012ca8483cd008a0d6c0b984c50976123447986a305521f6c7a185dd0b6e382405889368153031c2af84a0809b34fc00cc00f009a1f6c3b280bb00321c0a026c0a9004203040088607180a04dc1cb826f009903061298147008623da054ced300421a8c1548021018200440a393f5112a3a9423f83d90afe486421980a8818303043ed80210d46047c1548011028e4fd444a8f430eca115423f83d90f4a15fc21a87bf0bba3a6405482c1020228fa060c7db0d461bca056c46b01ee133c19282f30edd02ae5f18c591946315c64c40a787de0fe462a404d8fa6291c21583cc808b168450985a8807f2ba430283971415008e2ff8113007e21244dd8967002a0cec302822b091d0086007935d0fb6002401180210d4602dc02285fb02ee110424f87970f5235d476f8a3116c20b04323850501b601d46d740458fb604fc2fd81770fb21bcc01f881b0ace4eb400880450226029c90e82570292275406d4023801e1d940118099009a02dc4798020814f028423d8f6a809b1c0c2b980210d461f6c30886f3033a03a405d89b9147d008e05b802111e6008405b87db0d46299c3794021801e1f6c27b8021016e1a8c026813f02c202dc09f8022807f05dc055886f007e13a495a875c804717fc0bb87270046016c51a8eb90226036c24880f100ee0cec0dd95a92b2d013601086e7004201340b0855d0e061d942b980b5015a1f744b888bd0b26115405b80c1146a1f4c39384ff0e7a04ac78e8beb085a17e424888d9099624d492a404d99f20086007935d0d461f6c379804d1dc2127c2ff817722e600843d48d7516c20b0405380ff0e5a0edc33b84c500ea11ec25d40ffa7020582053c86f00120ab2026c0a727021a8c3ed80a701fe047439686f3009a028c05a87db0eca3d0c38187bf08421f72026c7d7009a23c405a87650e061efc3ee8971117a551422a81439f9e1cb47478ced084a1a6417885210142033a026c0b50eca1efc02680c100960e5c13b8280823b1cb437987d70c163c0407984771dfa4aa465487a5090a18ec025827705de0bdca848153019e3cf4262809b023a036a07fc0a70d461f6c3798011253e05843db860b028e05549fa95170966129423f813703760af40b988d2814f03fc053814281ff1a8c3ed86f302ba0a0c780814d02961d947a182ad042a09c407f8a3e82bb1f6c0ae800902c31f6c05d8f43067e1c0a0aeced30fb60a0c3b28f430bba38220aac14702e9054e06a81730f320f42095c8130e7a04ac27f88070472154a0a8c42d123d052631584970041013605a87dd12f2249c4b8892f11fa302447280c10fce11541f78d23145a349475e8823009a16240194145884a28ea0a1c2831c1104de21a8bf881eb094c99040b381ea092c05941358e3e133c2358508813f027c1a5410b81461c7c08c82c500c250fc10682f305ee43e4088837d0a1a546428840f581ea042c0eb813704150476379849d097504562588d2682172faca288301006503d60a1860c816b24a41f98c5281671c7ca2887111b42042a055c0310fbd020e268871f24ca3454654853f01ea1d6439880b51c521c5432b8082810f499468a855f03f90136050847b1a2900be1fd8086802300bc008801d0fb64e047b8402f8022007456940198f7e1732008c0192702004200ccecd00224e0408e8145003200bc2ee8764805f1f6c7a14019802204741f7814507f204d400c802f009a1d943df8ac31d521f9422a8adb189d01366a587bf18123aa43f28455022900be00c83ef1a7234f45f987d30f7e091405987dd018202ac026802e828b0fe41f78135023a) (ReplayFast.packedGroup 6 0x2ed200ccd7119a5003e5cc800e802f09bc4fd400f8dde00045b2400388e6121c27440018032002400c800f14aa006408080010fa61a8c00b8003146a21a200bc8f30de5004612b802b00ee002e90a81be8003006400780110016005c0118d2b0fce000467c81c5006e351a000c00f0032005c008800b004634ac3f38c5b0e4e3d0c08087ad17fe00041228a3f0f12261414182db1ace10649558d5d1aee00fc3988d550f86043a01bcccd0dce03c200bc00b003200440078023002e33e40e280bb07d60e7463f87e70079008e092806a802f006408080110016000451f87e3146a1f4c393801700b63ae4248878901660a0c3db857905260cd200bc019020200440058001147e1f8c7a1800f20461eb4500801711da1e2477a894d0fd202cc1d08455124221ec2bd942b0baa2b1a00bc7ad0c7215dc1f58cf718fd00063e984ff085a28d4393810900023642005c0191e860044080800f002e316c669836705121f4c01b805918b6334c1b382890fa600dc51a88130f5a34ac00585fd0e361cf40118047100e26546a388bb0c6e12f42b18d60806f2ffc3c48cd7048a17f445f832b0871005e008801700b2004451a88130fa6040400c8017001e35c41c58037147e1c6c39e84ff100e2654216853305ce036c023817711763434041812300ee06d2023ca350e361cf44ca88130fa6201c29982e709fe10b4410810925e60832011d28b028e008a01bc019001e52a449692c907d631fc1c2800b05d210c42004023946a204c3e9871b0e7a13fc4038995085a042441092f303b9005e0088019001e0e2c3c48a3f0d460aa44098117023a3a14a1440118202011c00880170032003c0118d47009a35ac46a8d3307ae35840e080951aa9008e0268019001e35ac6be8023001e00646be806d0ec2255c3d6803712990136007801900da35f46b587ad1a561f9c026941b01ee150c1418d3701c60184162810b00520d443cc8ee90eb901363f3806d1afa35ac3d6941b0047150c69f8d36802f003c00c8011008e040400b8d2b072a02ac0358057035228fc77a84550286333200bc019001e00446b58bff048a01b46be8a4f14a6011c08087ad0d461f9c77b8d6712d6506c4ab8419083e107448d85410a86151c3ad884d1a6e1cc43e989110e5a203c31b8ed50baa005c01481770046127c3d485ce802f06142c68efd0bd6362c6b04011808e0404026801107d6005c00c800f1e86326c46a8d3307ae32bc0e080951401005e0aa8019001e01ac02b88d5004233b451f82c305ca1e241be8aaf05060a2c030894a802300647a1804d008e003c00b8ab701ba0fac66b8921193631fc3f3801124a6027c2c8845508ba08f405d8df90ce1037614580dd0fce31fa06ecab705060a2c64d809f01d2046422e80ba802f011c02681010032003c7a180dd07d631fc3f3801681bb4a2c5008147156e1eb4141828b18fe1f9c06e8ea5195d03764b5891b0c724bac0e0820b047a046433785430175027e3d68c9b18fe2f9c3f480e912ae22b422a845d19161fac466943e809b011c0808019001e1eb47a19023009a027c02b8d33147e07043f1878907423be204fc019001e027c059c0191e86003c81187ad023a1fa44c2828b074221ec9428c9b18fe50e49e18a01141a32ba026c0191e86040402680ab80d6047c747404d801e0064811804d013f1f9c52b404d82020fac3d687e910f625344908019001e31fc0268caf013e048c1d0885f2811027e2bd87b70f5a3be456381c10baa18d4a15941311f2110c22a813b09d203742768cbc809b1eb44b5891b0fd221ec0e493c325d60e8450085f50155011e00c800f009a35ac62d8cd3051235f41b486a305521eb43c48cd70bfa255c3ad80470e6234dc38f83771e720b244b1404d820e006400786a305520e2c1bb8199156e3cdc79c86f3023a1f5c00c8f4302021eb43c48cd70ef2494ca0d8a3f12ae1a1c22a853f0a861d6c05d87310e3e499409a9451254a027c08d80b3009a162c15788d8823b00441ce83eb025a2f92083c019001e1a8c15481010f5a041c6be8c5b1ad6334c1b4828906ee3ce409f86f31aaa047c6b086390aee059c3c49221097a28fc1728236820f006400786a3055204041c58f4306ee066455b8f390c161eb4008941b0246150ca1780ba8203006427b40f78f5a494ca0d84551bf23332071cd470f5a2534083895708aa1fac66640ab8156494a00cc7cd070e0062060c38d02024a3c07b8299270102c63d98811243500665cc8018807b1174074403780ae26d200cc019006e1f34947938105320e34374898f01ed00661f280370f9a1eb4378803d16d602c4060811d10222624a0a85d500320ca41fb85d516b22d6c1b6811516422672060c03707ca02c401e86f116d6312c59885e510222624a0a8019189a0ca4624812901c604545ec40b187d60484408803d0f9a1bc45b587e1282a175437480b10ae601ac1948129146603043448b4282531f943f38b9f18f23a54639412187da2ce208ec3f716b9041ea4d878b110d02c61f68b3a806f2e6401b83e50dd21f3437880b10d46263c080c38d020e04041d5898b021b290495a947b079e03540be4107871a4e04947814f027a4c9c52040b18dd22dac351837705521eb405883f707d60db44f8810681632dac3518377055204341f68c55016230c2086cb2f1686)))) (q (q (ReplayFast.packedGroup 6 0x10c2a883cb02e605c4019804901761f4c0358059000e011450284b7094e01545aa883e80ab00fc7a1876b0c6a14a40224049815a345ca6c8a3f097a0b947f74043a91e5364021402b803a00643778f43001e000c69a86ed007e271c0268479095a011405d401d80321bbc7a1800f000634d4376803f138e013400d800b022a02ec02c8007018e00643778f430036003c0018d35009a271c376803f0016045405d80470a86016400387d30962008c254801d05461abc015833116aa114c51f8041897a1ccc3468dba805b1cac35c805d0675008613683451121007639587b50d72022428e81ad0139000e00c86ed0005006e3b28a028007002c00c872b0006006c01686950536008c37286ef010a01a423e8479095a3d0c27b803f02be02ec02081bb0a86259c75981770666523c00e401192e6239a001c0190dca000a003c0111769000e007800b00321cac3da80030fb205dc51085ff01121e941cc917300c612ac79981ba8007003c00c86ef008e00fc7a1800b0e5600844e38003009a1f4c03580070176150c02188d9008a019c50284b7138e2edc02486911e6606fc0dd89bb1c31012651f8b9f1e3101162a18f83086d010e7a1803f0176150c023889f058e224c51f8a0515e5001e005800f00321bbc010804d00d61f4c01f80490006271c023872b008a054446c804300ea147401580070d71010e3e988d902a21cac021855f098a097421581bf0cba3cca021c72b09761124021850b1e66026c9db404580d61f4c1638a1f1126035406c880f0cbe011475e802a809b3d0c05a80731405000e00780190dde00847a180490fa601ac026815111b2000c25c803f0176150c005806b0baa271c02384b50952007415186af00aa1d9403c80ef16aa004202ac543140601645da8b55147e3c3478c401d803a337c501839d284a3e3462d40038baa1bbc4e38047007e002c0018069154600ac003cebd015a001c51f8733129a255c4b8875b29ee01b41ce9425142a26ba026c00b0fa6175400780190dde00844e38f430e56227ca4782c7143e224c51f80c501aa03641a9880f0fc618dc32f8981002a270429f82a31e0e00aa024c46f09021f4c0154021801e0064005802117f1011e0538a22807f00fc76740458e560a8c0508037067614441aa90f8805713a4015400380061ed434980890d5e05c40d681a700aa00ca001c4730006121c015400f801e13da021c72b0d22147435780a1139900f6024850480531ed43d08693005100de011872b00e100ae019817111b2287c1e740298fb213a44f9803280471cac34a829b0d7100863d081df086900660008ad30032000454d401980022e645b2401780fa0cda005c0010016006400b802915a5005e00b800100161bb4569401780161d943df800115a6006400b86110042008c69a82530e0602642b98a8d0246010c0df40238002002c5698021003a3b3400c80170c2200fc1bb87db0f562b940158815090604cc0088a3f014a25fc25f894129be23cc05340218032005c005800115a6156c068881501e900461f788e88017005c00c87d3095e005c00c890d176a002c281839d00423b045018573138e1f4c30881390a5e004418a4021802e002c0cf80198046005a005c017001614ac2f7864926f6261c27b8a390a7223bc089400b80421bb40054011947e02ec4a584bf07d63582005c017103e00841bb802300161ce464180db15421844008400b802e0084011890d0332509400c8377102a1f4c06880bb011e1844241800b005604cc51f805f02f640544d282e914ad008e1fa84f68043005c0008b65121a2a6a00bc00100462b4c3768023001e13dc0008ad3005200fc01b87031e861d942ee87bf0fba25c445e954508aa0fbc561800115a61f9c4da86ff0d221c746a48017004100de011800f1e8613dc0008ad300521d942ee87bf0fba25dc415803d008a117c05d40298bfe00dc313801c8047003c0008a9b0dda003c01484f700022a6c04589c7006e02ec2ff81771e863b3c2a1816d0045005e3728016806f11e437287290f6a1f640bb85ff0112189c35c4029801e000454d86ed001e0064767837703323d0c02389c7073a00dc05d8543009a016c6aa802900b2358446a8d2b0fce506a02dc5431402175c02d8f67096a3d8a02dc5d70fd2037c92e88a102460e8411e831f011a084202cc7e50c7252fa026cecf1e8602ec2a1839d138e00641bb8199284a023c0268029048a2ca47918be91d8901367c68a00806f0e744e380191d9e06640008a9b1e861ca43728479009a016c6aa8d77006e358446a8d2b00b21f9c5758a3e80b7000454d8729003228042eb803711da235402c8a3f1e1a1fa406f88a107420c5c52b40598e521a446a484d1141100de2eb8639006d013623c86e5073a271c00c8ecf06ee06647a19425009a35546bb802900ae358433a8a3f136a2baa02bc7e51dcd0136a128a01025a15cc2eb8e9f0fca1f8c77588ed010e28fa023c00f00323b3c1bb819900022a6c7a184f71a6a182c02294250176002c04785431d863b14a0d400b904e2fa400540458c1634d423e872915ee3c0437280f314ea3014978850f008e011427a8d6e808f182c78085a11226052c02285511aea09c416b80a925c235ba01fc3ef10e100f61fc88fa806f15d43f28aed1302059c22a8d1880471d540cc941b0fca) (q (ReplayFast.packedGroup 6 0x319a020c3e1002500ce4c48008801b00345ce895b17262dfc5e58067179d00c63e48811110500b6ad594d12b75004e015800d808201149c08b33002600340188b410f5a00cc5a287e30d1600b43f48b2f00f622dcaac8b34806700cc0064045801a00c45a082830f122d14019c71f0091004e022801f009e00cc006803116821ee4020881900262cd45a280b1165e1e5402a404f801a1c7c80d8032801b00cc0068b4507ca00c45a087e301fe02bc02a400d80a601440068b3d0fca013a028cb3700a22cfa029c03310221db2028c0331022011400f80410f7200c45a089890baa0ca459c84a30dad013e0188b4100821b5c0278b38808b1bc4019404180661bc400f80331022011459f80311682010459c8b1d0f5a00bc2ea8329166e50543748b3b1686015c59e8e9512a62d144828b2e809f03fc02d404580a203e45a4404187ca00ce0288b4880631bbc022401f800231bc018801f1732330a018c3e1168d00be0008032805700041bd401f8002481a007c0011b020f7c63d400d801a31f4030800f0c0e0112007c643102a00340c68031003e018400688b50ea2190c40a8bd31906529c0078e5b046200aa007c00f102a487400f400f803e018400688b50ea2190c40a8bd31906529c0078659005704bc015400f8b021e5c2b8800f00c2002400f8643102a00345e9841918fa175445a8731031a320c3e7832f294e4cd40178041024e23bc0e68cc9178e024c60640419e1a013c02089af19dd013e69586791a8d0106786804f00820a3c4d78e36809f26bc6ed4041870a379c45292c9156238f41d18e50805f303c6178bff185a30a45f6836b051e00ba00fc00d1906190c40a818d003e2f4c11894a7116a1d44030843b0057013c664400f801e00343e794a71906014c2a6802b008213e41084041801a003c45a87510c8620540c68bd31906529c00f82310da900ae007800d0f9e529c64180532a6e190c12680410c65003e0308009001a22d4034800f11b6056c3db857b0345003e03580010c862054006818d0f9e153401587970f4a156c007406b80d20004321904f00c2002400687cf1fc218cc0ad81db11d501a6006861118f900ae0308009001a22d43a88643102a06345e98c7d0f9e529c72d8231178e04bc560802a80c300343078c7c80830004475400d80820034307816e80830034034816e80574f240ab86071ad9003600094a70c860104015800d00d60034030802a80d708ac00481f50c8606e43ce862f1cb607ec21780d9008a07ec073825316590186a538745009f23bc022400d8056190c40a9599101a1e743a287471cb60184006402b8056190c027877b0de501a63088044809f190c40a804f04ae01c2027c22b294e190c034852706c6200429a804f085d01a6321806a809f238c523825880571bb4321881500d200ac319862f044e1e744058bc7009e06e41bf81db10ba1d4c308884080d3190c034806b91ce00da034c6ed0c86205429a80690ea601ac03680719f5a183c022406da94e190c00685271a76396a035c257049e040a034c643164600da033ce8b286e5532031c82f004d018612b804480bf0fdc1bd405d9c8a060202dc7ad24a625ac4438283120652da02cc51b0079012e0258b3080ab1ba45a14033931200ca029c469009f190c0dc83632b3101360ad8159009e495a025c3eb00020f7c5ab4049a94a2044004404798422caa022c00909ed010e37880088083183c3c9403f96ee2dbc2a18b7e807b02049b640258002009201bc001006700240694017a65a005a018c001026100be1748317161638ea016c7ad1dea1e244b184550506251c280402b9ff6073a014c857119e16cc29193dd2abd009e01d930125aa039489d4023845608b43bd401b81aa006a00ed45906aa006e061837c80330cb41bb4017859a3004473401581b24c32008c0cb017e0dd49b1837c801f4fe49e4400b9be2035407e837c80070b2c72a82cc8003002c0008b99001100060018001001e1bbc05b8a54801f29141f589f48017002c00786e5071a000c0059309019a032c06480bf004e540400487d31312383437583d10b820042005c003000226c41fb89f480070064001800b002a005c947804f053a00a4289400b802a000c0058bf50062231c025400b8002002c4c78015802a006600186e90011005600180090dde000c00a8008802f4e04001401580062e640008007001700bc65d83f71799001e1c687cd01824a3c0a0810d2701000e001800f121a002c0008a4d15a62a6a001c003001e05dc3ec800b00321cac3da86e50bfe022400380230d722884151803c800f17fc37686e502ee1cac35b84a522e600546ba400380061b9400c4003801e061400c800303de002c18686ef1a6a1bb47a1801b009a271c01f801d0056008c0198a1f006e02ec2a187d30856236402c80071d061fec00b930306fa565404b8fdd012240b200bc0230dde3d0c69a86ed007e271c39587b5005a011415184b70662014c44d8055002d00de00c800f0006002c39580a302a210ac0674033801600640158023003a1bbc7a1800f000634d4376803f138e0134023872b006e0a8c0218e5d079605cc0b880330176019c0224033806602b46888d17147e14fc02040438032002c0158003006e1abc1518023003a1bbc7a1800f1a6a1bb401f89c7009a011c00d872b0f6a) (ReplayFast.packedGroup 5 0x560098247001220443e4941500ba004c0d08f9910c62194011892f117a24ac00c866d050618dc68740058086007c2a085470a86004c0cd8195031e006c0029083213e40dc296803b087a005c4178831173641cc46788c906f203b423287c31e26240449f92950d861cd44c64005802600244089415000a24bc45e8019007201bc24d8014800b010c00f85410a8e004c00487b9124219b431b877b000a422c81e802301c242c41a0801720f201fc10f8d9b006a0f4c7f24005924219b44ab8547000a15042a1852d007610f44178831173623144648e230c7a03b42328f1312021d6c4a383410982366c4f289ed24ca27da00dc043003e15042a3801300123c2c40894150f724284865903f211a14b401d882f1062220400a89210cda18dc3bd80e121660d044c6907b002f04449c88201009900561cf892f117a0064141826524ae0a5c77b8016802316d40b285b31e2631ac63489010d121b02007c0090066010c00684b9096a12c440880010f92505402e8f0b0006001c2ea87b9001e18dc3bd88e70e62004400f8013002a19c4a6d818b1f5500569b889248023019400880e1002a006c7e5918b231242940cd802900c5006e16c8fab1fb60ee40c585b316e5003e00480330086003430484b9096a204400087c9282a01747858003000e17540078065003e004c416866b02462484492892f117a20ac00c828324ae005c00d94391dee327a00dcc61192a32340b2801b0eb1006600c8f13192a50ec649401ba14a1af486a4019994250ec64f401798ea50e463b400f801200cc021800d097212d4258881100021f24a0a805d1e16000c00385d50022003c00b87cb003d005e3dc80090e620b340708003002a337c00b801905b23eac7ed83b903161af45bd4019a3423f2c8c59189214a45ec072819b0a4a085c01e8833004d005e021832106ed003e01980070baa1d7c021801f0012000400188110f92505402e8033096a12e4008800b001e011c00acfb705b244ea007c0430012000400188110f92505402e8033096a12e400887b9001e00643f840119faa45fc85b82d90021003e00480330086003425c84b50962204400087c9282a0174785800324ae0e9c1d687a307220e4c0a7800f017a3f5485b8011831e004a007c0430012204400a801b003a004401882cd16aa0d5c05c400d8dde0022003c0090dde01040228009009e003c3f3804100662044a0a80070972005c0068049017a0a0c028400d801200cc021860910225054003804f001e1f9c020836506ee007416689530e620fdc006405187ee363c5de404f808203ec1fb8bd080930fdc5df404587ee488a020c0410002))) (q (ReplayFast.packedGroup 4 0x12e40078005002200540058013020a3e62009c0150cce004a00ac01505aa0b647d040159f3a0b8484d401381d6010c78591a1002e006400a90a1213e3e74854851705be066c402909725aa427400988330432084c84c401586ae03ac02180091e1646843e4881105b20b447d38faf1f36145c40280131f4621b400a8f9e803342ac16c8fb0802f03ac11e804300123c2c8d08811282a1cc44738017213e3e7416f819b212e4b54009882f10664264462805904923c9441090a2802f03ac11e82d905a20d347d28fa71f3610f435e8013056e20a47cf88d10c02237478f824910423ea200ac37704321bd418680208017010c0054013a8de3d941ed40118066001c000800d0012010c304800f000a2044a0a83f700220f7c5bc8b7f16f600fc5b985470a8215cc0098b4d2b562414016892d16fa1cc439a927f1d2a239c06b89c316e9004e004881112a500461ef8b70800b002440894150c12175400980050316062443a801107c2318a008c009287222f4490866d0c6e24e400840058baa002400188110f92010ca0a805d0c1212c425a8f0b0972468400980051f3a3e947d3801502464fec7978023002e18dc5e340178326175433689231216005c6358ca1192a163c93640179f5e048c2ea86bd0d7e3ec44028de30766318c630858f0b71) (q (ReplayFast.packedGroup 1 0xac1ef800307d60004002804b004a2e6468e40058002061402f4003801203e40048b9900121ba40048001000e00cc3e4881100060034a0a805d0962) (ReplayFast.packedGroup 0 0x2f0006000430a80368003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39971 : (runProg 6 (evenMask 217) (s39971,get4 s39971 0) p39971).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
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
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [57, 60] 1 0 (by decide))
  have Z5887 := (m.poolC false [10] [57, 60] 1 0 (by decide))
  have Z5891 := (m.poolC false [12] [57, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [57, 60] 1 0 (by decide))
  have Z5911 := (m.poolC false [23] [57, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [57] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 46] [60] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h46 h54 h64 h84 h94 h96 h100 h110 h116 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s39971 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3255 127),Z6938,(R u1 Z4 1)⟩,⟨Z679,Z4189,Z7847,Z679⟩,⟨(R Z1469 u30 30),Z4955,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2278,Z5713,Z2278,Z2278⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3489,Z7187,(R u7 (R u1 Z206 1) 7)⟩,⟨Z859,Z4413,Z859,Z859⟩,⟨(R u100 Z1754 100),(R Z5138 u84 84),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2503 u110 110),Z5887,(R Z2503 u110 110),(R Z2503 u110 110)⟩⟩,⟨⟨(R u71 Z370 71),Z3712,Z7332,(R u71 Z370 71)⟩,⟨Z1067,Z4687,Z1067,Z1067⟩,⟨Z1962,Z5296,Z1962,Z1962⟩,⟨(R Z2744 u54 54),Z6166,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨Z544,Z3874,Z7584,Z544⟩,⟨Z1235,Z4811,Z1235,Z1235⟩,⟨(R u121 Z2121 121),Z5424,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2940 57),Z6674,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3319,Z6985,(R u65 Z25 65)⟩,⟨(R u7 Z722 7),Z4246,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1579 u63 63),Z5039,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2319 u46 46),Z5759,(R Z2319 u46 46),(R Z2319 u46 46)⟩⟩,⟨⟨Z292,Z3534,Z7220,Z292⟩,⟨Z908,Z4559,Z908,Z908⟩,⟨Z1817,(R Z5160 u84 84),Z1817,Z1817⟩,⟨Z2556,Z6006,Z2556,Z2556⟩⟩,⟨⟨Z436,Z3759,Z7377,Z436⟩,⟨Z1103,Z4735,Z1103,Z1103⟩,⟨(R u7 Z1993 7),Z5330,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2807 126),Z6305,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z568,Z4008,Z7673,Z568⟩,⟨(R u28 Z1302 28),Z4864,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2183 u110 110),Z5470,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u121 Z2961 121),Z6753,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3380,Z7048,(R u1 Z44 1)⟩,⟨(R u32 Z770 32),Z4290,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u1 Z1672 1),(R Z5070 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2429,Z5789,Z2429,Z2429⟩⟩,⟨⟨(R u71 Z319 71),Z3616,Z7258,(R u71 Z319 71)⟩,⟨Z958,Z4590,Z958,Z958⟩,⟨Z1893,(R Z5188 u84 84),Z1893,Z1893⟩,⟨(R Z2634 u52 52),Z6055,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z476,Z3801,Z7437,Z476⟩,⟨(R u7 Z1135 7),(R Z4762 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2038,Z5377,Z2038,Z2038⟩,⟨Z2855,Z6378,Z2855,Z2855⟩⟩,⟨⟨Z599,Z4058,Z7727,Z599⟩,⟨Z1381,Z4885,Z1381,Z1381⟩,⟨Z2222,Z5495,Z2222,Z2222⟩,⟨(R u57 Z3022 57),Z6801,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3430,Z7151,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z810 u96 96),Z4340,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1732,(R Z5092 u84 84),Z1732,Z1732⟩,⟨Z2454,Z5826,Z2454,Z2454⟩⟩,⟨⟨(R u7 Z337 7),Z3670,Z7286,(R u7 Z337 7)⟩,⟨(R u28 Z987 28),Z4642,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1922,Z5220,Z1922,Z1922⟩,⟨(R u116 Z2693 116),Z6111,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z492,Z3832,Z7480,Z492⟩,⟨(R u71 Z1174 71),Z4791,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2070,Z5395,Z2070,Z2070⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6497,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z641,(R Z4130 u84 84),Z7811,Z641⟩,⟨(R u32 (R u28 Z1400 28) 32),(R Z4915 u84 84),(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2252,Z5557,Z2252,Z2252⟩,⟨(R Z3120 u92 92),Z6901,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 (R Z3259 u125 125) 127),Z6945,(R u1 Z12 1)⟩,⟨(R Z699 u94 94),Z4199,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1484,Z4972,Z1484,Z1484⟩,⟨(R u100 Z2282 100),Z5723,(R u100 Z2282 100),(R u100 Z2282 100)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3503,Z7193,(R u71 (R u65 Z232 65) 71)⟩,⟨Z877,Z4531,Z877,Z877⟩,⟨Z1758,(R Z5145 u84 84),Z1758,Z1758⟩,⟨(R u57 Z2509 57),Z5911,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u1 Z392 1),Z3718,Z7339,(R u1 Z392 1)⟩,⟨Z1074,Z4702,Z1074,Z1074⟩,⟨(R Z1971 u110 110),Z5310,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2757,Z6218,Z2757,Z2757⟩⟩,⟨⟨(R u28 Z549 28),Z3878,Z7607,(R u28 Z549 28)⟩,⟨(R u57 Z1248 57),Z4822,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2128 121),Z5455,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2944 57),Z6690,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3333,Z7021,(R u65 Z29 65)⟩,⟨(R u71 Z736 71),Z4256,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u127 Z1595 127),Z5045,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2334,Z5768,Z2334,Z2334⟩⟩,⟨⟨Z296,Z3568,Z7224,Z296⟩,⟨(R Z912 u84 84),Z4566,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z5166 u84 84),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R (R Z2582 u52 52) u54 54),Z6018,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩⟩,⟨⟨Z453,Z3763,Z7382,Z453⟩,⟨Z1112,Z4747,Z1112,Z1112⟩,⟨(R u71 Z2007 71),Z5336,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z2815 126),Z6331,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z577,Z4022,Z7698,Z577⟩,⟨(R (R Z1337 u92 92) u94 94),Z4870,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R Z2188 u110 110),Z5476,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z2965,Z6758,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3386,Z7077,(R u65 Z66 65)⟩,⟨Z780,Z4298,Z780,Z780⟩,⟨(R u65 Z1698 65),(R Z5077 u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u127 Z2433 127),Z5799,(R u127 Z2433 127),(R u127 Z2433 127)⟩⟩,⟨⟨(R u71 Z324 71),Z3633,Z7264,(R u71 Z324 71)⟩,⟨(R Z967 u84 84),Z4607,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1899,Z5199,Z1899,Z1899⟩,⟨(R u116 Z2642 116),Z6066,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z480,Z3808,Z7443,Z480⟩,⟨(R u7 Z1145 7),(R Z4766 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2052 u36 36),Z5382,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u127 Z2862 127),Z6390,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z609,Z4098,Z7775,Z609⟩,⟨Z1387,Z4890,Z1387,Z1387⟩,⟨Z2236,Z5504,Z2236,Z2236⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6812,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩⟩,⟨⟨⟨Z141,Z3443,Z7163,Z141⟩,⟨(R u1 Z819 1),Z4361,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1738 u36 36),(R Z5096 u84 84),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2472,Z5835,Z2472,Z2472⟩⟩,⟨⟨(R u7 Z342 7),Z3675,Z7294,(R u7 Z342 7)⟩,⟨Z1032,Z4655,Z1032,Z1032⟩,⟨Z1928,Z5269,Z1928,Z1928⟩,⟨(R u116 (R u100 Z2700 100) 116),Z6126,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩⟩,⟨⟨Z515,Z3840,Z7490,Z515⟩,⟨Z1195,Z4795,Z1195,Z1195⟩,⟨(R u100 Z2074 100),Z5400,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2914,Z6582,Z2914,Z2914⟩⟩,⟨⟨Z649,(R Z4152 u84 84),Z7822,Z649⟩,⟨(R u28 Z1404 28),Z4927,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2261,Z5564,Z2261,Z2261⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),Z6911,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u127 (R u126 Z3291 126) 127),Z6960,(R u1 Z17 1)⟩,⟨(R (R Z704 u94 94) u110 110),Z4222,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5010,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u100 Z2286 100),Z5741,(R u100 Z2286 100),(R u100 Z2286 100)⟩⟩,⟨⟨Z268,Z3519,Z7198,Z268⟩,⟨Z883,Z4540,Z883,Z883⟩,⟨(R Z1788 u36 36),(R Z5150 u84 84),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u121 Z2538 121),Z5970,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u65 Z418 65),Z3732,Z7346,(R u65 Z418 65)⟩,⟨Z1079,Z4714,Z1079,Z1079⟩,⟨(R Z1976 u110 110),Z5319,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R Z2766 u125 125),Z6247,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u28 Z556 28),Z3976,Z7639,(R u28 Z556 28)⟩,⟨(R u121 Z1270 121),Z4855,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2151,Z5460,Z2151,Z2151⟩,⟨(R u57 Z2948 57),Z6739,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3352,Z7030,(R u65 Z33 65)⟩,⟨(R u71 Z745 71),Z4274,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u32 (R u28 Z1611 28) 32),(R Z5057 u84 84),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5772,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩⟩,⟨⟨(R u7 Z305 7),Z3593,Z7240,(R u7 Z305 7)⟩,⟨(R Z916 u84 84),Z4575,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u116 (R u100 Z1858 100) 116),(R Z5172 u84 84),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨Z2593,Z6038,Z2593,Z2593⟩⟩,⟨⟨Z461,Z3778,Z7389,Z461⟩,⟨Z1121,(R Z4752 u84 84),Z1121,Z1121⟩,⟨(R u71 Z2016 71),Z5366,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2825,Z6347,Z2825,Z2825⟩⟩,⟨⟨Z585,Z4028,Z7711,Z585⟩,⟨(R u28 Z1342 28),Z4874,(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2198,Z5482,Z2198,Z2198⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6763,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3413,Z7112,(R u65 Z70 65)⟩,⟨Z795,Z4306,Z795,Z795⟩,⟨(R u65 Z1704 65),(R Z5081 u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2438,Z5812,Z2438,Z2438⟩⟩,⟨⟨(R u71 Z328 71),Z3644,Z7268,(R u71 Z328 71)⟩,⟨(R u28 Z972 28),Z4623,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1905,Z5204,Z1905,Z1905⟩,⟨(R u116 Z2646 116),Z6079,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z484,Z3824,Z7462,Z484⟩,⟨(R u71 Z1158 71),Z4775,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2058,Z5386,Z2058,Z2058⟩,⟨(R u127 Z2869 127),Z6429,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z626,Z4107,Z7783,Z626⟩,⟨(R Z1391 u92 92),Z4898,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2240,Z5540,Z2240,Z2240⟩,⟨(R u127 (R u121 Z3056 121) 127),Z6818,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3451,Z7173,(R Z165 u36 36)⟩,⟨(R u65 Z843 65),Z4383,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1743,(R Z5100 u84 84),Z1743,Z1743⟩,⟨(R (R Z2480 u46 46) u64 64),Z5848,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),Z3690,Z7302,(R u71 Z362 71)⟩,⟨Z1051,Z4666,Z1051,Z1051⟩,⟨(R (R Z1948 u46 46) u54 54),Z5277,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u116 (R u100 Z2709 100) 116),Z6138,(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩⟩,⟨⟨Z522,Z3859,Z7508,Z522⟩,⟨Z1212,Z4803,Z1212,Z1212⟩,⟨Z2083,Z5405,Z2083,Z2083⟩,⟨(R u116 Z2923 116),Z6610,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z653,(R Z4166 u84 84),Z7829,Z653⟩,⟨(R u28 Z1408 28),Z4941,(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R u100 Z2270 100),Z5572,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),Z6920,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u126 Z3302 126),Z6976,(R u65 Z21 65)⟩,⟨(R u7 Z713 7),Z4231,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1553,Z5019,Z1553,Z1553⟩,⟨Z2295,Z5754,Z2295,Z2295⟩⟩,⟨⟨Z288,Z3528,Z7215,Z288⟩,⟨Z895,Z4548,Z895,Z895⟩,⟨(R u100 Z1794 100),(R Z5154 u84 84),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u121 Z2547 121),Z5987,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u65 Z427 65),Z3738,Z7366,(R u65 Z427 65)⟩,⟨(R Z1099 u54 54),Z4723,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u7 Z1986 7),Z5323,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2771 u125 125),Z6274,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u28 Z562 28),Z3986,Z7666,(R u28 Z562 28)⟩,⟨(R u121 Z1277 121),Z4860,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2162 u46 46),Z5466,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2953 121),Z6749,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3359,Z7042,(R u1 Z38 1)⟩,⟨(R u71 Z751 71),Z4282,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5063 u84 84),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2402,Z5781,Z2402,Z2402⟩⟩,⟨⟨(R u7 Z315 7),Z3611,Z7244,(R u7 Z315 7)⟩,⟨Z940,Z4580,Z940,Z940⟩,⟨(R u116 (R u100 Z1864 100) 116),(R Z5178 u84 84),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨Z2611,Z6043,Z2611,Z2611⟩⟩,⟨⟨Z469,Z3784,Z7417,Z469⟩,⟨(R Z1127 u94 94),(R Z4758 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2022 71),Z5373,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2850 u63 63),Z6359,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R Z595 u92 92),Z4039,Z7717,(R Z595 u92 92)⟩,⟨(R u28 Z1349 28),Z4880,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2212,Z5488,Z2212,Z2212⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6789,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3424,Z7140,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z805 u96 96),Z4328,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1718,(R Z5085 u84 84),Z1718,Z1718⟩,⟨(R u127 Z2443 127),Z5821,(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨(R u71 Z332 71),Z3651,Z7278,(R u71 Z332 71)⟩,⟨(R u28 Z978 28),Z4634,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1914,Z5214,Z1914,Z1914⟩,⟨Z2652,Z6098,Z2652,Z2652⟩⟩,⟨⟨Z488,Z3828,Z7473,Z488⟩,⟨(R u71 Z1167 71),Z4785,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2064,Z5391,Z2064,Z2064⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6470,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z632,(R Z4123 u84 84),Z7802,Z632⟩,⟨(R u28 Z1396 28),(R Z4905 u84 84),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2245,Z5547,Z2245,Z2245⟩,⟨(R u121 Z3060 121),Z6838,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3456,Z7180,(R Z188 u84 84)⟩,⟨(R u65 Z851 65),Z4403,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1750 100),(R Z5107 u84 84),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2498,Z5860,Z2498,Z2498⟩⟩,⟨⟨(R u71 Z366 71),Z3696,Z7308,(R u71 Z366 71)⟩,⟨Z1058,Z4679,Z1058,Z1058⟩,⟨Z1954,Z5288,Z1954,Z1954⟩,⟨Z2735,Z6151,Z2735,Z2735⟩⟩,⟨⟨Z535,Z3863,Z7567,Z535⟩,⟨(R Z1231 u84 84),Z4807,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u121 Z2112 121),Z5412,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2936 57),Z6654,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4176 u84 84),Z7836,(R (R Z675 u30 30) u46 46)⟩,⟨(R u32 (R u28 Z1412 28) 32),Z4947,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨Z2274,Z5581,Z2274,Z2274⟩,⟨(R u127 Z3245 127),Z6928,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3256 127),Z6940,(R u1 Z5 1)⟩,⟨Z680,Z4191,Z7850,Z680⟩,⟨(R Z1470 u30 30),Z4959,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u100 Z2279 100),Z5714,(R u100 Z2279 100),(R u100 Z2279 100)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3493,Z7189,(R u7 (R u1 Z207 1) 7)⟩,⟨Z864,Z4414,Z864,Z864⟩,⟨Z1755,(R Z5140 u84 84),Z1755,Z1755⟩,⟨(R Z2504 u110 110),Z5891,(R Z2504 u110 110),(R Z2504 u110 110)⟩⟩,⟨⟨Z386,Z3713,Z7336,Z386⟩,⟨Z1070,Z4688,Z1070,Z1070⟩,⟨Z1963,Z5301,Z1963,Z1963⟩,⟨Z2748,Z6174,Z2748,Z2748⟩⟩,⟨⟨Z545,Z3875,Z7587,Z545⟩,⟨(R u57 Z1239 57),Z4816,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2123 121),Z5425,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2941 57),Z6675,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3321,Z6986,(R u65 Z26 65)⟩,⟨(R u7 Z723 7),Z4247,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1591,Z5040,Z1591,Z1591⟩,⟨(R Z2320 u46 46),Z5762,(R Z2320 u46 46),(R Z2320 u46 46)⟩⟩,⟨⟨Z293,Z3559,Z7221,Z293⟩,⟨Z909,Z4562,Z909,Z909⟩,⟨(R u100 Z1845 100),(R Z5162 u84 84),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2560,Z6010,Z2560,Z2560⟩⟩,⟨⟨Z440,Z3760,Z7378,Z440⟩,⟨Z1105,Z4736,Z1105,Z1105⟩,⟨(R u7 Z1995 7),Z5332,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2809 126),Z6307,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z573,Z4014,Z7678,Z573⟩,⟨(R Z1313 u30 30),Z4865,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R Z2185 u110 110),Z5471,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u121 Z2962 121),Z6755,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3382,Z7064,(R u65 Z62 65)⟩,⟨Z771,Z4291,Z771,Z771⟩,⟨(R u65 Z1692 65),(R Z5071 u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u127 Z2430 127),Z5794,(R u127 Z2430 127),(R u127 Z2430 127)⟩⟩,⟨⟨(R u71 Z320 71),Z3619,Z7260,(R u71 Z320 71)⟩,⟨Z961,Z4594,Z961,Z961⟩,⟨Z1894,(R Z5190 u84 84),Z1894,Z1894⟩,⟨(R Z2635 u52 52),Z6057,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z477,Z3803,Z7439,Z477⟩,⟨(R u7 Z1139 7),(R Z4763 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2044,Z5378,Z2044,Z2044⟩,⟨(R u127 Z2856 127),Z6379,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z602,Z4064,Z7729,Z602⟩,⟨Z1384,Z4886,Z1384,Z1384⟩,⟨Z2226,Z5497,Z2226,Z2226⟩,⟨(R u57 Z3032 57),Z6802,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3433,Z7153,(R u71 (R u65 Z125 65) 71)⟩,⟨Z811,Z4342,Z811,Z811⟩,⟨(R Z1734 u36 36),(R Z5093 u84 84),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2459,Z5830,Z2459,Z2459⟩⟩,⟨⟨(R u7 Z338 7),Z3671,Z7287,(R u7 Z338 7)⟩,⟨(R Z993 u52 52),Z4644,(R Z993 u52 52),(R Z993 u52 52)⟩,⟨Z1923,Z5233,Z1923,Z1923⟩,⟨(R u116 Z2694 116),Z6114,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z493,Z3833,Z7482,Z493⟩,⟨(R u71 Z1175 71),Z4792,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2071,Z5397,Z2071,Z2071⟩,⟨(R u116 Z2905 116),Z6515,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z644,(R Z4132 u84 84),Z7814,Z644⟩,⟨(R u32 (R u28 Z1401 28) 32),(R Z4918 u84 84),(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨Z2254,Z5560,Z2254,Z2254⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6902,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u127 (R Z3260 u125 125) 127),Z6953,(R u1 Z14 1)⟩,⟨(R (R Z701 u94 94) u110 110),Z4211,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1485,Z4973,Z1485,Z1485⟩,⟨(R u100 Z2283 100),Z5727,(R u100 Z2283 100),(R u100 Z2283 100)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3505,Z7194,(R u71 (R u65 Z233 65) 71)⟩,⟨Z879,Z4532,Z879,Z879⟩,⟨Z1763,(R Z5146 u84 84),Z1763,Z1763⟩,⟨(R u57 Z2512 57),Z5958,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u1 Z395 1),Z3719,Z7340,(R u1 Z395 1)⟩,⟨Z1075,Z4703,Z1075,Z1075⟩,⟨(R Z1972 u110 110),Z5316,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2758,Z6234,Z2758,Z2758⟩⟩,⟨⟨(R u28 Z552 28),Z3879,Z7613,(R u28 Z552 28)⟩,⟨Z1256,Z4850,Z1256,Z1256⟩,⟨Z2131,Z5456,Z2131,Z2131⟩,⟨(R u57 Z2945 57),Z6698,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3335,Z7023,(R u65 Z30 65)⟩,⟨(R u71 Z739 71),Z4258,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u127 Z1597 127),Z5049,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2336,Z5769,Z2336,Z2336⟩⟩,⟨⟨Z297,Z3569,Z7226,Z297⟩,⟨(R Z913 u84 84),Z4568,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z5168 u84 84),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R Z2585 u54 54),Z6026,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨Z456,Z3764,Z7383,Z456⟩,⟨Z1114,Z4748,Z1114,Z1114⟩,⟨(R u71 Z2010 71),Z5338,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z2816 126),Z6334,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z579,Z4023,Z7700,Z579⟩,⟨(R Z1339 u94 94),Z4871,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2189,Z5477,Z2189,Z2189⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6759,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3388,Z7078,(R u65 Z67 65)⟩,⟨Z785,Z4299,Z785,Z785⟩,⟨(R u65 Z1700 65),(R Z5078 u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2434,Z5800,Z2434,Z2434⟩⟩,⟨⟨(R u71 Z325 71),Z3635,Z7265,(R u71 Z325 71)⟩,⟨(R Z968 u84 84),Z4610,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1900,Z5200,Z1900,Z1900⟩,⟨(R u116 Z2643 116),Z6070,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z481,Z3809,Z7456,Z481⟩,⟨(R u7 Z1146 7),Z4768,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2053 u36 36),Z5383,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u127 Z2865 127),Z6398,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z620,Z4100,Z7777,Z620⟩,⟨(R Z1388 u92 92),Z4891,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2237,Z5506,Z2237,Z2237⟩,⟨(R u121 Z3047 121),Z6813,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩,⟨⟨⟨Z162,Z3445,Z7166,Z162⟩,⟨(R u1 Z821 1),Z4362,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u100 Z1739 100),(R Z5097 u84 84),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R (R Z2475 u46 46) u64 64),Z5841,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),Z3677,Z7296,(R u7 Z343 7)⟩,⟨Z1044,Z4658,Z1044,Z1044⟩,⟨Z1931,Z5270,Z1931,Z1931⟩,⟨(R u116 Z2703 116),Z6127,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨Z517,Z3841,Z7496,Z517⟩,⟨(R u32 Z1197 32),Z4796,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u100 Z2075 100),Z5401,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u116 Z2916 116),Z6586,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z650,(R Z4156 u84 84),Z7823,Z650⟩,⟨(R u32 (R u28 Z1405 28) 32),Z4931,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R Z2266 u36 36),Z5566,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨(R u126 Z3200 126),Z6912,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 (R u126 Z3292 126) 127),Z6965,(R u1 Z18 1)⟩,⟨Z705,Z4223,Z705,Z705⟩,⟨(R (R Z1496 u94 94) u125 125),Z5015,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2287,Z5745,Z2287,Z2287⟩⟩,⟨⟨Z269,Z3521,Z7199,Z269⟩,⟨Z885,Z4543,Z885,Z885⟩,⟨(R Z1789 u36 36),(R Z5151 u84 84),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u121 Z2541 121),Z5974,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u65 Z421 65),Z3733,Z7347,(R u65 Z421 65)⟩,⟨Z1082,Z4715,Z1082,Z1082⟩,⟨Z1977,Z5320,Z1977,Z1977⟩,⟨(R Z2767 u125 125),Z6257,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u28 Z558 28),(R Z3978 u84 84),Z7656,(R u28 Z558 28)⟩,⟨(R u121 Z1271 121),Z4856,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2157 u46 46),Z5462,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2949 121),Z6743,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3353,Z7033,(R u65 Z34 65)⟩,⟨(R u71 Z746 71),Z4275,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u32 (R u28 Z1612 28) 32),(R Z5058 u84 84),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5774,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩⟩,⟨⟨(R u7 Z306 7),Z3594,Z7241,(R u7 Z306 7)⟩,⟨Z917,Z4576,Z917,Z917⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z5174 u84 84),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨Z2596,Z6039,Z2596,Z2596⟩⟩,⟨⟨Z462,Z3780,Z7391,Z462⟩,⟨(R Z1123 u94 94),(R Z4753 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2018 71),Z5367,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2826,Z6350,Z2826,Z2826⟩⟩,⟨⟨Z587,Z4031,Z7713,Z587⟩,⟨(R u28 Z1346 28),Z4876,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2207,Z5484,Z2207,Z2207⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6764,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3415,Z7119,(R u65 Z71 65)⟩,⟨Z797,Z4307,Z797,Z797⟩,⟨Z1706,(R Z5082 u84 84),Z1706,Z1706⟩,⟨(R u127 Z2439 127),Z5814,(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨(R u71 Z329 71),Z3645,Z7272,(R u71 Z329 71)⟩,⟨Z973,Z4627,Z973,Z973⟩,⟨Z1908,Z5206,Z1908,Z1908⟩,⟨(R u116 Z2647 116),Z6082,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z485,Z3825,Z7463,Z485⟩,⟨(R u71 Z1161 71),Z4777,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2059,Z5387,Z2059,Z2059⟩,⟨Z2874,Z6434,Z2874,Z2874⟩⟩,⟨⟨Z628,Z4111,Z7790,Z628⟩,⟨(R Z1392 u92 92),Z4899,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2241,Z5543,Z2241,Z2241⟩,⟨(R u127 (R u121 Z3057 121) 127),Z6833,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3452,Z7175,(R Z166 u36 36)⟩,⟨(R u65 Z845 65),Z4392,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1744,(R Z5104 u84 84),Z1744,Z1744⟩,⟨Z2487,Z5850,Z2487,Z2487⟩⟩,⟨⟨(R u71 Z363 71),Z3691,Z7303,(R u71 Z363 71)⟩,⟨Z1053,Z4667,Z1053,Z1053⟩,⟨(R (R Z1949 u46 46) u54 54),Z5278,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6142,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩⟩,⟨⟨Z525,Z3860,Z7509,Z525⟩,⟨Z1224,Z4804,Z1224,Z1224⟩,⟨(R u57 Z2086 57),Z5406,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2928,Z6614,Z2928,Z2928⟩⟩,⟨⟨Z654,(R Z4167 u84 84),Z7831,Z654⟩,⟨(R u28 Z1409 28),Z4942,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2271,Z5574,Z2271,Z2271⟩,⟨(R u127 Z3242 127),Z6925,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u126 Z3304 126),Z6977,(R u65 Z22 65)⟩,⟨(R u7 Z716 7),Z4235,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u32 Z1554 32),Z5027,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2310,Z5755,Z2310,Z2310⟩⟩,⟨⟨Z289,Z3530,Z7216,Z289⟩,⟨Z897,Z4554,Z897,Z897⟩,⟨(R u100 Z1796 100),(R Z5155 u84 84),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u121 Z2548 121),Z5994,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u65 Z428 65),Z3739,Z7370,(R u65 Z428 65)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4724,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1987 7),Z5324,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2800 126),Z6278,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u28 Z563 28),Z3987,Z7668,(R u28 Z563 28)⟩,⟨(R u121 Z1279 121),Z4861,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2166,Z5467,Z2166,Z2166⟩,⟨(R u121 Z2955 121),Z6750,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3372,Z7044,(R u1 Z39 1)⟩,⟨Z754,Z4283,Z754,Z754⟩,⟨Z1659,(R Z5064 u84 84),Z1659,Z1659⟩,⟨Z2405,Z5783,Z2405,Z2405⟩⟩,⟨⟨(R u7 Z316 7),Z3613,Z7245,(R u7 Z316 7)⟩,⟨Z942,Z4582,Z942,Z942⟩,⟨(R u100 Z1866 100),(R Z5181 u84 84),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2613,Z6046,Z2613,Z2613⟩⟩,⟨⟨Z470,Z3786,Z7418,Z470⟩,⟨(R Z1128 u94 94),(R Z4759 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2023 71),Z5374,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2852,Z6366,Z2852,Z2852⟩⟩,⟨⟨(R Z596 u92 92),Z4042,Z7719,(R Z596 u92 92)⟩,⟨(R u28 Z1351 28),Z4881,(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨Z2216,Z5490,Z2216,Z2216⟩,⟨Z3018,Z6793,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3425,Z7141,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z807 u96 96),Z4330,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1720,(R Z5086 u84 84),Z1720,Z1720⟩,⟨(R u127 Z2444 127),Z5823,(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨(R u71 Z333 71),Z3661,Z7279,(R u71 Z333 71)⟩,⟨(R u28 Z981 28),Z4635,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1919,Z5215,Z1919,Z1919⟩,⟨Z2657,Z6102,Z2657,Z2657⟩⟩,⟨⟨Z489,Z3829,Z7474,Z489⟩,⟨(R u71 Z1169 71),Z4788,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u100 Z2067 100),Z5392,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6471,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z635,(R Z4126 u84 84),Z7804,Z635⟩,⟨(R u28 Z1397 28),(R Z4906 u84 84),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2246,Z5549,Z2246,Z2246⟩,⟨Z3071,Z6864,Z3071,Z3071⟩⟩⟩,⟨⟨⟨Z194,Z3458,Z7181,Z194⟩,⟨(R u65 Z853 65),Z4407,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1751 100),(R Z5108 u84 84),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2500,Z5864,Z2500,Z2500⟩⟩,⟨⟨(R u71 Z367 71),Z3707,Z7314,(R u71 Z367 71)⟩,⟨Z1060,Z4680,Z1060,Z1060⟩,⟨Z1956,Z5290,Z1956,Z1956⟩,⟨(R Z2740 u54 54),Z6154,(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨Z540,Z3866,Z7573,Z540⟩,⟨(R Z1232 u96 96),Z4808,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u121 Z2115 121),Z5413,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2937 57),Z6658,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4179 u84 84),Z7839,(R (R Z676 u30 30) u46 46)⟩,⟨(R u32 (R u28 Z1413 28) 32),Z4948,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨Z2275,Z5582,Z2275,Z2275⟩,⟨(R u127 Z3246 127),Z6929,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 Z3257 127),Z6941,(R u1 Z6 1)⟩,⟨Z683,Z4195,Z683,Z683⟩,⟨(R Z1471 u30 30),Z4962,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2280,Z5715,Z2280,Z2280⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3495,Z7190,(R u71 (R u65 Z221 65) 71)⟩,⟨Z868,Z4416,Z868,Z868⟩,⟨Z1756,(R Z5141 u84 84),Z1756,Z1756⟩,⟨(R Z2506 u110 110),Z5899,(R Z2506 u110 110),(R Z2506 u110 110)⟩⟩,⟨⟨Z387,Z3715,Z7337,Z387⟩,⟨Z1072,Z4695,Z1072,Z1072⟩,⟨Z1966,Z5305,Z1966,Z1966⟩,⟨Z2749,Z6178,Z2749,Z2749⟩⟩,⟨⟨Z546,Z3876,Z7599,Z546⟩,⟨(R u57 Z1242 57),Z4818,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2125 121),Z5429,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2942 57),Z6678,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3323,Z6988,(R u65 Z27 65)⟩,⟨(R u7 Z725 7),Z4248,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u127 Z1592 127),Z5042,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2321,Z5764,Z2321,Z2321⟩⟩,⟨⟨Z294,Z3563,Z7222,Z294⟩,⟨Z910,Z4563,Z910,Z910⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z5163 u84 84),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨Z2570,Z6014,Z2570,Z2570⟩⟩,⟨⟨Z450,Z3761,Z7379,Z450⟩,⟨Z1108,Z4745,Z1108,Z1108⟩,⟨(R u7 Z1996 7),Z5333,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2812 126),Z6318,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z574,Z4018,Z7684,Z574⟩,⟨Z1322,Z4866,Z1322,Z1322⟩,⟨Z2186,Z5474,Z2186,Z2186⟩,⟨(R u121 Z2963 121),Z6756,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3384,Z7071,(R u65 Z63 65)⟩,⟨(R u32 Z774 32),Z4292,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u65 Z1694 65),(R Z5073 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2431,Z5796,Z2431,Z2431⟩⟩,⟨⟨(R u71 Z321 71),Z3620,Z7261,(R u71 Z321 71)⟩,⟨(R Z964 u84 84),Z4596,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1897,Z5193,Z1897,Z1897⟩,⟨(R Z2637 u52 52),Z6059,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z478,Z3805,Z7440,Z478⟩,⟨(R u7 Z1141 7),(R Z4764 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2046,Z5379,Z2046,Z2046⟩,⟨(R u127 Z2859 127),Z6382,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z605,Z4086,Z7771,Z605⟩,⟨Z1385,Z4887,Z1385,Z1385⟩,⟨Z2228,Z5501,Z2228,Z2228⟩,⟨(R u57 Z3033 57),Z6806,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3439,Z7157,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u1 Z814 1),Z4344,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1735 u36 36),(R Z5094 u84 84),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2461,Z5832,Z2461,Z2461⟩⟩,⟨⟨(R u7 Z339 7),Z3672,Z7289,(R u7 Z339 7)⟩,⟨Z1023,Z4651,Z1023,Z1023⟩,⟨Z1924,Z5266,Z1924,Z1924⟩,⟨(R u116 (R u100 Z2695 100) 116),Z6118,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩⟩,⟨⟨Z503,Z3835,Z7485,Z503⟩,⟨Z1182,Z4793,Z1182,Z1182⟩,⟨Z2072,Z5398,Z2072,Z2072⟩,⟨Z2907,Z6518,Z2907,Z2907⟩⟩,⟨⟨Z646,(R Z4147 u84 84),Z7818,Z646⟩,⟨(R u28 Z1402 28),(R Z4919 u84 84),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2255,Z5561,Z2255,Z2255⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6909,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u127 (R Z3261 u125 125) 127),Z6955,(R u1 Z15 1)⟩,⟨(R (R Z702 u94 94) u110 110),Z4215,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1487,Z4975,Z1487,Z1487⟩,⟨Z2284,Z5730,Z2284,Z2284⟩⟩,⟨⟨Z247,Z3509,Z7195,Z247⟩,⟨Z880,Z4535,Z880,Z880⟩,⟨Z1765,(R Z5148 u84 84),Z1765,Z1765⟩,⟨(R u57 Z2518 57),Z5962,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u1 Z398 1),Z3722,Z7342,(R u1 Z398 1)⟩,⟨Z1076,Z4711,Z1076,Z1076⟩,⟨(R Z1974 u110 110),Z5317,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2761,Z6238,Z2761,Z2761⟩⟩,⟨⟨Z553,Z3881,Z7635,Z553⟩,⟨(R u121 Z1265 121),Z4851,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2136,Z5457,Z2136,Z2136⟩,⟨(R u57 Z2946 57),Z6731,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3341,Z7027,(R u65 Z31 65)⟩,⟨(R u71 Z740 71),Z4260,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u127 Z1598 127),Z5052,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2339,Z5770,Z2339,Z2339⟩⟩,⟨⟨Z298,Z3570,Z7227,Z298⟩,⟨(R Z914 u84 84),Z4571,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u116 (R u100 Z1856 100) 116),(R Z5169 u84 84),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R (R Z2586 u52 52) u54 54),Z6030,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩⟩,⟨⟨Z459,Z3775,Z7387,Z459⟩,⟨Z1115,Z4749,Z1115,Z1115⟩,⟨(R u71 Z2012 71),Z5363,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z2818 126),Z6335,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z581,Z4026,Z7704,Z581⟩,⟨(R (R Z1340 u92 92) u94 94),Z4872,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2194,Z5479,Z2194,Z2194⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6760,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3390,Z7079,(R u65 Z68 65)⟩,⟨Z788,Z4303,Z788,Z788⟩,⟨(R u65 Z1701 65),(R Z5079 u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u127 Z2435 127),Z5805,(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨(R u71 Z326 71),Z3637,Z7266,(R u71 Z326 71)⟩,⟨Z969,Z4614,Z969,Z969⟩,⟨Z1902,Z5201,Z1902,Z1902⟩,⟨(R u116 Z2644 116),Z6074,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z482,Z3818,Z7457,Z482⟩,⟨(R u7 Z1148 7),Z4769,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2055 u36 36),Z5384,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u127 Z2866 127),Z6405,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z621,Z4103,Z7778,Z621⟩,⟨(R Z1389 u92 92),Z4892,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2238,Z5532,Z2238,Z2238⟩,⟨(R u121 Z3048 121),Z6814,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3447,Z7167,(R Z163 u36 36)⟩,⟨(R u1 Z823 1),Z4363,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1740 100),(R Z5098 u84 84),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R Z2477 u46 46) u64 64),Z5845,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),Z3679,Z7298,(R u7 Z344 7)⟩,⟨Z1046,Z4659,Z1046,Z1046⟩,⟨Z1937,Z5273,Z1937,Z1937⟩,⟨(R u116 (R u100 Z2704 100) 116),Z6133,(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩⟩,⟨⟨Z518,Z3854,Z7497,Z518⟩,⟨(R u32 Z1200 32),Z4797,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2076,Z5403,Z2076,Z2076⟩,⟨(R u116 Z2917 116),Z6587,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z651,(R Z4159 u84 84),Z7824,Z651⟩,⟨(R u32 (R u28 Z1406 28) 32),Z4935,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨(R Z2268 u36 36),Z5568,(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨(R u126 Z3201 126),Z6913,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 (R u126 Z3293 126) 127),Z6971,(R u65 Z19 65)⟩,⟨(R u7 Z707 7),Z4226,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5016,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u100 Z2288 100),Z5748,(R u100 Z2288 100),(R u100 Z2288 100)⟩⟩,⟨⟨Z270,Z3525,Z7201,Z270⟩,⟨Z887,Z4544,Z887,Z887⟩,⟨(R Z1790 u36 36),(R Z5152 u84 84),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u121 Z2542 121),Z5978,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u65 Z422 65),Z3735,Z7348,(R u65 Z422 65)⟩,⟨Z1088,Z4716,Z1088,Z1088⟩,⟨(R u7 Z1981 7),Z5321,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2769 u125 125),Z6269,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u28 Z560 28),Z3983,Z7660,(R u28 Z560 28)⟩,⟨(R u121 Z1274 121),Z4857,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2159 u46 46),Z5464,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2951 121),Z6744,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3355,Z7038,(R u1 Z36 1)⟩,⟨(R u71 Z748 71),Z4278,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u32 Z1614 32),(R Z5059 u84 84),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R (R Z2346 u110 110) u125 125),Z5776,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩⟩,⟨⟨(R u7 Z310 7),Z3595,Z7242,(R u7 Z310 7)⟩,⟨Z926,Z4578,Z926,Z926⟩,⟨(R u116 (R u100 Z1861 100) 116),(R Z5175 u84 84),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R u116 Z2599 116),Z6041,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨Z464,Z3782,Z7392,Z464⟩,⟨(R Z1124 u94 94),(R Z4754 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2019 71),Z5369,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2832,Z6354,Z2832,Z2832⟩⟩,⟨⟨(R Z593 u92 92),Z4035,Z7714,(R Z593 u92 92)⟩,⟨(R u28 Z1347 28),Z4877,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2208,Z5485,Z2208,Z2208⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6767,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩⟩,⟨⟨⟨Z87,Z3417,Z7120,Z87⟩,⟨Z799,Z4308,Z799,Z799⟩,⟨Z1712,(R Z5083 u84 84),Z1712,Z1712⟩,⟨Z2440,Z5819,Z2440,Z2440⟩⟩,⟨⟨(R u71 Z330 71),Z3647,Z7273,(R u71 Z330 71)⟩,⟨(R u28 Z975 28),Z4628,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1909,Z5208,Z1909,Z1909⟩,⟨(R u116 Z2648 116),Z6086,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨Z486,Z3826,Z7467,Z486⟩,⟨(R u71 Z1163 71),Z4782,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u100 Z2061 100),Z5388,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2878,Z6435,Z2878,Z2878⟩⟩,⟨⟨Z629,Z4114,Z7793,Z629⟩,⟨Z1393,Z4901,Z1393,Z1393⟩,⟨Z2242,Z5544,Z2242,Z2242⟩,⟨(R u121 Z3058 121),Z6834,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3454,Z7177,(R u100 Z182 100)⟩,⟨(R u65 Z847 65),Z4399,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1746,(R Z5105 u84 84),Z1746,Z1746⟩,⟨Z2489,Z5855,Z2489,Z2489⟩⟩,⟨⟨(R u71 Z364 71),Z3692,Z7304,(R u71 Z364 71)⟩,⟨Z1054,Z4668,Z1054,Z1054⟩,⟨Z1951,Z5283,Z1951,Z1951⟩,⟨Z2719,Z6146,Z2719,Z2719⟩⟩,⟨⟨Z526,Z3861,Z7516,Z526⟩,⟨(R (R Z1229 u84 84) u96 96),Z4805,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u57 Z2089 57),Z5408,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2933 57),Z6626,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z657,(R Z4168 u84 84),Z7833,Z657⟩,⟨(R u28 Z1410 28),Z4945,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2272,Z5575,Z2272,Z2272⟩,⟨(R u127 Z3243 127),Z6926,(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3317,Z6978,(R u65 Z23 65)⟩,⟨(R u7 Z719 7),Z4239,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u32 Z1555 32),Z5034,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R Z2316 u46 46),Z5757,(R Z2316 u46 46),(R Z2316 u46 46)⟩⟩,⟨⟨Z290,Z3531,Z7218,Z290⟩,⟨Z899,Z4556,Z899,Z899⟩,⟨(R u100 Z1797 100),(R Z5158 u84 84),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u121 Z2550 121),Z5998,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u65 Z430 65),Z3741,Z7372,(R u65 Z430 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4733 u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),Z5325,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2803 126),Z6294,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u28 Z565 28),Z3990,Z7669,(R u28 Z565 28)⟩,⟨(R u121 Z1280 121),Z4862,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2171,Z5468,Z2171,Z2171⟩,⟨(R u121 Z2956 121),Z6751,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3373,Z7045,(R u1 Z42 1)⟩,⟨Z758,Z4286,Z758,Z758⟩,⟨(R u1 Z1663 1),(R Z5065 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2408,Z5784,Z2408,Z2408⟩⟩,⟨⟨(R u7 Z317 7),Z3614,Z7247,(R u7 Z317 7)⟩,⟨Z943,Z4583,Z943,Z943⟩,⟨Z1871,(R Z5185 u84 84),Z1871,Z1871⟩,⟨Z2632,Z6050,Z2632,Z2632⟩⟩,⟨⟨Z472,Z3787,Z7419,Z472⟩,⟨Z1129,(R Z4760 u84 84),Z1129,Z1129⟩,⟨Z2024,Z5375,Z2024,Z2024⟩,⟨(R u127 Z2853 127),Z6370,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R Z597 u92 92),Z4044,Z7723,(R Z597 u92 92)⟩,⟨Z1378,Z4883,Z1378,Z1378⟩,⟨Z2219,Z5492,Z2219,Z2219⟩,⟨(R u57 Z3020 57),Z6795,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3427,Z7144,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z808 u96 96),Z4332,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1729,(R Z5088 u84 84),Z1729,Z1729⟩,⟨(R u127 Z2446 127),Z5824,(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨(R u7 Z335 7),Z3663,Z7283,(R u7 Z335 7)⟩,⟨Z982,Z4638,Z982,Z982⟩,⟨Z1920,Z5216,Z1920,Z1920⟩,⟨Z2658,Z6106,Z2658,Z2658⟩⟩,⟨⟨Z490,Z3830,Z7478,Z490⟩,⟨(R u71 Z1171 71),Z4789,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u100 Z2068 100),Z5393,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6474,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z637,(R Z4127 u84 84),Z7808,Z637⟩,⟨(R u28 Z1398 28),(R Z4910 u84 84),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2248,Z5552,Z2248,Z2248⟩,⟨(R (R Z3092 u52 52) u64 64),Z6874,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3471,Z7183,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z854 65),Z4408,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1752 100),(R Z5111 u84 84),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2501 u110 110),Z5869,(R Z2501 u110 110),(R Z2501 u110 110)⟩⟩,⟨⟨(R u71 Z368 71),Z3708,Z7321,(R u71 Z368 71)⟩,⟨Z1062,Z4683,Z1062,Z1062⟩,⟨Z1957,Z5292,Z1957,Z1957⟩,⟨(R Z2741 u54 54),Z6158,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨Z541,Z3868,Z7582,Z541⟩,⟨(R (R Z1233 u84 84) u96 96),Z4809,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u121 Z2117 121),Z5415,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2938 57),Z6662,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4182 u84 84),Z7843,(R (R Z677 u30 30) u46 46)⟩,⟨Z1447,Z4949,Z1447,Z1447⟩,⟨(R u100 Z2276 100),Z5584,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u127 Z3247 127),Z6931,(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u127 (R Z3258 u125 125) 127),Z6942,(R u1 Z7 1)⟩,⟨Z689,Z4196,Z689,Z689⟩,⟨(R Z1472 u30 30),Z4964,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2281,Z5718,Z2281,Z2281⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3498,Z7191,(R u71 (R u65 Z231 65) 71)⟩,⟨Z875,Z4522,Z875,Z875⟩,⟨Z1757,(R Z5144 u84 84),Z1757,Z1757⟩,⟨Z2507,Z5907,Z2507,Z2507⟩⟩,⟨⟨(R u1 Z389 1),Z3716,Z7338,(R u1 Z389 1)⟩,⟨Z1073,Z4699,Z1073,Z1073⟩,⟨Z1969,Z5308,Z1969,Z1969⟩,⟨Z2755,Z6186,Z2755,Z2755⟩⟩,⟨⟨Z547,Z3877,Z7601,Z547⟩,⟨(R u57 Z1245 57),Z4819,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2126 121),Z5454,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2943 57),Z6686,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3326,Z7017,(R u65 Z28 65)⟩,⟨(R u71 Z733 71),Z4254,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u127 Z1594 127),Z5044,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2332,Z5766,Z2332,Z2332⟩⟩,⟨⟨Z295,Z3566,Z7223,Z295⟩,⟨(R Z911 u84 84),Z4564,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u116 (R u100 Z1850 100) 116),(R Z5165 u84 84),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R (R Z2581 u52 52) u54 54),Z6015,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩⟩,⟨⟨Z452,Z3762,Z7380,Z452⟩,⟨Z1109,Z4746,Z1109,Z1109⟩,⟨(R u7 Z1997 7),Z5334,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2813 126),Z6330,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z576,Z4020,Z7697,Z576⟩,⟨(R (R Z1336 u92 92) u94 94),Z4869,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R Z2187 u110 110),Z5475,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6757,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3385,Z7073,(R u65 Z64 65)⟩,⟨(R u32 Z777 32),Z4295,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u65 Z1695 65),(R Z5074 u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2432,Z5798,Z2432,Z2432⟩⟩,⟨⟨(R u71 Z322 71),Z3632,Z7262,(R u71 Z322 71)⟩,⟨(R Z966 u84 84),Z4603,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1898,Z5198,Z1898,Z1898⟩,⟨(R u116 Z2640 116),Z6065,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z479,Z3806,Z7441,Z479⟩,⟨(R u7 Z1143 7),(R Z4765 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2050,Z5380,Z2050,Z2050⟩,⟨(R u127 Z2860 127),Z6386,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z606,Z4094,Z7772,Z606⟩,⟨Z1386,Z4889,Z1386,Z1386⟩,⟨Z2230,Z5503,Z2230,Z2230⟩,⟨(R u57 Z3034 57),Z6807,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3441,Z7162,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u1 Z817 1),Z4351,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1736 u36 36),(R Z5095 u84 84),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2463,Z5833,Z2463,Z2463⟩⟩,⟨⟨(R u7 Z341 7),Z3674,Z7291,(R u7 Z341 7)⟩,⟨Z1030,Z4652,Z1030,Z1030⟩,⟨Z1925,Z5268,Z1925,Z1925⟩,⟨(R u116 (R u100 Z2698 100) 116),Z6122,(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩⟩,⟨⟨Z514,Z3837,Z7487,Z514⟩,⟨(R u32 Z1193 32),Z4794,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u100 Z2073 100),Z5399,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u116 Z2911 116),Z6519,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z647,(R Z4148 u84 84),Z7820,Z647⟩,⟨(R u28 Z1403 28),Z4921,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2258,Z5562,Z2258,Z2258⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6910,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u127 (R Z3263 u125 125) 127),Z6959,(R u1 Z16 1)⟩,⟨(R (R Z703 u94 94) u110 110),Z4218,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1490,Z4977,Z1490,Z1490⟩,⟨(R u100 Z2285 100),Z5736,(R u100 Z2285 100),(R u100 Z2285 100)⟩⟩,⟨⟨Z267,Z3517,Z7197,Z267⟩,⟨Z882,Z4539,Z882,Z882⟩,⟨(R Z1787 u36 36),(R Z5149 u84 84),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 Z2535 121),Z5966,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u65 Z415 65),Z3729,Z7345,(R u65 Z415 65)⟩,⟨Z1077,Z4712,Z1077,Z1077⟩,⟨(R Z1975 u110 110),Z5318,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2764,Z6246,Z2764,Z2764⟩⟩,⟨⟨(R u28 Z554 28),Z3955,Z7636,(R u28 Z554 28)⟩,⟨(R u121 Z1268 121),Z4852,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2145,Z5458,Z2145,Z2145⟩,⟨(R u57 Z2947 57),Z6733,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3351,Z7028,(R u65 Z32 65)⟩,⟨(R u71 Z742 71),Z4271,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1600 u96 96),Z5054,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R (R Z2342 u110 110) u125 125),Z5771,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩⟩,⟨⟨(R u7 Z302 7),Z3589,Z7239,(R u7 Z302 7)⟩,⟨Z915,Z4574,Z915,Z915⟩,⟨(R u100 Z1857 100),(R Z5170 u84 84),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u116 Z2590 116),Z6034,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨Z460,Z3776,Z7388,Z460⟩,⟨Z1118,(R Z4751 u84 84),Z1118,Z1118⟩,⟨(R u71 Z2013 71),Z5364,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2821,Z6338,Z2821,Z2821⟩⟩,⟨⟨Z583,Z4027,Z7706,Z583⟩,⟨Z1341,Z4873,Z1341,Z1341⟩,⟨Z2196,Z5481,Z2196,Z2196⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6761,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3412,Z7081,(R u65 Z69 65)⟩,⟨Z791,Z4305,Z791,Z791⟩,⟨(R u65 Z1703 65),(R Z5080 u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u127 Z2437 127),Z5809,(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨(R u71 Z327 71),Z3642,Z7267,(R u71 Z327 71)⟩,⟨Z971,Z4616,Z971,Z971⟩,⟨Z1903,Z5202,Z1903,Z1903⟩,⟨(R u116 Z2645 116),Z6078,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z483,Z3823,Z7458,Z483⟩,⟨(R u7 Z1149 7),Z4774,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u100 Z2057 100),Z5385,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u127 Z2868 127),Z6418,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z625,Z4106,Z7781,Z625⟩,⟨(R Z1390 u92 92),Z4895,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2239,Z5534,Z2239,Z2239⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6817,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3449,Z7169,(R Z164 u36 36)⟩,⟨(R u65 Z840 65),Z4364,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1741 100),(R Z5099 u84 84),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R (R Z2478 u46 46) u64 64),Z5847,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z3689,Z7300,(R u71 Z361 71)⟩,⟨Z1050,Z4662,Z1050,Z1050⟩,⟨(R (R Z1945 u46 46) u54 54),Z5275,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u116 (R u100 Z2706 100) 116),Z6134,(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩⟩,⟨⟨Z519,Z3858,Z7506,Z519⟩,⟨(R u32 Z1202 32),Z4802,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2080,Z5404,Z2080,Z2080⟩,⟨(R u116 Z2921 116),Z6606,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨Z652,(R Z4162 u84 84),Z7826,Z652⟩,⟨(R u32 (R u28 Z1407 28) 32),Z4937,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨Z2269,Z5570,Z2269,Z2269⟩,⟨(R u126 Z3204 126),Z6919,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u126 Z3301 126),Z6975,(R u65 Z20 65)⟩,⟨(R u7 Z710 7),Z4227,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5017,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2291,Z5750,Z2291,Z2291⟩⟩,⟨⟨Z287,Z3527,Z7202,Z287⟩,⟨Z888,Z4546,Z888,Z888⟩,⟨(R u100 Z1793 100),(R Z5153 u84 84),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u121 Z2544 121),Z5982,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u65 Z424 65),Z3737,Z7349,(R u65 Z424 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4722,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1984 7),Z5322,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2770 u125 125),Z6271,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z561,Z3984,Z7662,Z561⟩,⟨(R u121 Z1276 121),Z4859,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2161 u46 46),Z5465,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2952 121),Z6748,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3357,Z7040,(R u1 Z37 1)⟩,⟨(R u71 Z749 71),Z4279,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u32 (R u28 Z1623 28) 32),(R Z5062 u84 84),(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2401,Z5777,Z2401,Z2401⟩⟩,⟨⟨(R u7 Z314 7),Z3596,Z7243,(R u7 Z314 7)⟩,⟨Z938,Z4579,Z938,Z938⟩,⟨(R u116 (R u100 Z1863 100) 116),(R Z5176 u84 84),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u116 Z2602 116),Z6042,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z467,Z3783,Z7394,Z467⟩,⟨(R Z1126 u94 94),(R Z4757 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2021 71),Z5371,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2849 u63 63),Z6358,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z594,Z4036,Z7715,Z594⟩,⟨(R u28 Z1348 28),Z4879,(R u28 Z1348 28),(R u28 Z1348 28)⟩,⟨Z2210,Z5486,Z2210,Z2210⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6788,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩⟩,⟨⟨⟨Z88,Z3422,Z7121,Z88⟩,⟨Z802,Z4316,Z802,Z802⟩,⟨Z1717,(R Z5084 u84 84),Z1717,Z1717⟩,⟨(R u127 Z2441 127),Z5820,(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u71 Z331 71),Z3649,Z7274,(R u71 Z331 71)⟩,⟨Z976,Z4631,Z976,Z976⟩,⟨Z1911,Z5212,Z1911,Z1911⟩,⟨(R u116 Z2649 116),Z6090,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z487,Z3827,Z7469,Z487⟩,⟨(R u71 Z1165 71),Z4784,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u100 Z2062 100),Z5390,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2888,Z6462,Z2888,Z2888⟩⟩,⟨⟨Z631,Z4116,Z7798,Z631⟩,⟨(R u32 (R u28 Z1395 28) 32),(R Z4904 u84 84),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2243,Z5545,Z2243,Z2243⟩,⟨(R u121 Z3059 121),Z6835,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3455,Z7179,(R u100 Z185 100)⟩,⟨(R u65 Z849 65),Z4400,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1749 100),(R Z5106 u84 84),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2490,Z5858,Z2490,Z2490⟩⟩,⟨⟨(R u71 Z365 71),Z3694,Z7306,(R u71 Z365 71)⟩,⟨Z1056,Z4675,Z1056,Z1056⟩,⟨Z1953,Z5285,Z1953,Z1953⟩,⟨Z2731,Z6150,Z2731,Z2731⟩⟩,⟨⟨Z529,Z3862,Z7518,Z529⟩,⟨(R (R Z1230 u84 84) u96 96),Z4806,(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R u57 Z2095 57),Z5410,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2935 57),Z6638,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z663,(R Z4175 u84 84),Z7834,Z663⟩,⟨(R u32 (R u28 Z1411 28) 32),Z4946,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨(R u100 Z2273 100),Z5579,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u127 Z3244 127),Z6927,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3318,Z6981,(R u65 Z24 65)⟩,⟨(R u7 Z720 7),Z4243,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u32 Z1556 32),Z5038,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R Z2318 u46 46),Z5758,(R Z2318 u46 46),(R Z2318 u46 46)⟩⟩,⟨⟨Z291,Z3533,Z7219,Z291⟩,⟨Z907,Z4558,Z907,Z907⟩,⟨(R u100 Z1799 100),(R Z5159 u84 84),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u121 Z2551 121),Z6002,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u65 Z431 65),Z3756,Z7376,(R u65 Z431 65)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4734,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),Z5329,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2806 126),Z6302,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u28 Z566 28),Z3996,Z7672,(R u28 Z566 28)⟩,⟨Z1288,Z4863,Z1288,Z1288⟩,⟨Z2177,Z5469,Z2177,Z2177⟩,⟨(R u121 Z2957 121),Z6752,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3375,Z7046,(R u1 Z43 1)⟩,⟨(R u32 Z768 32),Z4287,(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R u1 Z1666 1),(R Z5066 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2428,Z5786,Z2428,Z2428⟩⟩,⟨⟨(R u71 Z318 71),Z3615,Z7257,(R u71 Z318 71)⟩,⟨Z954,Z4584,Z954,Z954⟩,⟨Z1879,(R Z5187 u84 84),Z1879,Z1879⟩,⟨Z2633,Z6054,Z2633,Z2633⟩⟩,⟨⟨Z473,Z3789,Z7436,Z473⟩,⟨(R u7 Z1132 7),(R Z4761 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2030,Z5376,Z2030,Z2030⟩,⟨Z2854,Z6374,Z2854,Z2854⟩⟩,⟨⟨(R Z598 u92 92),Z4055,Z7726,(R Z598 u92 92)⟩,⟨Z1379,Z4884,Z1379,Z1379⟩,⟨Z2220,Z5494,Z2220,Z2220⟩,⟨(R u57 Z3021 57),Z6800,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3428,Z7147,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z809 u96 96),Z4338,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1730,(R Z5091 u84 84),Z1730,Z1730⟩,⟨Z2449,Z5825,Z2449,Z2449⟩⟩,⟨⟨(R u7 Z336 7),Z3665,Z7284,(R u7 Z336 7)⟩,⟨(R u28 Z984 28),Z4639,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1921,Z5218,Z1921,Z1921⟩,⟨Z2665,Z6110,Z2665,Z2665⟩⟩,⟨⟨Z491,Z3831,Z7479,Z491⟩,⟨(R u71 Z1172 71),Z4790,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u100 Z2069 100),Z5394,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R (R Z2903 u52 52) u64 64),Z6478,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨Z638,(R Z4128 u84 84),Z7809,Z638⟩,⟨(R u32 (R u28 Z1399 28) 32),(R Z4914 u84 84),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2249,Z5555,Z2249,Z2249⟩,⟨Z3103,Z6888,Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3472,Z7184,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u65 Z856 65),Z4411,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1753 100),(R Z5113 u84 84),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2502 u110 110),Z5879,(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨(R u71 Z369 71),Z3710,Z7326,(R u71 Z369 71)⟩,⟨Z1064,Z4686,Z1064,Z1064⟩,⟨Z1960,Z5294,Z1960,Z1960⟩,⟨(R Z2743 u54 54),Z6159,(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨Z543,Z3873,Z7583,Z543⟩,⟨(R (R Z1234 u84 84) u96 96),Z4810,(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R u121 Z2119 121),Z5423,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2939 57),Z6670,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4184 u84 84),Z7845,(R (R Z678 u30 30) u46 46)⟩,⟨Z1461,Z4950,Z1461,Z1461⟩,⟨(R u100 Z2277 100),Z5709,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u127 Z3254 127),Z6932,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39971 ok39971)
