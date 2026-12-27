import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s33234 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1080969473014235200) (lf 8781559997477323096102) (lf 90117)) (node (lf 95668720124038) (lf 963864886713696300) (lf 95668720124038) (lf 95668720124038)) (node (lf 927853687049044106) (lf 1026938369899003990) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8523735103) (lf 747672307484590088) (lf 8523735103) (lf 8523735103))) (node (node (lf 106507) (lf 9150359765465805717532) (lf 106507) (lf 106507)) (node (lf 1450033) (lf 1035930175722176566) (lf 1450033) (lf 1450033)) (node (lf 12618104419007622332438) (lf 1103478675124649996) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3522861) (lf 675616916899020812) (lf 3522861) (lf 3522861))) (node (node (lf 12013707411) (lf 125355869110316) (lf 12013707411) (lf 12013707411)) (node (lf 1531963) (lf 918836585679126586) (lf 1531963) (lf 1531963)) (node (lf 61029942616135) (lf 138001460477984) (lf 61029942616135) (lf 61029942616135)) (node (lf 3424613) (lf 6493992585651732906004) (lf 3424613) (lf 3424613))) (node (node (lf 1286173) (lf 13691076684) (lf 1286173) (lf 1286173)) (node (lf 125908377182403) (lf 954873080621727816) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129856913489) (lf 1130511271360757822) (lf 62129856913489) (lf 62129856913489)) (node (lf 12483387450) (lf 8781541974282720559126) (lf 12483387450) (lf 12483387450)))) (node (node (node (lf 1138823) (lf 109960223506504) (lf 7305793459875714990136) (lf 1138823)) (node (lf 837764100167843978) (lf 981883680853508148) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 129756131049612) (lf 9150666044325327929434) (lf 129756131049612) (lf 129756131049612)) (node (lf 3514795) (lf 6494019600652427411464) (lf 3514795) (lf 3514795))) (node (node (lf 112710479093893) (lf 7084387479601361141788) (lf 112710479093893) (lf 112710479093893)) (node (lf 1080969475564880016) (lf 109958276907062) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1745097) (lf 1130494775867523092) (lf 1745097) (lf 1745097)) (node (lf 3522871) (lf 738667311682322444) (lf 3522871) (lf 3522871))) (node (node (lf 99516339626117) (lf 12080463924) (lf 99516339626117) (lf 99516339626117)) (node (lf 69823350956087) (lf 1035930177333149754) (lf 69823350956087) (lf 69823350956087)) (node (lf 1108016365720617126) (lf 134701180911652) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3285391) (lf 891794097059708948) (lf 3285391) (lf 3285391))) (node (node (lf 2080595991) (lf 125358956118106) (lf 2080595991) (lf 2080595991)) (node (lf 1630279) (lf 1117002666804592712) (lf 1630279) (lf 1630279)) (node (lf 974899) (lf 138001997692998) (lf 974899) (lf 974899)) (node (lf 16644137080) (lf 765696604417376282) (lf 16644137080) (lf 16644137080)))) (node (node (node (lf 1409392645) (lf 1035947767908483083) (lf 891817186803892286) (lf 1409392645)) (node (lf 130303739125901) (lf 8855355988668131672116) (lf 130303739125901) (lf 130303739125901)) (node (lf 62127843418185) (lf 1103463281693196296) (lf 62127843418185) (lf 62127843418185)) (node (lf 3260687) (lf 882780300735184904) (lf 3260687) (lf 3260687))) (node (node (lf 1695889) (lf 9150485866255372320796) (lf 1695889) (lf 1695889)) (node (lf 1387137825643986964) (lf 117656200593462) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1794207) (lf 1103472078725873686) (lf 1794207) (lf 1794207)) (node (lf 3342663) (lf 1071933684510949388) (lf 3342663) (lf 3342663))) (node (node (lf 117658348609670) (lf 1032246) (lf 117658348609670) (lf 117658348609670)) (node (lf 4362592289) (lf 918839885556187200) (lf 4362592289) (lf 4362592289)) (node (lf 1630363545429098570) (lf 134701315325990) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3187075) (lf 6272631657866327261206) (lf 3187075) (lf 3187075))) (node (node (lf 11208532131) (lf 16643981418) (lf 11208532131) (lf 11208532131)) (node (lf 8486466157489772093574) (lf 1026932873683042380) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 2056371) (lf 6051162634893771505672) (lf 2056371) (lf 2056371)) (node (lf 954862086377865268) (lf 107759119400992) (lf 954862086377865268) (lf 954862086377865268)))) (node (node (node (lf 188423) (lf 131950724497520) (lf 1071967769371410506) (lf 188423)) (node (lf 4228243499) (lf 8855419039062914973748) (lf 4228243499) (lf 4228243499)) (node (lf 14698569923) (lf 1103490769484300296) (lf 14698569923) (lf 14698569923)) (node (lf 3178789) (lf 6789068428839538032652) (lf 3178789) (lf 3178789))) (node (node (lf 2214731785) (lf 1026906485403975708) (lf 2214731785) (lf 2214731785)) (node (lf 35737953558581) (lf 131949851967542) (lf 35737953558581) (lf 35737953558581)) (node (lf 1876069) (lf 1130500273828397082) (lf 1876069) (lf 1876069)) (node (lf 3490133) (lf 7305604288900155785236) (lf 3490133) (lf 3490133))) (node (node (lf 85231410240267290920763402) (lf 131954281152576) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15235326147) (lf 1035933475868033088) (lf 15235326147) (lf 15235326147)) (node (lf 69826572574823) (lf 1130512369932877872) (lf 69826572574823) (lf 69826572574823)) (node (lf 954848892238331932) (lf 7010591492808599076886) (lf 954848892238331932) (lf 954848892238331932))) (node (node (lf 125906229436579) (lf 7379562415175108132908) (lf 125906229436579) (lf 125906229436579)) (node (lf 13490512009) (lf 981901275455766612) (lf 13490512009) (lf 13490512009)) (node (lf 7986798679) (lf 666607518621007880) (lf 7986798679) (lf 7986798679)) (node (lf 864793392365174842) (lf 6789167522324991524902) (lf 864793392365174842) (lf 864793392365174842))))) (node (node (node (node (lf 155659) (lf 105561572507659) (lf 7453340383171314171946) (lf 155659)) (node (lf 1035923583015338118) (lf 1035922479409578028) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1679437) (lf 1035945570495938646) (lf 1679437) (lf 1679437)) (node (lf 1040449) (lf 882780298318970888) (lf 1040449) (lf 1040449))) (node (node (lf 1155211) (lf 8412526031313100505116) (lf 1155211) (lf 1155211)) (node (lf 91882494649641645491191824) (lf 102263037575222) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1761479) (lf 1130512367516958732) (lf 1761479) (lf 1761479)) (node (lf 3260721) (lf 7231817308207136849932) (lf 3260721) (lf 3260721))) (node (node (lf 14161207443) (lf 136350985551916) (lf 14161207443) (lf 14161207443)) (node (lf 1414162721943142426) (lf 9150539925943575281722) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 108203214782563847118798918) (lf 16844980256) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3408231) (lf 6789149498030877360148) (lf 3408231) (lf 3408231))) (node (node (lf 18143888187405) (lf 119860995244116) (lf 18143888187405) (lf 18143888187405)) (node (lf 125908377215173) (lf 963880279876485192) (lf 125908377215173) (lf 125908377215173)) (node (lf 62129856716849) (lf 138001460822078) (lf 62129856716849) (lf 62129856716849)) (node (lf 13690830859) (lf 1071939182069088278) (lf 13690830859) (lf 13690830859)))) (node (node (node (lf 1204363) (lf 112157300195339) (lf 8781532985775163473976) (lf 1204363)) (node (lf 26941055131661) (lf 1116991671687888948) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465227) (lf 9150666049822886068324) (lf 5436465227) (lf 5436465227)) (node (lf 3227913) (lf 7305739390291907379208) (lf 3227913) (lf 3227913))) (node (node (lf 7526974222789667537028) (lf 8855274910680699322396) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3959857203) (lf 954875276826345526) (lf 3959857203) (lf 3959857203)) (node (lf 136353804878024) (lf 1103483073708097556) (lf 136353804878024) (lf 136353804878024)) (node (lf 3473723) (lf 765688909446594572) (lf 3473723) (lf 3473723))) (node (node (lf 810733704834072708) (lf 12482723894) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 96114251522628260181950494) (lf 9150666026733141884986) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 57731273498697) (lf 1103475378334548006) (lf 57731273498697) (lf 57731273498697)) (node (lf 3391859) (lf 738672804677025814) (lf 3391859) (lf 3391859))) (node (node (lf 12819095707) (lf 136354072559706) (lf 12819095707) (lf 12819095707)) (node (lf 98531217821735768226848774) (lf 1117002667207360584) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1666396739890462770) (lf 134703731245130) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 918828887084204043) (lf 828753594659684384) (lf 918828887084204043) (lf 918828887084204043)))) (node (node (node (lf 4630814725) (lf 125351439925259) (lf 1071961172301447230) (lf 4630814725)) (node (lf 130303739076749) (lf 8486457135990288580660) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396716465226540187664) (lf 137997836353544) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 3277079) (lf 909801896888844296) (lf 3277079) (lf 3277079))) (node (node (lf 1302663) (lf 9150503880653881835548) (lf 1302663) (lf 1302663)) (node (lf 99517816152213) (lf 1080983764853276726) (lf 99517816152213) (lf 99517816152213)) (node (lf 14698602655) (lf 1130500273559961622) (lf 14698602655) (lf 14698602655)) (node (lf 3457357) (lf 6493929535256949604372) (lf 3457357) (lf 3457357))) (node (node (lf 2214780937) (lf 126456320278586) (lf 2214780937) (lf 2214780937)) (node (lf 106115624272048) (lf 954868682575216704) (lf 106115624272048) (lf 106115624272048)) (node (lf 16175177957) (lf 1130500274902138922) (lf 16175177957) (lf 16175177957)) (node (lf 3408255) (lf 738672809240461334) (lf 3408255) (lf 3408255))) (node (node (lf 11476983971) (lf 16644030584) (lf 11476983971) (lf 11476983971)) (node (lf 57729259987013) (lf 1080976069211586636) (lf 57729259987013) (lf 57729259987013)) (node (lf 9224480056518695862450) (lf 7453115184498247565320) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 98965375500340) (lf 6979977248) (lf 98965375500340) (lf 98965375500340)))) (node (node (node (lf 1237127) (lf 98966515908636) (lf 1237127) (lf 1237127)) (node (lf 7449600047) (lf 1116991671688314932) (lf 7449600047) (lf 7449600047)) (node (lf 186922681647124) (lf 137997836746760) (lf 186922681647124) (lf 186922681647124)) (node (lf 3211559) (lf 7453151215494289850380) (lf 3211559) (lf 3211559))) (node (node (lf 5436088337) (lf 1116978477548781596) (lf 5436088337) (lf 5436088337)) (node (lf 8120639543) (lf 7896071256936496496698) (lf 8120639543) (lf 8120639543)) (node (lf 1603338648727339044) (lf 1130512368456482842) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3424599) (lf 747678904554356756) (lf 3424599) (lf 3424599))) (node (node (lf 87421711769747) (lf 116561655005256) (lf 87421711769747) (lf 87421711769747)) (node (lf 14161633475) (lf 9150666030031676768320) (lf 14161633475) (lf 14161633475)) (node (lf 61030076833871) (lf 134701986414640) (lf 61030076833871) (lf 61030076833871)) (node (lf 1116978477548142599) (lf 828744800177422358) (lf 1116978477548142599) (lf 1116978477548142599))) (node (node (lf 125906229436549) (lf 864785694911365164) (lf 125906229436549) (lf 125906229436549)) (node (lf 50032947060803) (lf 8855473099850629562452) (lf 50032947060803) (lf 50032947060803)) (node (lf 16577781975) (lf 6272568599774962565128) (lf 16577781975) (lf 16577781975)) (node (lf 981886982677020730) (lf 7010591501604692099110) (lf 981886982677020730) (lf 981886982677020730))))) (node (node (node (node (lf 548883) (lf 954873077803057163) (lf 891806191687614506) (lf 548883)) (node (lf 90067113590792198824411146) (lf 1116987273641803820) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388872717) (lf 1080981566769725526) (lf 44535388872717) (lf 44535388872717)) (node (lf 3162371) (lf 6272631650169745866760) (lf 3162371) (lf 3162371))) (node (node (lf 1155085) (lf 837755296490635292) (lf 1155085) (lf 1155085)) (node (lf 132504104607919) (lf 981890277923356726) (lf 132504104607919) (lf 132504104607919)) (node (lf 14430036119) (lf 134699570495500) (lf 14430036119) (lf 14430036119)) (node (lf 3391797) (lf 765688905285763084) (lf 3391797) (lf 3391797))) (node (node (lf 1220629) (lf 105565196386356) (lf 1220629) (lf 1220629)) (node (lf 102816351084699) (lf 8486484160886587736122) (lf 102816351084699) (lf 102816351084699)) (node (lf 135805726941383) (lf 1130494776941264932) (lf 135805726941383) (lf 135805726941383)) (node (lf 3309929) (lf 7305739396888977145876) (lf 3309929) (lf 3309929))) (node (node (lf 10537353364) (lf 136353669906516) (lf 10537353364) (lf 10537353364)) (node (lf 125907840311429) (lf 981894678385999944) (lf 125907840311429) (lf 125907840311429)) (node (lf 132507192107185) (lf 134703328395332) (lf 132507192107185) (lf 132507192107185)) (node (lf 15435874315) (lf 882790193923620890) (lf 15435874315) (lf 15435874315)))) (node (node (node (lf 1597587) (lf 116555346771979) (lf 909828285167910968) (lf 1597587)) (node (lf 1351106279510458380) (lf 7379562419573154644020) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7449731147) (lf 9150666050922397696102) (lf 7449731147) (lf 7449731147)) (node (lf 3195149) (lf 7231979435594699227144) (lf 3195149) (lf 3195149))) (node (node (lf 253969) (lf 7822284264148849655836) (lf 253969) (lf 253969)) (node (lf 12148170899) (lf 981901273039798326) (lf 12148170899) (lf 12148170899)) (node (lf 190221619118106) (lf 1130514567077117972) (lf 190221619118106) (lf 190221619118106)) (node (lf 3309887) (lf 792710507210866700) (lf 3309887) (lf 3309887))) (node (node (lf 7822230220957683957892) (lf 14227767350) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105565935583406) (lf 7822320312737077985344) (lf 105565935583406) (lf 105565935583406)) (node (lf 66528037642341) (lf 1103483074916057126) (lf 66528037642341) (lf 66528037642341)) (node (lf 3539315) (lf 828744798566613014) (lf 3539315) (lf 3539315))) (node (node (lf 1564831) (lf 131956697071716) (lf 1564831) (lf 1564831)) (node (lf 127008023060679) (lf 9150539935839179931724) (lf 127008023060679) (lf 127008023060679)) (node (lf 2007251) (lf 16845176912) (lf 2007251) (lf 2007251)) (node (lf 94565113888779) (lf 891813885987192864) (lf 94565113888779) (lf 94565113888779)))) (node (node (node (lf 13221568645) (lf 1080990361923141643) (lf 891820485338775620) (lf 13221568645)) (node (lf 1062944631225090188) (lf 954862085505450036) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6107603027) (lf 1130496974085505032) (lf 6107603027) (lf 6107603027)) (node (lf 3277083) (lf 1071931485487693832) (lf 3277083) (lf 3277083))) (node (node (lf 1695903) (lf 9150539909450900865052) (lf 1695903) (lf 1695903)) (node (lf 1098977826827436180) (lf 1117018059967332406) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 7181475939) (lf 1130514567211335702) (lf 7181475939) (lf 7181475939)) (node (lf 3211601) (lf 7305586274501646270484) (lf 3211601) (lf 3211601))) (node (node (lf 3825475605) (lf 12483280954) (lf 3825475605) (lf 3825475605)) (node (lf 12953518256) (lf 981890278997311552) (lf 12953518256) (lf 12953518256)) (node (lf 15906676909) (lf 1130512369530224682) (lf 15906676909) (lf 15906676909)) (node (lf 774704900767711243) (lf 7453232285785140805654) (lf 774704900767711243) (lf 774704900767711243))) (node (node (lf 15235113123) (lf 864785690750533676) (lf 15235113123) (lf 15235113123)) (node (lf 57729259986953) (lf 8855401042256591503444) (lf 57729259986953) (lf 57729259986953)) (node (lf 2007221) (lf 5682263782215928414216) (lf 2007221) (lf 2007221)) (node (lf 102263909990454) (lf 6789194542823244169252) (lf 102263909990454) (lf 102263909990454)))) (node (node (node (lf 9740205138888510980100) (lf 109961632350236) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16040468655) (lf 1116991672091082804) (lf 16040468655) (lf 16040468655)) (node (lf 14295916741) (lf 1103463281961631756) (lf 14295916741) (lf 14295916741)) (node (lf 3195179) (lf 6051207673089068548108) (lf 3195179) (lf 3195179))) (node (node (lf 11879456905) (lf 1116978477951549468) (lf 11879456905) (lf 11879456905)) (node (lf 8120705081) (lf 864793390150582330) (lf 8120705081) (lf 8120705081)) (node (lf 125909316706469) (lf 1130534358689366042) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391835) (lf 855765297221861396) (lf 3391835) (lf 3391835))) (node (node (lf 120407060603027) (lf 126457259802696) (lf 120407060603027) (lf 120407060603027)) (node (lf 46734412161093) (lf 918844282260521032) (lf 46734412161093) (lf 46734412161093)) (node (lf 132507192058031) (lf 1130507972423172152) (lf 132507192058031) (lf 132507192058031)) (node (lf 11543085063) (lf 7453340372176197894166) (lf 11543085063) (lf 11543085063))) (node (node (lf 1026919682161262724) (lf 9150503889449974857772) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 99739700883462732043010058) (lf 116556689129556) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1693419988264484920) (lf 7231799291609604079624) (lf 1693419988264484920) (lf 1693419988264484920)) (node (lf 900825483422728203) (lf 828753596270444582) (lf 900825483422728203) (lf 900825483422728203))))) (node (node (node (node (lf 1138821) (lf 1035937872303685643) (lf 882802290967740464) (lf 1138821)) (node (lf 102816082649251) (lf 1116987274044571692) (lf 102816082649251) (lf 102816082649251)) (node (lf 130305886871693) (lf 1035947769519194202) (lf 130305886871693) (lf 130305886871693)) (node (lf 3252619) (lf 738665112659066888) (lf 3252619) (lf 3252619))) (node (node (lf 81000834017446539126980612) (lf 1035913683047727132) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 132504104607889) (lf 1116998268757737526) (lf 132504104607889) (lf 132504104607889)) (node (lf 14430150857) (lf 1130488178797658132) (lf 14430150857) (lf 14430150857)) (node (lf 3522869) (lf 891789696731185164) (lf 3522869) (lf 3522869))) (node (node (lf 46732801187861) (lf 117659824472116) (lf 46732801187861) (lf 46732801187861)) (node (lf 1126002723126591642) (lf 9150611983537613340730) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1108016365720846534) (lf 1103483074781839396) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3441003) (lf 7453367392674450538516) (lf 3441003) (lf 3441003))) (node (node (lf 1302559) (lf 126458199326806) (lf 1302559) (lf 1302559)) (node (lf 8412634141899923931268) (lf 1035937872572366920) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16175186096) (lf 1130514570432561222) (lf 16175186096) (lf 16175186096)) (node (lf 16107044871) (lf 6789149501329412243482) (lf 16107044871) (lf 16107044871)))) (node (node (node (lf 872488965) (lf 981902372551442443) (lf 882809985938522174) (lf 872488965)) (node (lf 97318390292621) (lf 8043681235024925491252) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714443) (lf 131949851967594) (lf 16040714443) (lf 16040714443)) (node (lf 3326221) (lf 8781505937789120135176) (lf 3326221) (lf 3326221))) (node (node (lf 1187979) (lf 7527172387765978988572) (lf 1187979) (lf 1187979)) (node (lf 31339638464533) (lf 116556688949302) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698504347) (lf 137998642249748) (lf 14698504347) (lf 14698504347)) (node (lf 3162439) (lf 828739302619283468) (lf 3162439) (lf 3162439))) (node (node (lf 84023517546408279781031942) (lf 15435874358) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015844126878) (lf 8855337980866691924032) (lf 105015844126878) (lf 105015844126878)) (node (lf 13282160193960349040712) (lf 1130512369261789222) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3449251) (lf 909809593067241494) (lf 3449251) (lf 3449251))) (node (node (lf 1335331) (lf 131956831289446) (lf 1335331) (lf 1335331)) (node (lf 127008023109831) (lf 981896876067078220) (lf 127008023109831) (lf 127008023109831)) (node (lf 2023635) (lf 138004682096744) (lf 2023635) (lf 2023635)) (node (lf 837768496066019380) (lf 882809985133166624) (lf 837768496066019380) (lf 837768496066019380)))) (node (node (node (lf 11074183301) (lf 136347495776267) (lf 909835983359918150) (lf 11074183301)) (node (lf 3288719399) (lf 9150548929844295155764) (lf 3288719399) (lf 3288719399)) (node (lf 14295916691) (lf 1130504670667014152) (lf 14295916691) (lf 14295916691)) (node (lf 3178785) (lf 6051198665889813790732) (lf 3178785) (lf 3178785))) (node (node (lf 1140957193) (lf 9150548916650155622428) (lf 1140957193) (lf 1140957193)) (node (lf 31339772698647) (lf 126452293746742) (lf 31339772698647) (lf 31339772698647)) (node (lf 15369789603) (lf 137999044313114) (lf 15369789603) (lf 15369789603)) (node (lf 3375445) (lf 6272586620770541846548) (lf 3375445) (lf 3375445))) (node (node (lf 1269787) (lf 119859653066816) (lf 1269787) (lf 1269787)) (node (lf 5033746499) (lf 8855464081656258527296) (lf 5033746499) (lf 5033746499)) (node (lf 62129856929895) (lf 1130534359763107882) (lf 62129856929895) (lf 62129856929895)) (node (lf 864776894657298443) (lf 7453250300183650320406) (lf 864776894657298443) (lf 864776894657298443))) (node (node (lf 10773132750418740527108) (lf 94566456148012) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57729796874249) (lf 8486484175180238897236) (lf 57729796874249) (lf 57729796874249)) (node (lf 8121147479) (lf 7010429355525432049672) (lf 8121147479) (lf 8121147479)) (node (lf 117657073008694) (lf 828752498369429540) (lf 117657073008694) (lf 117657073008694)))) (node (node (node (lf 109960357789828) (lf 10469851164) (lf 109960357789828) (lf 109960357789828)) (node (lf 12819226791) (lf 954865381221548086) (lf 12819226791) (lf 12819226791)) (node (lf 1098995421161226388) (lf 137998104789004) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3375405) (lf 7010438364923710062604) (lf 3375405) (lf 3375405))) (node (node (lf 1812111379) (lf 105564659515436) (lf 1812111379) (lf 1812111379)) (node (lf 136352328261812) (lf 900822187169611834) (lf 136352328261812) (lf 136352328261812)) (node (lf 1099004218327990436) (lf 138000118136864) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3318163) (lf 81369229426708) (lf 3318163) (lf 3318163))) (node (node (lf 8043492070650799079562) (lf 116561923440716) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 97926681079912863791333380) (lf 8043735289215570313288) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131957436039342) (lf 134702523088952) (lf 131957436039342) (lf 131957436039342)) (node (lf 12080021515) (lf 882787995705966614) (lf 12080021515) (lf 12080021515))) (node (node (lf 10846928735012479320070) (lf 9150539918246993887276) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 120410416455883) (lf 8412697199984778100822) (lf 120410416455883) (lf 120410416455883)) (node (lf 2056379) (lf 675614717875765256) (lf 2056379) (lf 2056379)) (node (lf 981890281211904064) (lf 8781505954281794551846) (lf 981890281211904064) (lf 981890281211904064)))))) (node (node (node (node (node (lf 155653) (lf 1116998269764829248) (lf 7010555475006696325162) (lf 155653)) (node (lf 1035923583015338118) (lf 9150566939844758159404) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 981897982156300426) (lf 9150611998930776129622) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1720444884563640382) (lf 792708304429383688) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 221195) (lf 774704906270769180) (lf 221195) (lf 221195)) (node (lf 62126769446957) (lf 102261695397942) (lf 62126769446957) (lf 62126769446957)) (node (lf 1761491) (lf 1130500272888872972) (lf 1761491) (lf 1761491)) (node (lf 3178801) (lf 6272586616372495335436) (lf 3178801) (lf 3178801))) (node (node (lf 14161191059) (lf 126455380754476) (lf 14161191059) (lf 14161191059)) (node (lf 34638576050203) (lf 9150503897146556252218) (lf 34638576050203) (lf 34638576050203)) (node (lf 61029942616103) (lf 138001863180320) (lf 61029942616103) (lf 61029942616103)) (node (lf 3457381) (lf 6789140490831622602772) (lf 3457381) (lf 3457381))) (node (node (lf 18143888236565) (lf 136353133035596) (lf 18143888236565) (lf 18143888236565)) (node (lf 117111747322053) (lf 963880278534307912) (lf 117111747322053) (lf 117111747322053)) (node (lf 62129856913457) (lf 1130512370872401982) (lf 62129856913457) (lf 62129856913457)) (node (lf 12886040640) (lf 909809593470238742) (lf 12886040640) (lf 12886040640)))) (node (node (node (lf 1204359) (lf 109959619084299) (lf 7453367412465659838520) (lf 1204359)) (node (lf 837765199679471754) (lf 1026919677798301748) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1062962225558880396) (lf 1080983765792981082) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3547567) (lf 8781415865796572561416) (lf 3547567) (lf 3547567))) (node (node (lf 112711552835717) (lf 7527109337371195686940) (lf 112711552835717) (lf 112711552835717)) (node (lf 1080969475564863632) (lf 1080973869248479286) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 2040021) (lf 1130496974890811412) (lf 2040021) (lf 2040021)) (node (lf 3359035) (lf 6789149493632830849036) (lf 3359035) (lf 3359035))) (node (node (lf 117108525670533) (lf 131953475846196) (lf 117108525670533) (lf 117108525670533)) (node (lf 69823216705591) (lf 1080966172667363386) (lf 69823216705591) (lf 69823216705591)) (node (lf 9076870067985174806694) (lf 137999715794980) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342703) (lf 8781541973183208931348) (lf 3342703) (lf 3342703))) (node (node (lf 4228112411) (lf 126458467762266) (lf 4228112411) (lf 4228112411)) (node (lf 56630687899719) (lf 109959619362888) (lf 56630687899719) (lf 56630687899719)) (node (lf 811091) (lf 1130534361642156102) (lf 811091) (lf 811091)) (node (lf 1106046) (lf 828752495148040224) (lf 1106046) (lf 1106046)))) (node (node (node (lf 2483134469) (lf 119853881704459) (lf 8781541996272953114686) (lf 2483134469)) (node (lf 97318390243469) (lf 9150503893848021368884) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396576851988690042896) (lf 1130484879457419272) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3293455) (lf 891787498379329544) (lf 3293455) (lf 3293455))) (node (node (lf 1302667) (lf 900805695837372444) (lf 1302667) (lf 1302667)) (node (lf 1387139475112755220) (lf 1026940568519524406) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1761487) (lf 1130493676490096662) (lf 1761487) (lf 1761487)) (node (lf 3408201) (lf 5682272796012252938260) (lf 3408201) (lf 3408201))) (node (node (lf 2214780949) (lf 105565599039546) (lf 2214780949) (lf 2214780949)) (node (lf 35737953509409) (lf 7896161332227578953792) (lf 35737953509409) (lf 35737953509409)) (node (lf 1630363545429098538) (lf 137999850209318) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3219847) (lf 6493992586751244533782) (lf 3219847) (lf 3219847))) (node (node (lf 11476967587) (lf 1032298) (lf 11476967587) (lf 11476967587)) (node (lf 8486466157489704943750) (lf 1117004865827848268) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1859795) (lf 6272523563778688778248) (lf 1859795) (lf 1859795)) (node (lf 963869282075574283) (lf 108857020432416) (lf 963869282075574283) (lf 963869282075574283)))) (node (node (node (lf 319495) (lf 136348502573176) (lf 130849266532432) (lf 319495)) (node (lf 7449468971) (lf 9150566944242804670516) (lf 7449468971) (lf 7449468971)) (node (lf 14698569875) (lf 1130512367248523272) (lf 14698569875) (lf 14698569875)) (node (lf 3195173) (lf 7010429357724455305228) (lf 3195173) (lf 3195173))) (node (node (lf 3288473609) (lf 1035913683316555804) (lf 3288473609) (lf 3288473609)) (node (lf 3825655861) (lf 136347898544182) (lf 3825655861) (lf 3825655861)) (node (lf 57731139264581) (lf 1130504671874973722) (lf 57731139264581) (lf 57731139264581)) (node (lf 3539285) (lf 7453178241490100633620) (lf 3539285) (lf 3539285))) (node (node (lf 85232590831888008332066826) (lf 136352327729216) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13624729795) (lf 1080969471202246720) (lf 13624729795) (lf 13624729795)) (node (lf 69826572574799) (lf 1130514568956166192) (lf 69826572574799) (lf 69826572574799)) (node (lf 981870486713761803) (lf 7231952421693516349462) (lf 981870486713761803) (lf 981870486713761803))) (node (node (lf 99517413499013) (lf 8043645201829859950636) (lf 99517413499013) (lf 99517413499013)) (node (lf 13490495625) (lf 9150611997831264501844) (lf 13490495625) (lf 13490495625)) (node (lf 7986667575) (lf 5682272789415183171592) (lf 7986667575) (lf 7986667575)) (node (lf 954865384912748602) (lf 7010528451209908797478) (lf 954865384912748602) (lf 954865384912748602))))) (node (node (node (node (lf 286731) (lf 918844280247222283) (lf 855777394668585002) (lf 286731)) (node (lf 1400875) (lf 8855473077860397006892) (lf 1400875) (lf 1400875)) (node (lf 44535388921925) (lf 1117010363385987158) (lf 44535388921925) (lf 44535388921925)) (node (lf 991345) (lf 891787497707929608) (lf 991345) (lf 991345))) (node (node (lf 1269899) (lf 8486313007608072929308) (lf 1269899) (lf 1269899)) (node (lf 11216124835161333678096) (lf 900825483422728246) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 2023639) (lf 1130514566540247052) (lf 2023639) (lf 2023639)) (node (lf 3309873) (lf 7305604284502109274124) (lf 3309873) (lf 3309873))) (node (node (lf 12013756563) (lf 11543756844) (lf 12013756563) (lf 12013756563)) (node (lf 105015911276715) (lf 954865384040333370) (lf 105015911276715) (lf 105015911276715)) (node (lf 131407143526599) (lf 16442523680) (lf 131407143526599) (lf 131407143526599)) (node (lf 3457383) (lf 6494019607249497178132) (lf 3457383) (lf 3457383))) (node (node (lf 1279038238836817932) (lf 125358553464916) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125907571875973) (lf 981894677043822664) (lf 125907571875973) (lf 125907571875973)) (node (lf 7584161873) (lf 1103512763341062206) (lf 7584161873) (lf 7584161873)) (node (lf 13691347020) (lf 765696601867157530) (lf 13691347020) (lf 13691347020)))) (node (node (node (lf 1335435) (lf 1080976068271767563) (lf 891813886658396216) (lf 1335435)) (node (lf 24741897609229) (lf 98964502659124) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465223) (lf 1080989263351119972) (lf 5436465223) (lf 5436465223)) (node (lf 3293449) (lf 828737103596027912) (lf 3293449) (lf 3293449))) (node (node (lf 7527046280383705464964) (lf 9150422815860589019164) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3959873587) (lf 112157300195382) (lf 3959873587) (lf 3959873587)) (node (lf 1794139) (lf 1130504671472320532) (lf 1794139) (lf 1794139)) (node (lf 3506491) (lf 7010555458514021908492) (lf 3506491) (lf 3506491))) (node (node (lf 954848892909928580) (lf 12885426230) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115691405487) (lf 1080966173606936634) (lf 106115691405487) (lf 106115691405487)) (node (lf 66528037642343) (lf 1130496976098770982) (lf 66528037642343) (lf 66528037642343)) (node (lf 3424627) (lf 747680004065984534) (lf 3424627) (lf 3424627))) (node (node (lf 1302683) (lf 14630764634) (lf 1302683) (lf 1302683)) (node (lf 98531217821735768159698950) (lf 7896161338824648720460) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2023669) (lf 138002266128458) (lf 2023669) (lf 2023669)) (node (lf 963864884028997643) (lf 1071950177184858144) (lf 963864884028997643) (lf 963864884028997643)))) (node (node (node (lf 9463472261) (lf 1080989262411497483) (lf 1071961172301643838) (lf 9463472261)) (node (lf 792728653582860428) (lf 954862084163272756) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12396716465226405969936) (lf 1103472077786349576) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 3293463) (lf 909801898499457032) (lf 3293463) (lf 3293463))) (node (node (lf 1433735) (lf 8412670146501176623132) (lf 1433735) (lf 1433735)) (node (lf 101716973625493) (lf 1117012562409111606) (lf 101716973625493) (lf 101716973625493)) (node (lf 119861130412190) (lf 1103483073842315286) (lf 119861130412190) (lf 119861130412190)) (node (lf 3490125) (lf 6789077440436839301140) (lf 3490125) (lf 3490125))) (node (node (lf 3825475607) (lf 12483117114) (lf 3825475607) (lf 3825475607)) (node (lf 12953567416) (lf 963875880487796800) (lf 12953567416) (lf 12953567416)) (node (lf 16175177933) (lf 1130504672948715562) (lf 16175177933) (lf 16175177933)) (node (lf 3441023) (lf 6272640665065582018582) (lf 3441023) (lf 3441023))) (node (node (lf 12013854883) (lf 8855247897879028072492) (lf 12013854883) (lf 12013854883)) (node (lf 40136939708425) (lf 1117004866230616140) (lf 40136939708425) (lf 40136939708425)) (node (lf 2040053) (lf 630578719991365640) (lf 2040053) (lf 2040053)) (node (lf 1116991672695062580) (lf 6789167521225479897124) (lf 1116991672695062580) (lf 1116991672695062580)))) (node (node (node (lf 1368199) (lf 10469425180) (lf 1368199) (lf 1368199)) (node (lf 11879702699) (lf 98964503085108) (lf 11879702699) (lf 11879702699)) (node (lf 1531270608053633044) (lf 134699302060040) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227943) (lf 666609716033650700) (lf 3227943) (lf 3227943))) (node (node (lf 5436219409) (lf 85770363551772) (lf 5436219409) (lf 5436219409)) (node (lf 4362543157) (lf 8043645209526441345082) (lf 4362543157) (lf 4362543157)) (node (lf 1603336999258325028) (lf 1130514567479771162) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3473751) (lf 765693303332274196) (lf 3473751) (lf 3473751))) (node (node (lf 102815008792731) (lf 117661166649416) (lf 102815008792731) (lf 102815008792731)) (node (lf 15235375299) (lf 1080969472141819968) (lf 15235375299) (lf 15235375299)) (node (lf 69826438324303) (lf 138000521297968) (lf 69826438324303) (lf 69826438324303)) (node (lf 1116978478823964700) (lf 828744801788035094) (lf 1116978478823964700) (lf 1116978478823964700))) (node (node (lf 810742502000967812) (lf 8486403088396713525292) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 58829979623499) (lf 1035944470984310868) (lf 58829979623499) (lf 58829979623499)) (node (lf 136356019618006) (lf 6493929528659879837704) (lf 136356019618006) (lf 136356019618006)) (node (lf 102263910383674) (lf 7231952430489609371686) (lf 102263910383674) (lf 102263910383674))))) (node (node (node (node (lf 548899) (lf 963880280480464968) (lf 7010591507102250238000) (lf 548899)) (node (lf 90068884478223274941366282) (lf 94566456573996) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1495237412451287052) (lf 1117010363788755030) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 3187075) (lf 6493992579054663139336) (lf 3187075) (lf 3187075))) (node (node (lf 42334217805837) (lf 864776894657511452) (lf 42334217805837) (lf 42334217805837)) (node (lf 106114751766673) (lf 1026926274868150326) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430134471) (lf 1130534357749841932) (lf 14430134471) (lf 14430134471)) (node (lf 3424565) (lf 828739301008474124) (lf 3424565) (lf 3424565))) (node (node (lf 3557007381) (lf 109963242962996) (lf 3557007381) (lf 3557007381)) (node (lf 1126004372998078634) (lf 981886980462428218) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 135805726941351) (lf 1130496975964553252) (lf 135805726941351) (lf 135805726941351)) (node (lf 3342697) (lf 828743700665794580) (lf 3342697) (lf 3342697))) (node (node (lf 10537353356) (lf 14228111444) (lf 10537353356) (lf 10537353356)) (node (lf 125908377182341) (lf 1026930673317609544) (lf 125908377182341) (lf 125908377182341)) (node (lf 16175186156) (lf 138001863278660) (lf 16175186156) (lf 16175186156)) (node (lf 15436177510) (lf 891797393312579610) (lf 15436177510) (lf 15436177510)))) (node (node (node (lf 1597603) (lf 1080980466318344203) (lf 101162049732664) (lf 1597603)) (node (lf 1351104630041640972) (lf 9150449850652492824628) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7449731143) (lf 1080990362862747750) (lf 7449731143) (lf 7449731143)) (node (lf 3244301) (lf 7305766411889671651336) (lf 3244301) (lf 3244301))) (node (node (lf 385055) (lf 8043645193033766928412) (lf 385055) (lf 385055)) (node (lf 12550824099) (lf 116555346772022) (lf 12550824099) (lf 12550824099)) (node (lf 1558295504352788506) (lf 134700107169812) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3350935) (lf 8781442889593360089100) (lf 3350935) (lf 3350935))) (node (node (lf 954862087519248516) (lf 14362001462) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 105565935583390) (lf 7896107289032050409536) (lf 105565935583390) (lf 105565935583390)) (node (lf 62129454227529) (lf 1130504672680280102) (lf 62129454227529) (lf 62129454227529)) (node (lf 3252619) (lf 855766396733489174) (lf 3252619) (lf 3252619))) (node (node (lf 4362346525) (lf 136354743648356) (lf 4362346525) (lf 4362346525)) (node (lf 118211393151171) (lf 963882477557563468) (lf 118211393151171) (lf 118211393151171)) (node (lf 2007219) (lf 134706147213392) (lf 2007219) (lf 2007219)) (node (lf 1080958476085461003) (lf 101160438923296) (lf 1080958476085461003) (lf 1080958476085461003)))) (node (node (node (lf 10000375941) (lf 1117019159478976523) (lf 909834882237677636) (lf 10000375941)) (node (lf 1062946280693858444) (lf 8043744285419708792884) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6107619411) (lf 1103478674856214536) (lf 6107619411) (lf 6107619411)) (node (lf 3293467) (lf 5534689831825006821388) (lf 3293467) (lf 3293467))) (node (node (lf 1695919) (lf 954848891365916700) (lf 1695919) (lf 1695919)) (node (lf 1098979476296204436) (lf 125352782102582) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 7181492323) (lf 137998776270870) (lf 7181492323) (lf 7181492323)) (node (lf 3244369) (lf 675621313334919188) (lf 3244369) (lf 3244369))) (node (node (lf 3825377289) (lf 109964048269376) (lf 3825377289) (lf 3825377289)) (node (lf 1597507) (lf 8855419045659984740416) (lf 1597507) (lf 1597507)) (node (lf 15906480301) (lf 1130514568553513002) (lf 15906480301) (lf 15906480301)) (node (lf 810733704162213916) (lf 8781397859094644441110) (lf 810733704162213916) (lf 810733704162213916))) (node (node (lf 8338730055520019054755) (lf 954857684640120876) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729796874309) (lf 9150548947436481200212) (lf 57729796874309) (lf 57729796874309)) (node (lf 2023543) (lf 666607513789169672) (lf 2023543) (lf 2023543)) (node (lf 109960223064118) (lf 7010555471708161441828) (lf 109960223064118) (lf 109960223064118)))) (node (node (node (lf 79174032212100) (lf 112160655638556) (lf 79174032212100) (lf 79174032212100)) (node (lf 11745452199) (lf 864793387331960886) (lf 11745452199) (lf 11745452199)) (node (lf 14295916693) (lf 1130484879725854732) (lf 14295916693) (lf 14295916693)) (node (lf 3244331) (lf 6272568601973985820684) (lf 3244331) (lf 3244331))) (node (node (lf 96766755176584) (lf 98967589650476) (lf 96766755176584) (lf 96766755176584)) (node (lf 136902151184565) (lf 8855301948771138011194) (lf 136902151184565) (lf 136902151184565)) (node (lf 130307497435301) (lf 134701180551200) (lf 130307497435301) (lf 130307497435301)) (node (lf 3440987) (lf 882786895388737556) (lf 3440987) (lf 3440987))) (node (node (lf 120409073885339) (lf 131954818023496) (lf 120409073885339) (lf 120409073885339)) (node (lf 55530505183301) (lf 9150503904843137646664) (lf 55530505183301) (lf 55530505183301)) (node (lf 131957436235982) (lf 1103489673193881656) (lf 131957436235982) (lf 131957436235982)) (node (lf 11543830572) (lf 8781505945485701529622) (lf 11543830572) (lf 11543830572))) (node (node (lf 8412526040113556504708) (lf 918828890439909420) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99740291179273090748661770) (lf 9150666041026793046100) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16712130745) (lf 7305586267904576503816) (lf 16712130745) (lf 16712130745)) (node (lf 918839886428602432) (lf 828753597881057318) (lf 918839886428602432) (lf 918839886428602432))))) (node (node (node (node (lf 1204357) (lf 109958276907019) (lf 7231979461982978293816) (lf 1204357)) (node (lf 6862972516324592599178) (lf 900818886352879668) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130305886822541) (lf 1080983764853407834) (lf 130305886822541) (lf 130305886822541)) (node (lf 3318163) (lf 6789149491433807593480) (lf 3318163) (lf 3318163))) (node (node (lf 86321394720901) (lf 1080949679992520732) (lf 86321394720901) (lf 86321394720901)) (node (lf 864788446912544912) (lf 105561572507702) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1761481) (lf 134700106776596) (lf 1761481) (lf 1761481)) (node (lf 3359031) (lf 909804095509102604) (lf 3359031) (lf 3359031))) (node (node (lf 99516339626131) (lf 119858847760436) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564735) (lf 1026922978078392378) (lf 1564735) (lf 1564735)) (node (lf 1108016365720846502) (lf 1130507971080994852) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3457387) (lf 882786896194338836) (lf 3457387) (lf 3457387))) (node (node (lf 2214846491) (lf 131955757547606) (lf 2214846491) (lf 2214846491)) (node (lf 8412670170696942895236) (lf 8855473093253559795784) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16175169712) (lf 134703462613062) (lf 16175169712) (lf 16175169712)) (node (lf 16107233392) (lf 7231889373497756303386) (lf 16107233392) (lf 16107233392)))) (node (node (node (lf 1409359877) (lf 981902375839809622) (lf 882809987549134910) (lf 1409359877)) (node (lf 130304007577771) (lf 8855337974269622157364) (lf 130304007577771) (lf 130304007577771)) (node (lf 1695943) (lf 136347898544234) (lf 1695943) (lf 1695943)) (node (lf 3162383) (lf 7305793433487435923464) (lf 3162383) (lf 3162383))) (node (node (lf 1187975) (lf 7822320292945868685340) (lf 1187975) (lf 1187975)) (node (lf 1387139475112869924) (lf 981902372551442486) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1126020317460381850) (lf 1130534358286712852) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3211591) (lf 828739304229896204) (lf 3211591) (lf 3211591))) (node (node (lf 86871553228934) (lf 868406) (lf 86871553228934) (lf 86871553228934)) (node (lf 1581121) (lf 9150485886046581620800) (lf 1581121) (lf 1581121)) (node (lf 13282196226605860044872) (lf 1130514568285077542) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3473785) (lf 82468741054486) (lf 3473785) (lf 3473785))) (node (node (lf 2617548835) (lf 136354877866086) (lf 2617548835) (lf 2617548835)) (node (lf 7896134315035445444742) (lf 9150566957436944203852) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2023603) (lf 5460866824533992112136) (lf 2023603) (lf 2023603)) (node (lf 900818890580885556) (lf 891820483057057824) (lf 900818890580885556) (lf 900818890580885556)))) (node (node (node (lf 13221666949) (lf 9329164394) (lf 8781560015069509140550) (lf 13221666949)) (node (lf 4228259887) (lf 963869284760207412) (lf 4228259887) (lf 4228259887)) (node (lf 14698602707) (lf 1130507969201946632) (lf 14698602707) (lf 14698602707)) (node (lf 3211553) (lf 6124985642184786214924) (lf 3211553) (lf 3211553))) (node (node (lf 2214731789) (lf 963856090620674076) (lf 2214731789) (lf 2214731789)) (node (lf 34638307581975) (lf 136347495776310) (lf 34638307581975) (lf 34638307581975)) (node (lf 15504007363) (lf 1130493676758532122) (lf 15504007363) (lf 15504007363)) (node (lf 3391829) (lf 6789095454835348815892) (lf 3391829) (lf 3391829))) (node (node (lf 50029725442067) (lf 125357211287616) (lf 50029725442067) (lf 50029725442067)) (node (lf 13356277955) (lf 1026926276613275712) (lf 13356277955) (lf 13356277955)) (node (lf 69826572574827) (lf 1103483075587145776) (lf 69826572574827) (lf 69826572574827)) (node (lf 864776899690758172) (lf 8781415873493153955862) (lf 864776899690758172) (lf 864776899690758172))) (node (node (lf 10773348923200854310916) (lf 7084387488397454164012) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12101532530700077023300) (lf 981901274113589332) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 8121147447) (lf 7231790284410349322248) (lf 8121147447) (lf 8121147447)) (node (lf 119856096297014) (lf 8781478931584518651940) (lf 119856096297014) (lf 119856096297014)))) (node (node (node (lf 109960827576454) (lf 131951865233436) (lf 109960827576454) (lf 109960827576454)) (node (lf 16040452263) (lf 963872580610506806) (lf 16040452263) (lf 16040452263)) (node (lf 1761367) (lf 1130493675819008012) (lf 1761367) (lf 1761367)) (node (lf 3440941) (lf 7231799293808627335180) (lf 3440941) (lf 3440941))) (node (node (lf 1812127763) (lf 109962706092076) (lf 1812127763) (lf 1812127763)) (node (lf 16644513972) (lf 9150485882748046737466) (lf 16644513972) (lf 16644513972)) (node (lf 9003074083391570215076) (lf 138000520839200) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3514795) (lf 81370840039444) (lf 3514795) (lf 3514795))) (node (node (lf 8043618172539944263818) (lf 117661435084876) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 125907571876035) (lf 954873079279550536) (lf 125907571876035) (lf 125907571876035)) (node (lf 1080995317645164718) (lf 138001057972280) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 12080734260) (lf 882787997316579350) (lf 12080734260) (lf 12080734260))) (node (node (lf 10847144907794593103878) (lf 954857687458938924) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120410282221763) (lf 981902373625217110) (lf 120410282221763) (lf 120410282221763)) (node (lf 2056429) (lf 8781325793804024987656) (lf 2056429) (lf 2056429)) (node (lf 1026926274868150283) (lf 7453376409769309945894) (lf 1026926274868150283) (lf 1026926274868150283)))))) (node (node (node (node (node (lf 286725) (lf 1116998268757737483) (lf 792726999885283370) (lf 286725)) (node (lf 126455045701766) (lf 981879285223211052) (lf 126455045701766) (lf 126455045701766)) (node (lf 981896882577490058) (lf 1026938371241181270) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1040505) (lf 828737101985218568) (lf 1040505) (lf 1040505))) (node (node (lf 352267) (lf 810733698457960476) (lf 352267) (lf 352267)) (node (lf 11215908654132681342992) (lf 1080966172666970166) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14430134471) (lf 1103483073171226636) (lf 14430134471) (lf 14430134471)) (node (lf 3211569) (lf 6789095450437302304780) (lf 3211569) (lf 3211569))) (node (node (lf 10403111059) (lf 11543593004) (lf 10403111059) (lf 10403111059)) (node (lf 1414164371814629418) (lf 918836587021303866) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 57731273252903) (lf 138001997414432) (lf 57731273252903) (lf 57731273252903)) (node (lf 3506533) (lf 7231862348601457147924) (lf 3506533) (lf 3506533))) (node (node (lf 18143888236557) (lf 13691240524) (lf 18143888236557) (lf 18143888236557)) (node (lf 125907840344261) (lf 8855401035659521736776) (lf 125907840344261) (lf 125907840344261)) (node (lf 7584211025) (lf 1130514569895690302) (lf 7584211025) (lf 7584211025)) (node (lf 13422878792) (lf 909809595080851478) (lf 13422878792) (lf 13422878792)))) (node (node (node (lf 1335431) (lf 963882476215304203) (lf 882806687403638840) (lf 1335431)) (node (lf 1417261) (lf 98963160481844) (lf 1417261) (lf 1417261)) (node (lf 129756131000460) (lf 1117012562812010586) (lf 129756131000460) (lf 129756131000460)) (node (lf 3178761) (lf 7010591485112017682440) (lf 3178761) (lf 3178761))) (node (node (lf 112711552966797) (lf 8043618171436002656284) (lf 112711552966797) (lf 112711552966797)) (node (lf 1466419) (lf 1117002666804314166) (lf 1466419) (lf 1466419)) (node (lf 16711852233) (lf 1103478675661520916) (lf 16711852233) (lf 16711852233)) (node (lf 3391803) (lf 7010528436916257636364) (lf 3391803) (lf 3391803))) (node (node (lf 117110136348821) (lf 136351522422836) (lf 117110136348821) (lf 117110136348821)) (node (lf 96111964126363120197550110) (lf 1116994970223198266) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 62129454243941) (lf 134701181108260) (lf 62129454243941) (lf 62129454243941)) (node (lf 3482023) (lf 909808493958610964) (lf 3482023) (lf 3482023))) (node (node (lf 4228112407) (lf 14630600794) (lf 4228112407) (lf 4228112407)) (node (lf 98530627489893313900199942) (lf 9150666034429723279432) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811059) (lf 134703731048522) (lf 811059) (lf 811059)) (node (lf 1032203) (lf 882795691481792544) (lf 1032203) (lf 1032203)))) (node (node (node (lf 4630618117) (lf 1080983766665396314) (lf 909831585313407038) (lf 4630618117)) (node (lf 130304007577765) (lf 918833288486420532) (lf 130304007577765) (lf 130304007577765)) (node (lf 101553901283135817486237712) (lf 1130485978969063432) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3326223) (lf 891787499989942280) (lf 3326223) (lf 3326223))) (node (node (lf 1433739) (lf 918820093004709916) (lf 1433739) (lf 1433739)) (node (lf 101716973740197) (lf 1035947767908483126) (lf 101716973740197) (lf 101716973740197)) (node (lf 1761439) (lf 1130494776001740822) (lf 1761439) (lf 1761439)) (node (lf 3195211) (lf 675621310113693716) (lf 3195211) (lf 3195211))) (node (node (lf 1543675913) (lf 109963645616186) (lf 1543675913) (lf 1543675913)) (node (lf 4362477601) (lf 8855392024062220468288) (lf 4362477601) (lf 4362477601)) (node (lf 1630363545428901930) (lf 1130534359494672422) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3416479) (lf 6789140491931134230550) (lf 3416479) (lf 3416479))) (node (node (lf 12013838499) (lf 136355548954736) (lf 12013838499) (lf 12013838499)) (node (lf 1646665) (lf 112158642618444) (lf 1646665) (lf 1646665)) (node (lf 1859763) (lf 6493884492663606050824) (lf 1859763) (lf 1859763)) (node (lf 963869285632622644) (lf 108858631045152) (lf 963869285632622644) (lf 963869285632622644)))) (node (node (node (lf 581639) (lf 136347898544139) (lf 581639) (lf 581639)) (node (lf 4228243495) (lf 981883683269722164) (lf 4228243495) (lf 4228243495)) (node (lf 8043744303020015894674) (lf 1130514566271811592) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3309861) (lf 7231790286609372577804) (lf 3309861) (lf 3309861))) (node (node (lf 5435957257) (lf 8855473069064303984668) (lf 5435957257) (lf 5435957257)) (node (lf 66524279136309) (lf 7379562422871689527354) (lf 66524279136309) (lf 66524279136309)) (node (lf 57731139018789) (lf 1130507970409906202) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359063) (lf 693635711844433940) (lf 3359063) (lf 3359063))) (node (node (lf 85232590957989897477251082) (lf 12885934144) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 14161600707) (lf 1116998268758081600) (lf 14161600707) (lf 14161600707)) (node (lf 69826572574767) (lf 134701986218032) (lf 69826572574767) (lf 69826572574767)) (node (lf 1035913685531148316) (lf 7305739397988488773654) (lf 1035913685531148316) (lf 1035913685531148316))) (node (node (lf 125906229502117) (lf 8855301941074556616748) (lf 125906229502117) (lf 125906229502117)) (node (lf 110514207752328) (lf 1026937271729553492) (lf 110514207752328) (lf 110514207752328)) (node (lf 16712130791) (lf 675614713043927048) (lf 16712130791) (lf 16712130791)) (node (lf 963872584167505978) (lf 7453250308979743342630) (lf 963872584167505978) (lf 963872584167505978))))) (node (node (node (node (lf 548875) (lf 918844284475113544) (lf 8781505956480817807402) (lf 548875)) (node (lf 58827831877675) (lf 1035922480751755308) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388921869) (lf 117656200757334) (lf 44535388921869) (lf 44535388921869)) (node (lf 991297) (lf 74772159660040) (lf 991297) (lf 991297))) (node (node (lf 1400971) (lf 9150395794262824747036) (lf 1400971) (lf 1400971)) (node (lf 106114751783085) (lf 954868679756480566) (lf 106114751783085) (lf 106114751783085)) (node (lf 1761431) (lf 134699570298892) (lf 1761431) (lf 1761431)) (node (lf 3326257) (lf 7453178237092054122508) (lf 3326257) (lf 3326257))) (node (node (lf 14161240211) (lf 12080037940) (lf 14161240211) (lf 14161240211)) (node (lf 105015911276699) (lf 9150548933142830039098) (lf 105015911276699) (lf 105015911276699)) (node (lf 131407143526567) (lf 16845176864) (lf 131407143526567) (lf 131407143526567)) (node (lf 3178857) (lf 7010591491709087449108) (lf 3178857) (lf 3178857))) (node (node (lf 86322065875085) (lf 14227947604) (lf 86322065875085) (lf 86322065875085)) (node (lf 125908377247941) (lf 8855419050058031251528) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129454063665) (lf 1130534361105285182) (lf 62129454063665) (lf 62129454063665)) (node (lf 14228217940) (lf 828746997589868570) (lf 14228217940) (lf 14228217940)))) (node (node (node (lf 1597579) (lf 963886877818667092) (lf 891813888269008952) (lf 1597579)) (node (lf 26941055082509) (lf 8855274923874838855732) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449747535) (lf 1117019159479009382) (lf 7449747535) (lf 7449747535)) (node (lf 3326217) (lf 828737105206640648) (lf 3326217) (lf 3326217))) (node (node (lf 7527046286980976582794) (lf 837755301054070812) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12550840499) (lf 1117004865827602486) (lf 12550840499) (lf 12550840499)) (node (lf 190221619183690) (lf 1130507970007253012) (lf 190221619183690) (lf 190221619183690)) (node (lf 3244351) (lf 7453277316283856453644) (lf 3244351) (lf 3244351))) (node (node (lf 954862087519248530) (lf 13422362678) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 106115691405471) (lf 1116994970625966138) (lf 106115691405471) (lf 106115691405471)) (node (lf 62129454243913) (lf 1103478676869480486) (lf 62129454243913) (lf 62129454243913)) (node (lf 3473779) (lf 765694402843901974) (lf 3473779) (lf 3473779))) (node (node (lf 12819095703) (lf 126459138850916) (lf 12819095703) (lf 12819095703)) (node (lf 127007083520195) (lf 954875278302806092) (lf 127007083520195) (lf 127007083520195)) (node (lf 2056437) (lf 1130534361910591562) (lf 2056437) (lf 2056437)) (node (lf 1026915279751708683) (lf 855785088431357984) (lf 1026915279751708683) (lf 1026915279751708683)))) (node (node (node (lf 10000343173) (lf 125352782102539) (lf 7453376426261984362564) (lf 10000343173)) (node (lf 1062946280693907620) (lf 8855392017465150701620) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1728595) (lf 1130493675550572552) (lf 1728595) (lf 1728595)) (node (lf 3408153) (lf 74773770665992) (lf 3408153) (lf 3408153))) (node (node (lf 1695879) (lf 8486457122796149047324) (lf 1695879) (lf 1695879)) (node (lf 1098979476296319140) (lf 119855223881782) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1859683) (lf 1130507970141470742) (lf 1859683) (lf 1859683)) (node (lf 3539277) (lf 7010438369321756573716) (lf 3539277) (lf 3539277))) (node (node (lf 3825393673) (lf 131953878499386) (lf 3825393673) (lf 3825393673)) (node (lf 12953567408) (lf 963875881829974080) (lf 12953567408) (lf 12953567408)) (node (lf 16175177901) (lf 1130507971483648042) (lf 16175177901) (lf 16175177901)) (node (lf 3473791) (lf 6789149499130388987926) (lf 3473791) (lf 3473791))) (node (node (lf 15235080355) (lf 9150395803058917769260) (lf 15235080355) (lf 15235080355)) (node (lf 57729796874311) (lf 8043744303011894837332) (lf 57729796874311) (lf 57729796874311)) (node (lf 2007269) (lf 630578721601978376) (lf 2007269) (lf 2007269)) (node (lf 98965107228724) (lf 7010528450110397169700) (lf 98965107228724) (lf 98965107228724)))) (node (node (node (lf 1630343) (lf 102265050841116) (lf 1630343) (lf 1630343)) (node (lf 11879702695) (lf 9150666023434607001652) (lf 11879702695) (lf 11879702695)) (node (lf 1531270608053633044) (lf 137997836943368) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3260711) (lf 666609717644263436) (lf 3260711) (lf 3260711))) (node (node (lf 9731940489) (lf 9150666010240467468316) (lf 9731940489) (lf 9731940489)) (node (lf 66524816023605) (lf 8412580091001303466042) (lf 66524816023605) (lf 66524816023605)) (node (lf 1603338648727093284) (lf 137999044706330) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3490135) (lf 792714901499150356) (lf 3490135) (lf 3490135))) (node (node (lf 120407194837147) (lf 119860189937736) (lf 120407194837147) (lf 120407194837147)) (node (lf 8338874188302428700867) (lf 1116998269160849472) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 110620845065368920025317422) (lf 1130534360165761072) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 85770362912779) (lf 8781478923887937257494) (lf 85770362912779) (lf 85770362912779))) (node (node (lf 1026919682631049378) (lf 9150485875051465343020) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 58829979639883) (lf 1080980466318524500) (lf 58829979639883) (lf 58829979639883)) (node (lf 2039929) (lf 6789077433839769534472) (lf 2039929) (lf 2039929)) (node (lf 102263910547514) (lf 7305739406784581795878) (lf 102263910547514) (lf 102263910547514))))) (node (node (node (node (lf 77978150488493595035746308) (lf 981894679258415176) (lf 7453313364872084783152) (lf 77978150488493595035746308)) (node (lf 90068884532267570048622602) (lf 9150666019036560490540) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 130305886871749) (lf 1035947768177016922) (lf 130305886871749) (lf 130305886871749)) (node (lf 3195139) (lf 6789140484234552836104) (lf 3195139) (lf 3195139))) (node (node (lf 80999653353768227677749252) (lf 918820090991263772) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 132504104607917) (lf 1035933474257109046) (lf 132504104607917) (lf 132504104607917)) (node (lf 14430036119) (lf 1103464382010146836) (lf 14430036119) (lf 14430036119)) (node (lf 3473717) (lf 855760899175350284) (lf 3473717) (lf 3473717))) (node (node (lf 5704491029) (lf 112162266251316) (lf 5704491029) (lf 5704491029)) (node (lf 1126004372998078618) (lf 8855419042361449857082) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 131407143297191) (lf 1103478676735262756) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359083) (lf 828743702276407316) (lf 3359083) (lf 3359083))) (node (node (lf 86321998758028) (lf 119861129461846) (lf 86321998758028) (lf 86321998758028)) (node (lf 8412670172896167502018) (lf 9150611991234194735176) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 132507124990128) (lf 134703328591940) (lf 132507124990128) (lf 132507124990128)) (node (lf 1106026) (lf 909811792090497050) (lf 1106026) (lf 1106026)))) (node (node (node (lf 7158066364012550996100) (lf 1117009264881107028) (lf 1071957873766760504) (lf 7158066364012550996100)) (node (lf 1351106279510409228) (lf 864790092957876276) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 13893198023) (lf 1117019159881777254) (lf 13893198023) (lf 13893198023)) (node (lf 3260685) (lf 855758701360300040) (lf 3260685) (lf 3260685))) (node (node (lf 647199) (lf 864776897476165660) (lf 647199) (lf 647199)) (node (lf 12550824083) (lf 1080980466318344246) (lf 12550824083) (lf 12550824083)) (node (lf 14698569931) (lf 137998642053140) (lf 14698569931) (lf 14698569931)) (node (lf 3547567) (lf 7231952416195958210572) (lf 3547567) (lf 3547567))) (node (node (lf 1237015) (lf 14630469686) (lf 1237015) (lf 1237015)) (node (lf 864796144299262110) (lf 8043681241621995257920) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 66527500738633) (lf 1130507971215212582) (lf 66527500738633) (lf 66527500738633)) (node (lf 3375481) (lf 882787994900365334) (lf 3375481) (lf 3375481))) (node (node (lf 4362346513) (lf 15301853284) (lf 4362346513) (lf 4362346513)) (node (lf 127007486173379) (lf 9150548943038434689100) (lf 127007486173379) (lf 127007486173379)) (node (lf 2056439) (lf 138004682096720) (lf 2056439) (lf 2056439)) (node (lf 94567329153068) (lf 101162049536032) (lf 94567329153068) (lf 94567329153068)))) (node (node (node (lf 11074117765) (lf 126452293746699) (lf 107759119499332) (lf 11074117765)) (node (lf 1433647) (lf 963869283418030132) (lf 1433647) (lf 1433647)) (node (lf 14698586323) (lf 1130500272620437512) (lf 14698586323) (lf 14698586323)) (node (lf 3440925) (lf 5682263784414951669772) (lf 3440925) (lf 3440925))) (node (node (lf 7600842271574581133446) (lf 8043744272225569259548) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 34638441930791) (lf 126450951569462) (lf 34638441930791) (lf 34638441930791)) (node (lf 15504023779) (lf 134700241584150) (lf 15504023779) (lf 15504023779)) (node (lf 3293521) (lf 675621314945531924) (lf 3293521) (lf 3293521))) (node (node (lf 3825475593) (lf 116561118134336) (lf 3825475593) (lf 3825475593)) (node (lf 4765294659) (lf 9150566950839874437184) (lf 4765294659) (lf 4765294659)) (node (lf 1080994217999302828) (lf 138000118448170) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 85765531074571) (lf 6494019608349008805910) (lf 85765531074571) (lf 85765531074571))) (node (node (lf 1351717) (lf 1080958476085542956) (lf 1351717) (lf 1351717)) (node (lf 44535120437257) (lf 963886876946251860) (lf 44535120437257) (lf 44535120437257)) (node (lf 8523817079) (lf 6493920521460625080328) (lf 8523817079) (lf 8523817079)) (node (lf 116553870131211) (lf 792723701350400036) (lf 116553870131211) (lf 116553870131211)))) (node (node (node (lf 900799099506311300) (lf 116558702215196) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12819226795) (lf 900822184887795766) (lf 12819226795) (lf 12819226795)) (node (lf 117112149942421) (lf 1130485979237498892) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260715) (lf 6493929530858903093260) (lf 3260715) (lf 3260715))) (node (node (lf 1204243) (lf 11543167020) (lf 1204243) (lf 1204243)) (node (lf 12886417588) (lf 9150449853951027707962) (lf 12886417588) (lf 12886417588)) (node (lf 1099008066820260036) (lf 137999715434528) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3473755) (lf 891794094777696276) (lf 3473755) (lf 3473755))) (node (node (lf 120409073868947) (lf 136352864600136) (lf 120409073868947) (lf 120409073868947)) (node (lf 55531042054213) (lf 918844283602698312) (lf 55531042054213) (lf 55531042054213)) (node (lf 131957436235950) (lf 1103490772705525816) (lf 131957436235950) (lf 131957436235950)) (node (lf 11543085067) (lf 7305793441184017317910) (lf 11543085067) (lf 11543085067))) (node (node (lf 1026919682631049348) (lf 954857686116761644) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 99740291233317385855918090) (lf 1080980467258097748) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 136905708437688) (lf 7453160220494521352200) (lf 136905708437688) (lf 136905708437688)) (node (lf 954868679756480523) (lf 8781478932684030279718) (lf 954868679756480523) (lf 954868679756480523))))) (node (node (node (node (lf 1335429) (lf 1080973869248479243) (lf 7453340390867895566392) (lf 1335429)) (node (lf 783720904639398026) (lf 954862082686631988) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 129756131049668) (lf 1117012562409242714) (lf 129756131049668) (lf 129756131049668)) (node (lf 3350935) (lf 7305658325498614562824) (lf 3350935) (lf 3350935))) (node (node (lf 95118293082253) (lf 1116978477548355612) (lf 95118293082253) (lf 95118293082253)) (node (lf 1080969475564880044) (lf 918844280247222326) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 2040023) (lf 137998641659924) (lf 2040023) (lf 2040023)) (node (lf 3408183) (lf 76971182915596) (lf 3408183) (lf 3408183))) (node (node (lf 117108525670547) (lf 125356405981236) (lf 117108525670547) (lf 117108525670547)) (node (lf 35738356244535) (lf 1035930175990972474) (lf 35738356244535) (lf 35738356244535)) (node (lf 1071983720075411622) (lf 1130512369127571492) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3506539) (lf 882786897804951572) (lf 3506539) (lf 3506539))) (node (node (lf 2214846487) (lf 136353804124246) (lf 2214846487) (lf 2214846487)) (node (lf 8412670172895966150788) (lf 1035937873914544200) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 974947) (lf 138001997496390) (lf 974947) (lf 974947)) (node (lf 16107044875) (lf 7305676349792728727578) (lf 16107044875) (lf 16107044875)))) (node (node (node (lf 2483101701) (lf 1026938369496236043) (lf 8781532989073698357310) (lf 2483101701)) (node (lf 95119232770189) (lf 9150485879449511854132) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714439) (lf 1117024657439916144) (lf 16040714439) (lf 16040714439)) (node (lf 3211535) (lf 7453367386077380771848) (lf 3211535) (lf 3211535))) (node (node (lf 1302673) (lf 8412616103305648078876) (lf 1302673) (lf 1302673)) (node (lf 1387139475112869908) (lf 1026938369496236086) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1794263) (lf 1130488178931875862) (lf 1794263) (lf 1794263)) (node (lf 3227975) (lf 7453340366678639755276) (lf 3227975) (lf 3227975))) (node (node (lf 963857191810515078) (lf 16107044918) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 35738356162593) (lf 900825487046672448) (lf 35738356162593) (lf 35738356162593)) (node (lf 13282196226605860028488) (lf 134701315129382) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3506553) (lf 82470351667222) (lf 3506553) (lf 3506553))) (node (node (lf 2885984291) (lf 15436071014) (lf 2885984291) (lf 2885984291)) (node (lf 8486430125394151096454) (lf 1026932872340865100) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2056419) (lf 5682227753418909384712) (lf 2056419) (lf 2056419)) (node (lf 918833289358835764) (lf 909834881834975264) (lf 918833289358835764) (lf 918833289358835764)))) (node (node (node (lf 13221798021) (lf 1117024657037197323) (lf 108858631127110) (lf 13221798021)) (node (lf 7449485359) (lf 8412697181293080428596) (lf 7449485359) (lf 7449485359)) (node (lf 14430134467) (lf 1103489669972656136) (lf 14430134467) (lf 14430134467)) (node (lf 3277089) (lf 6272559594774731063308) (lf 3277089) (lf 3277089))) (node (node (lf 3288473613) (lf 8855419025868775440412) (lf 3288473613) (lf 3288473613)) (node (lf 93696104730989123407855638) (lf 8456585270) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15504007331) (lf 1130494776270176282) (lf 15504007331) (lf 15504007331)) (node (lf 3424597) (lf 7010456383720266088468) (lf 3424597) (lf 3424597))) (node (node (lf 50031738724379) (lf 126456722931776) (lf 50031738724379) (lf 50031738724379)) (node (lf 13624713411) (lf 1035933474525855808) (lf 13624713411) (lf 13624713411)) (node (lf 62129856929871) (lf 1130507971886301232) (lf 62129856929871) (lf 62129856929871)) (node (lf 918820090991050763) (lf 7231916392896497319958) (lf 918820090991050763) (lf 918820090991050763))) (node (node (lf 99517413499043) (lf 9150422824656682041388) (lf 99517413499043) (lf 99517413499043)) (node (lf 13490512069) (lf 8855419056655101018196) (lf 13490512069) (lf 13490512069)) (node (lf 8523800663) (lf 7305577260705321746440) (lf 8523800663) (lf 8523800663)) (node (lf 9329000502) (lf 8781505953182282924068) (lf 9329000502) (lf 9329000502)))) (node (node (node (lf 109960827576452) (lf 136349911810076) (lf 109960827576452) (lf 109960827576452)) (node (lf 16040583343) (lf 981886979388424246) (lf 16040583343) (lf 16040583343)) (node (lf 1540295949585891398) (lf 1130494775330652172) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 3457325) (lf 7453160222693544607756) (lf 3457325) (lf 3457325))) (node (node (lf 10134659219) (lf 116559775957036) (lf 10134659219) (lf 10134659219)) (node (lf 16644571321) (lf 900822188511789114) (lf 16644571321) (lf 16644571321)) (node (lf 1099008066820014244) (lf 134702522892320) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3375461) (lf 1071938082556870676) (lf 3375461) (lf 3375461))) (node (node (lf 8043618171440365453450) (lf 119860458373196) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 117111747289283) (lf 8855392028460266979400) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407076245678) (lf 134702523285560) (lf 131407076245678) (lf 131407076245678)) (node (lf 442379) (lf 891795194960723990) (lf 442379) (lf 442379))) (node (node (lf 10847144912193109417990) (lf 8855401020266358947884) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 981897982156300482) (lf 8855419057754612645974) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 2007277) (lf 693629111553441800) (lf 2007277) (lf 2007277)) (node (lf 1035933474257109003) (lf 8781541983078813581350) (lf 1035933474257109003) (lf 1035933474257109003)))))) (node (node (node (node (node (lf 548869) (lf 105562176995392) (lf 7453313361573549899818) (lf 548869)) (node (lf 126455515504774) (lf 1026915281496997932) (lf 126455515504774) (lf 126455515504774)) (node (lf 981897982089117834) (lf 8855473100950141190230) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1040497) (lf 855758700152094728) (lf 1040497) (lf 1040497))) (node (node (lf 614411) (lf 7084360458003596869660) (lf 614411) (lf 614411)) (node (lf 11216124826914795126800) (lf 1116994970222805046) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14430134423) (lf 1130507969470382092) (lf 14430134423) (lf 14430134423)) (node (lf 3244337) (lf 7010456379322219577356) (lf 3244337) (lf 3244337))) (node (node (lf 12013723795) (lf 131952938975276) (lf 12013723795) (lf 12013723795)) (node (lf 1414164371814629402) (lf 8855392020763685584954) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 61029808136231) (lf 138002265882656) (lf 61029808136231) (lf 61029808136231)) (node (lf 3539301) (lf 738671709728833556) (lf 3539301) (lf 3539301))) (node (node (lf 15944730714125) (lf 117661971955796) (lf 15944730714125) (lf 15944730714125)) (node (lf 112713432342661) (lf 9150548940839411433544) (lf 112713432342661) (lf 112713432342661)) (node (lf 7584210993) (lf 138001460625470) (lf 7584210993) (lf 7584210993)) (node (lf 13422911560) (lf 82470352060438) (lf 13422911560) (lf 13422911560)))) (node (node (node (lf 1597575) (lf 1035940071326973963) (lf 882806689014251576) (lf 1597575)) (node (lf 26941055131685) (lf 1080962874132054068) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 1035953265735155812) (lf 1695823) (lf 1695823)) (node (lf 3211529) (lf 7231952413996934955016) (lf 3211529) (lf 3211529))) (node (node (lf 6346382602072256233604) (lf 837755299711893532) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3691421747) (lf 109959619084342) (lf 3691421747) (lf 3691421747)) (node (lf 2040009) (lf 1130500273425743892) (lf 2040009) (lf 2040009)) (node (lf 3440955) (lf 7453250294686092181516) (lf 3440955) (lf 3440955))) (node (node (lf 117110136283269) (lf 12080627764) (lf 117110136283269) (lf 117110136283269)) (node (lf 96114251527134608856825886) (lf 102263037968442) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 66527500755045) (lf 1130534359360454692) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359091) (lf 81370840432660) (lf 3359091) (lf 3359091))) (node (node (lf 10671579287) (lf 131956025983066) (lf 10671579287) (lf 10671579287)) (node (lf 98531217785703672605851654) (lf 1080973870188331080) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 679987) (lf 138002265931850) (lf 679987) (lf 679987)) (node (lf 1138814) (lf 90166933094432) (lf 1138814) (lf 1138814)))) (node (node (node (lf 4630683653) (lf 1035953265466703883) (lf 104460584615998) (lf 4630683653)) (node (lf 130304007577741) (lf 8412670159695316156468) (lf 130304007577741) (lf 130304007577741)) (node (lf 12396716465226540220432) (lf 1130488177992351752) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 3227927) (lf 8781541966586139164680) (lf 3227927) (lf 3227927))) (node (node (lf 1695883) (lf 8855355975473992138780) (lf 1695883) (lf 1695883)) (node (lf 101716973740181) (lf 119853881704502) (lf 101716973740181) (lf 101716973740181)) (node (lf 14698602703) (lf 1130496975025029142) (lf 14698602703) (lf 14698602703)) (node (lf 3375437) (lf 6272568606372032331796) (lf 3375437) (lf 3375437))) (node (node (lf 3825393685) (lf 119859250413626) (lf 3825393685) (lf 3825393685)) (node (lf 106115691389105) (lf 9150539929242110165056) (lf 106115691389105) (lf 106115691389105)) (node (lf 1630361895557480490) (lf 1103478677137915946) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3383707) (lf 7231862349700968775702) (lf 3383707) (lf 3383707))) (node (node (lf 15235063971) (lf 16107159664) (lf 15235063971) (lf 15235063971)) (node (lf 44535120453701) (lf 9150666036628746534988) (lf 44535120453701) (lf 44535120453701)) (node (lf 1728691) (lf 7231754255613330292744) (lf 1728691) (lf 1728691)) (node (lf 981883684142137396) (lf 111057654333472) (lf 981883684142137396) (lf 981883684142137396)))) (node (node (node (lf 1122439) (lf 94568469331996) (lf 1122439) (lf 1122439)) (node (lf 7449468967) (lf 1026919679543509044) (lf 7449468967) (lf 7449468967)) (node (lf 186922681647172) (lf 134699301863432) (lf 186922681647172) (lf 186922681647172)) (node (lf 3162407) (lf 7305577262904345001996) (lf 3162407) (lf 3162407))) (node (node (lf 3288604689) (lf 1080949679992946716) (lf 3288604689) (lf 3288604689)) (node (lf 4362543159) (lf 7822284280641524072506) (lf 4362543159) (lf 4362543159)) (node (lf 1603338648727339076) (lf 1130511268944838682) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3408215) (lf 8781343814799604269076) (lf 3408215) (lf 3408215))) (node (node (lf 85232590957989897410068490) (lf 112163608428616) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15235342531) (lf 105561572851776) (lf 15235342531) (lf 15235342531)) (node (lf 69826438324327) (lf 138000521101360) (lf 69826438324327) (lf 69826438324327)) (node (lf 85769020735495) (lf 7453313350578433622038) (lf 85769020735495) (lf 85769020735495))) (node (node (lf 125905692565637) (lf 9150449846254446313516) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663051) (lf 1035944469642133588) (lf 1663051) (lf 1663051)) (node (lf 16712130775) (lf 6051207670890045292552) (lf 16712130775) (lf 16712130775)) (node (lf 981886982408585274) (lf 6789194543922755797030) (lf 981886982408585274) (lf 981886982408585274))))) (node (node (node (node (lf 286739) (lf 954873081225707592) (lf 882798992432857130) (lf 286739)) (node (lf 58827831894059) (lf 1080958476085968940) (lf 58827831894059) (lf 58827831894059)) (node (lf 42336231399437) (lf 9150666042126304673878) (lf 42336231399437) (lf 42336231399437)) (node (lf 925761) (lf 74773770272776) (lf 925761) (lf 925761))) (node (node (lf 1663115) (lf 810733703289798684) (lf 1663115) (lf 1663115)) (node (lf 132503030849709) (lf 963875879145439286) (lf 132503030849709) (lf 132503030849709)) (node (lf 16577650887) (lf 137998105182220) (lf 16577650887) (lf 16577650887)) (node (lf 3375413) (lf 693631313797922828) (lf 3375413) (lf 3375413))) (node (node (lf 7748434236364146507923) (lf 102266661453876) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015911211163) (lf 963872583295090746) (lf 105015911211163) (lf 105015911211163)) (node (lf 127008828350631) (lf 138004682096672) (lf 127008828350631) (lf 127008828350631)) (node (lf 3228009) (lf 7231952420594004721684) (lf 3228009) (lf 3228009))) (node (node (lf 86321998758028) (lf 131955623329876) (lf 86321998758028) (lf 86321998758028)) (node (lf 117111747289221) (lf 9150566955237920948296) (lf 117111747289221) (lf 117111747289221)) (node (lf 7583965233) (lf 1130512371275055172) (lf 7583965233) (lf 7583965233)) (node (lf 15301640203) (lf 855768595756744730) (lf 15301640203) (lf 15301640203)))) (node (node (node (lf 1335443) (lf 1035944469373550603) (lf 8781541992974418231352) (lf 1335443)) (node (lf 1351106279510458404) (lf 837768495193604148) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5302214727) (lf 126452293779558) (lf 5302214727) (lf 5302214727)) (node (lf 3178765) (lf 8781478916191355863048) (lf 3178765) (lf 3178765))) (node (node (lf 7527046286980775231620) (lf 7379562406379015110684) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12148170915) (lf 112158642372662) (lf 12148170915) (lf 12148170915)) (node (lf 190221619183642) (lf 1130512368053829652) (lf 190221619183642) (lf 190221619183642)) (node (lf 3277119) (lf 792710505600253964) (lf 3277119) (lf 3277119))) (node (node (lf 954862087049461892) (lf 13690830902) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 864796144299262110) (lf 7527172407557188288576) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 66527500755017) (lf 1130500274633703462) (lf 66527500755017) (lf 66527500755017)) (node (lf 3506547) (lf 792716001010778134) (lf 3506547) (lf 3506547))) (node (node (lf 1302679) (lf 15301689444) (lf 1302679) (lf 1302679)) (node (lf 127007486189767) (lf 8855392030659290234956) (lf 127007486189767) (lf 127007486189767)) (node (lf 2007267) (lf 16442523728) (lf 2007267) (lf 2007267)) (node (lf 1035922479140667403) (lf 882806686598234144) (lf 1035922479140667403) (lf 1035922479140667403)))) (node (node (node (lf 11074084997) (lf 126450951569419) (lf 891820483728162884) (lf 11074084997)) (node (lf 1062946280693907596) (lf 9150539922645040398388) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5839167571) (lf 1130494775062216712) (lf 5839167571) (lf 5839167571)) (node (lf 3195163) (lf 1071931485487497224) (lf 3195163) (lf 3195163))) (node (node (lf 1433759) (lf 954848890023739420) (lf 1433759) (lf 1433759)) (node (lf 1098979476296319124) (lf 1035953265466703926) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6913040483) (lf 1130512368188047382) (lf 6913040483) (lf 6913040483)) (node (lf 3178833) (lf 7231799298206673846292) (lf 3178833) (lf 3178833))) (node (node (lf 2214764553) (lf 136351925076026) (lf 2214764553) (lf 2214764553)) (node (lf 106115624272048) (lf 8486484164185122619456) (lf 106115624272048) (lf 106115624272048)) (node (lf 15906676941) (lf 1130511270018580522) (lf 15906676941) (lf 15906676941)) (node (lf 10470121500) (lf 7305658333195195957270) (lf 10470121500) (lf 10470121500))) (node (node (lf 12013887651) (lf 837764092583657516) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453641) (lf 963886875604074580) (lf 44535120453641) (lf 44535120453641)) (node (lf 2007253) (lf 5534689829625983565832) (lf 2007253) (lf 2007253)) (node (lf 98965375664180) (lf 765702103586127908) (lf 98965375664180) (lf 98965375664180)))) (node (node (node (lf 1122313) (lf 105563585773596) (lf 1122313) (lf 1122313)) (node (lf 12819243183) (lf 1080962875072053300) (lf 12819243183) (lf 12819243183)) (node (lf 186922681532436) (lf 1130534357481406472) (lf 186922681532436) (lf 186922681532436)) (node (lf 3309863) (lf 8781316788803793485836) (lf 3309863) (lf 3309863))) (node (node (lf 11879456909) (lf 1080949680932519964) (lf 11879456909) (lf 11879456909)) (node (lf 8120639541) (lf 8486367067296275890234) (lf 8120639541) (lf 8120639541)) (node (lf 130307497681061) (lf 137999044902938) (lf 130307497681061) (lf 130307497681061)) (node (lf 3359067) (lf 828743699054985236) (lf 3359067) (lf 3359067))) (node (node (lf 102814874558611) (lf 125357748158536) (lf 102814874558611) (lf 102814874558611)) (node (lf 1613893) (lf 8043699260418551283784) (lf 1613893) (lf 1613893)) (node (lf 132507192058063) (lf 1103486374658949176) (lf 132507192058063) (lf 132507192058063)) (node (lf 85771236130844) (lf 7231979443291280621590) (lf 85771236130844) (lf 85771236130844))) (node (node (lf 1026915284114751620) (lf 900814491930394668) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979607107) (lf 1117009263874359380) (lf 58829979607107) (lf 58829979607107)) (node (lf 8121032761) (lf 7010438362724686807048) (lf 8121032761) (lf 8121032761)) (node (lf 900825487650652224) (lf 7453313359374526644262) (lf 900825487650652224) (lf 900825487650652224))))) (node (node (node (node (lf 1106053) (lf 1026930672914726923) (lf 8781505959779352690736) (lf 1106053)) (node (lf 90068884532267569981440010) (lf 1080958477025542188) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 112713566560397) (lf 8855473103149164445786) (lf 112713566560397) (lf 112713566560397)) (node (lf 3227907) (lf 7231862342004387381256) (lf 3227907) (lf 3227907))) (node (node (lf 81000833945388945089052676) (lf 954848888547098652) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 132503030833297) (lf 105560230330422) (lf 132503030833297) (lf 132503030833297)) (node (lf 1761493) (lf 1130485979774369812) (lf 1761493) (lf 1761493)) (node (lf 3506485) (lf 882782497342226444) (lf 3506485) (lf 3506485))) (node (node (lf 5704687637) (lf 116560312827956) (lf 5704687637) (lf 5704687637)) (node (lf 1126004372998013082) (lf 981886981804605498) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 135805189808295) (lf 1130500274499485732) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391851) (lf 7231979442191768993812) (lf 3391851) (lf 3391851))) (node (node (lf 10537304204) (lf 125358687682646) (lf 10537304204) (lf 10537304204)) (node (lf 7822338331541218279556) (lf 1026930674659786824) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 132507124990128) (lf 1130534361507938372) (lf 132507124990128) (lf 132507124990128)) (node (lf 1138794) (lf 84667764310042) (lf 1138794) (lf 1138794)))) (node (node (node (lf 1089541) (lf 1117009265149542484) (lf 7305793463174249873470) (lf 1089541)) (node (lf 97318390292645) (lf 7527172400960118521908) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695947) (lf 1117024657037197418) (lf 1695947) (lf 1695947)) (node (lf 3293453) (lf 855758702970912776) (lf 3293453) (lf 3293453))) (node (node (lf 81605370723245044590002182) (lf 864776898818342940) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1482805) (lf 1117009263874179126) (lf 1482805) (lf 1482805)) (node (lf 14698569883) (lf 134700107366420) (lf 14698569883) (lf 14698569883)) (node (lf 3195205) (lf 7453313345080875483148) (lf 3195205) (lf 3195205))) (node (node (lf 5838921751) (lf 15301640246) (lf 5838921751) (lf 5838921751)) (node (lf 105565935485086) (lf 8412616123096857378880) (lf 105565935485086) (lf 105565935485086)) (node (lf 66528037642313) (lf 1130511269750145062) (lf 66528037642313) (lf 66528037642313)) (node (lf 3408249) (lf 891795194289324054) (lf 3408249) (lf 3408249))) (node (node (lf 10625612834976808796176) (lf 15435907174) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 127008023044291) (lf 963882478899740748) (lf 127008023044291) (lf 127008023044291)) (node (lf 2023651) (lf 134706147213416) (lf 2023651) (lf 2023651)) (node (lf 98965375074356) (lf 1071957873766367264) (lf 98965375074356) (lf 98965375074356)))) (node (node (node (lf 13221601413) (lf 131948912394251) (lf 1071964470836527172) (lf 13221601413)) (node (lf 3288719403) (lf 8855401024664405458996) (lf 3288719403) (lf 3288719403)) (node (lf 14295916739) (lf 1103483072902791176) (lf 14295916739) (lf 14295916739)) (node (lf 3522845) (lf 666609712812425228) (lf 3522845) (lf 3522845))) (node (node (lf 1187857) (lf 8855401011470265925660) (lf 1187857) (lf 1187857)) (node (lf 34638441930775) (lf 1080990361923141686) (lf 34638441930775) (lf 34638441930775)) (node (lf 15369789635) (lf 1130534358420930582) (lf 15369789635) (lf 15369789635)) (node (lf 3342673) (lf 6125012668180596998164) (lf 3342673) (lf 3342673))) (node (node (lf 1261038683465875464) (lf 117660629778496) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 5033730115) (lf 981890280339488832) (lf 5033730115) (lf 5033730115)) (node (lf 1957999) (lf 138000118644778) (lf 1957999) (lf 1957999)) (node (lf 864776894657298439) (lf 7231889371298733047830) (lf 864776894657298439) (lf 864776894657298439))) (node (node (lf 55528894341157) (lf 1116987273641377836) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729259970569) (lf 8412697198885266473044) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121147495) (lf 6789068426640514777096) (lf 8121147495) (lf 8121147495)) (node (lf 116557561364534) (lf 7453313358275015016484) (lf 116557561364534) (lf 116557561364534)))) (node (node (node (lf 900799099506311300) (lf 119857237147676) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040452267) (lf 918836583665713206) (lf 16040452267) (lf 16040452267)) (node (lf 14295802005) (lf 1130488178260787212) (lf 14295802005) (lf 14295802005)) (node (lf 3309867) (lf 6789077436038792790028) (lf 3309867) (lf 3309867))) (node (node (lf 1543675923) (lf 102266124582956) (lf 1543675923) (lf 1543675923)) (node (lf 136352328261812) (lf 864793391492759610) (lf 136352328261812) (lf 136352328261812)) (node (lf 1099008066820260004) (lf 137999849668640) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3490139) (lf 909808493555613716) (lf 3490139) (lf 3490139))) (node (node (lf 6862900449933387776138) (lf 13422805064) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 55531042086981) (lf 7896161336625625464904) (lf 55531042086981) (lf 55531042086981)) (node (lf 1080995317645164718) (lf 1130512370469748792) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 11543863340) (lf 7453367393773962166294) (lf 11543863340) (lf 11543863340))) (node (node (lf 1368103) (lf 8855392013067104190508) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385788735498) (lf 1117009264277127252) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056411) (lf 675614716265152520) (lf 2056411) (lf 2056411)) (node (lf 963875879145439243) (lf 7453340380972290916390) (lf 963875879145439243) (lf 963875879145439243))))) (node (node (node (node (lf 1597573) (lf 1117002667811340360) (lf 855785089639366712) (lf 1597573)) (node (lf 837765199746654346) (lf 963869282075590708) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 112713499443340) (lf 119855224012890) (lf 112713499443340) (lf 112713499443340)) (node (lf 3449251) (lf 8781397851398063046664) (lf 3449251) (lf 3449251))) (node (node (lf 112710479126669) (lf 85770363125788) (lf 112710479126669) (lf 112710479126669)) (node (lf 1080961229026328720) (lf 954873077803057206) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16711868617) (lf 1103472078591655956) (lf 16711868617) (lf 16711868617)) (node (lf 3424567) (lf 7010501415318493364236) (lf 3424567) (lf 3424567))) (node (node (lf 117110136283283) (lf 126455917625396) (lf 117110136283283) (lf 117110136283283)) (node (lf 69823350956091) (lf 8855473085556978401338) (lf 69823350956091) (lf 69823350956091)) (node (lf 1108012517094375590) (lf 1130514568150859812) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3539307) (lf 891794095449096212) (lf 3539307) (lf 3539307))) (node (node (lf 4228128799) (lf 14362329174) (lf 4228128799) (lf 4228128799)) (node (lf 8412670172896167501956) (lf 1080973869248757832) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 974931) (lf 134703462809670) (lf 974931) (lf 974931)) (node (lf 16643981323) (lf 7453250302382673575962) (lf 16643981323) (lf 16643981323)))) (node (node (node (lf 4630585349) (lf 1117010364392734806) (lf 891817185193279550) (lf 4630585349)) (node (lf 130303739125925) (lf 900818889976905780) (lf 130303739125925) (lf 130303739125925)) (node (lf 1958095) (lf 1130480481410842632) (lf 1958095) (lf 1958095)) (node (lf 3244303) (lf 882780299124572168) (lf 3244303) (lf 3244303))) (node (node (lf 1433745) (lf 8486403079600620503068) (lf 1433745) (lf 1433745)) (node (lf 11363446580124630417428) (lf 1117010363385823286) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1794255) (lf 137998775877654) (lf 1794255) (lf 1794255)) (node (lf 3293511) (lf 1071933684510752780) (lf 3293511) (lf 3293511))) (node (node (lf 117657878806662) (lf 16643981366) (lf 117657878806662) (lf 117657878806662)) (node (lf 4362592305) (lf 7896125303430559924288) (lf 4362592305) (lf 4362592305)) (node (lf 61030076604459) (lf 137999850012710) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539321) (lf 1071939182068498454) (lf 3539321) (lf 3539321))) (node (node (lf 2886000675) (lf 16107044970) (lf 2886000675) (lf 2886000675)) (node (lf 8486466154191170060422) (lf 9150611993433217990732) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056403) (lf 630578716770140168) (lf 2056403) (lf 2056403)) (node (lf 954862082686615563) (lf 107757508788256) (lf 954862082686615563) (lf 954862082686615563)))) (node (node (node (lf 73735) (lf 131949851967499) (lf 1071965570348154950) (lf 73735)) (node (lf 3154468903) (lf 981883681927544884) (lf 3154468903) (lf 3154468903)) (node (lf 14430134419) (lf 1130511267736879112) (lf 14430134419) (lf 14430134419)) (node (lf 3326241) (lf 6493920523659648335884) (lf 3326241) (lf 3326241))) (node (node (lf 5435957261) (lf 9150611967044938924060) (lf 5435957261) (lf 5435957261)) (node (lf 1515577) (lf 1117024657037197366) (lf 1515577) (lf 1515577)) (node (lf 1035953273856082082) (lf 1130496975293464602) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3473749) (lf 7231817312605183361044) (lf 3473749) (lf 3473749))) (node (node (lf 50031738740763) (lf 12885770304) (lf 50031738740763) (lf 50031738740763)) (node (lf 14161584323) (lf 8855473088855513284672) (lf 14161584323) (lf 14161584323)) (node (lf 62129856929839) (lf 1103489672657010736) (lf 62129856929839) (lf 62129856929839)) (node (lf 954848888546885643) (lf 792716004769005590) (lf 954848888546885643) (lf 954848888546885643))) (node (node (lf 125905692565667) (lf 837764097147093036) (lf 125905692565667) (lf 125905692565667)) (node (lf 110514274869385) (lf 9150566961834990714964) (lf 110514274869385) (lf 110514274869385)) (node (lf 8523800631) (lf 666607517010395144) (lf 8523800631) (lf 8523800631)) (node (lf 136348502523958) (lf 882795693897973796) (lf 136348502523958) (lf 136348502523958)))) (node (node (node (lf 1138699) (lf 10470015004) (lf 1138699) (lf 1138699)) (node (lf 8781505959783715651750) (lf 1026922976333217846) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1540295949585891350) (lf 1130496974353940492) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 3506477) (lf 675616915288408076) (lf 3506477) (lf 3506477))) (node (node (lf 10403094675) (lf 119858310889516) (lf 10403094675) (lf 10403094675)) (node (lf 136352328261812) (lf 8486421110491804434490) (lf 136352328261812) (lf 136352328261812)) (node (lf 1892455) (lf 138001057775648) (lf 1892455) (lf 1892455)) (node (lf 3391845) (lf 6272631656766815633428) (lf 3391845) (lf 3391845))) (node (node (lf 8043618172539877081226) (lf 125358016593996) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 125907840311491) (lf 9150539933640156676168) (lf 125907840311491) (lf 125907840311491)) (node (lf 1974385) (lf 1130534360702631992) (lf 1974385) (lf 1974385)) (node (lf 1138742) (lf 891795196571336726) (lf 1138742) (lf 1138742))) (node (node (lf 88859811120685952352403462) (lf 9150548925446248644652) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8043708269824413548682) (lf 981902374967394390) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16779215084) (lf 738665108095631368) (lf 16779215084) (lf 16779215084)) (node (lf 105562445267008) (lf 909818391173873702) (lf 105562445267008) (lf 105562445267008)))))))
set_option maxRecDepth 524288 in
private def p33234 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x156460f519380aa029a8c8c7430ce1453e8a7866aa31f018c8b451638876458a506c55b1831282e69d8c6522d2038c8464a09941228342ad8a0aa31b066c0c2918b816e025c8c4c63b0e8218ba8c3c0890096029a8c2c5f91642156c58e51838bf217dc60b8b1f02ba23928c0c06900ea45fe025804d032945f601c861b00e207ec31280130c261ae41d35149886210cc6cc461d8d8202dc30e86448c37199c33786130c36189435f9148a2f718fc05b5179a28609742fc85f7228a337c6a88d5518a210cc2c48c17163e057c8bbc0b70c7618fc30986190c4a1af48a4d14900e145d605b83a70c7e45ce39986bca2e308f410f516f80c6019469c516d886e132a8b5c1b9044545a60df81faa2cf35848b2c50706b20eaa8b1c5f722b54586865827522bf00bc111515d84ea088a8adc495099545662fb8431086643d66b190911ac1283e04590f49417282c5078567142d25364df820d1299452e075842d22950a2614480b6a29b45348abc42d18d145560268072a2a72dac5b1856716bd45464af89650ab62582323c647229f1ccc31f514d84ba450c634914b816e1624144c64305121a2e30d868aa293001c1d351478a7e33428a2c083010a337a8a1c0eb01c631a28a0c279227f01ac10046518e42194289ec279223544ee2fc820d12a2159c4a44903920a242c2b38902a273083c89bc279057317e415c50f98bf20d1c198420fa1f217e41078d6d222309bc15cc1b10671083e8888d450572022410782250bf617e4140824d04ea088c017911319e2020c89b913501ce343a89bc5f904ea0ae40448223004a438c21381b101a944d612c80630bf244d2888c1b1222144d6879833b0661447613c8338a21b443433351119a1e44740659111226a31ba888d11d0196444289ac2b900aa44ce8718072a2631d04333511d85720154871911d20f231ba15cc20f0bf60ae404680c32266094215cc20f225a343c2fd82b904a244cc0d68cd70292050c8985133841e44b4687826f0bf20cd41a38d7f02a20554898ccbb18de0164849512f8e86193a15cc20f225a09bc2fc82370446007401782b903620cd215cd1131a4e083c89685c10b5a0d1c6bf82cd1926343c6788193030a21a415c8129197544b62fd85f9049e094c0468275225144ae12991298386088a893c58d1b7144963a086b8a1cf1d0c31e420f841e35fc68790e7035a052c66b50e7841e343c8738d7f02a2055465d8c6f009a01cc869c5f921a5448e2fc85f72243022c0bd50eda1da06140448c92a23f17e4198910f867209bc1a8420f841e019c0658c6f223a343a107c5f9221e083c6b68347066a445e05e829a841f44246ac820f044e349c1148c93221e343c88b8c6f223b446c0d69118a23717e419c51198292335a88bc055222b03b403951138352432a887c20f2212356405f80cf04de35b411382291a4e324c02a8d0f221e44460a781491976441c66b510f80e631ba324c6490e4219b2886c7410c49442e3a38726a21317e40fac08d03e943f604790848ee7186c337420f9216083c30488f88ee3012c03947178e8a1c5a107c77319ae083c6bf814b1a1d083e19d89050bf223dc3bb90fd1ab2083c3b8877521f20d1c6b690ef1b691dce2fc88f70eee1dcc2fb88ff035a43d4678815d10ce0644883c0fd027544162fc910384de0ce2880c66f016e186c32150ff8bf20cc287ac5f90bee43d287ec5f903eb09d410f41ed83da00740fa50fb87c6435a87ccd0f033217e42fb819b033a33c466b808b21e943de0df81f8a1eb04140bf50f3850a43c605b86830e8218ea877c5f701d60a1434186130c7602dc214842b21d143b60c08183030a32ec64990eb80a6029a874cda3212236b2873c5f90192032c19c50e59212181448550e38bf2438605e90df817e0ce286ec06b04f2436e0e08200a1b306b409d50d780ce01e286ac477025d434e05f80f106a20cd2868c01f006607aa867ca190c0e2852866c0f1053d432e2fc85f72193022c0bf43338c16285a198c333019e0cc2350c5f904fa15f406883348c47188c35050c3a1861a8a39ec1cb039a1722310c6210e79431e39b86918e8a1a4223ec5e1074611f2862c1c500691a6e3a3869aa1871d1c34750c188a211a285fc13705b91cae39585a8a17b195436ec7390db917d62e585f4a177172c2f285f5068e166285cc4af060e1aae37b86fb0d5542de36c86ef8e8e1bba85ac6f3095d187e37484ad0c3e1bca859c4af0b521bcc39c872aa16311f4857c6d90dcb1d1c37250ad8bf20c5418b82b3043942ae15e86550d271ce434950a9869a429e14c829101a9429622984aea147074413b821ca143027c0c9509f826e11fa84ec2750435426e139821ca133113c2335097803600c41cb5095862a0c6404681c304ea0872249c4950926043a849c06701e201ca848c08f086a0d8c203508f825200bc0f8508d850e422e33387410d050c662fc8318a1130ab416641c5838a071c2e4508780da10d41dd5085886e101a841c5930b364206138907f887e035283ec10308c941ee2148446a0f3019c03950778bf22c9a83ac06701e201da839c7410d9d15ee138857aa0e307a40f08034a0df1cdc37fc7450dfd41b62a985fea0d70fac2595069821a05e2833c5c30b72147c28c827b0401419622b84590069157e2ae855f016d08260e482730411) (ReplayFast.packedGroup 6 0x2da907c055047a48360e181eaa41718f405b5073816e1124839863aa41309c42c952079a920c0c6ae5205811a4552901c5f9011a08dc11052018c0a30aa8ffc0fd21b147f61818160a3f746e4319495f80d6257a8fcc085042132ae65580b6a3ef15bc8fac5fb0b2547ce86580ff032d47c61358222a2ab17e48aa46a58e8a1a928f5d0cb01fe283c8d88c97029e32fa8f4c06723d519de33b86f90c6d479e3038b66a32702240778243232545560e482730445233e0898117119d436e1368200a1a7006c025819702f932ae3908640993b02f40649154993306bc09d46218c421b824afc26d21b5252e07f893b8356432a378c7450de11e5632180b68d4733945078ccc82f717e44a589c302f60c8c49d417b8bf21e5c2fb91e70d46336450791a30352444c0bd8cbf193a006c0cb8795222a051462446a38d46479c3ca8cab05be05440aa895f141e3264623804d21a601ca655c6a30bf2252c4e1893b0556177c16e869d0e8a1a94183495f997a468c64b46a39386182435146db8e8a1b6a351d1e712be1a8c0a5814319c6468c65546a38bf2252c16f91e90d4647bc3a389c10d1e0bcc490814323db0aa415e51e799ca34045078ccd23da479a8f7c605138547b63ca81490286316c65691eb81e245528f4c5f91296270c8dd893aa3cf34041a68d5d068a257a8f1c2231a99477e19d85f923c6477c83b51e58bf22bc48f1d1e3063a0c8c5b351e395ba0c7c54b51e18c1e30e28efc321150547762fd8596a3b7182c61c51d985520aea8ebd1a91b0947566c284311b19474e04585f90442087c01780cf2195471e0dc8220a38b183461d4a0f834e283a8ddc2ab06460c1a8d8c149028a32728d6ccdf0a7e33aa869c0bd21a507de0a48c5080ff07dc03f827d057146960d48338a30f03b48c351a381fe444a875c0bd018643aa8c1d183234631cc0c18c76a34706240c28c98a307327466c818718f1452e2cd8578a277050c62150d980d2436289ad13b19f107de0d881f6a1cf0b2c0f541f783ee344e13e911a83ef184c0fb8d130332432c07f801b011617dc2fc817b00ce439a899cd07033a3342689c067033244cc00d813b1a25439e88a819683ef24143099139221207dc4814d13a34a32f40cd8cbe9207066467c819b033a337c5078cc683ef09640fb80630bee16f42da853f1206242c27f85230ab6424450546138502184a504c213016e439c3384613a27201fc031825d226e16f42da91bb01ce44d48e38a09010e02dc31d86130d9e452c29191830096013c89691091206344c8d18c7ea30744d4899c0672265452e033913300fe44dc89c801b009601348898197229617ec2de85b50b2a146c8d88ced1b62140c8c1514b81ce44e42c4914b078a11228a5c01f00ce44dc2de85b500f6030428d83bc941344d4033913900fe018c12e85f90bee282484891c507c201ec03c80bd017e03b40278335191646b419d808122952826033807f226e44e42fd85f70b7a16d429185971412474c04784070806007c1ae91150849474e6d391a10b1226e2504c0670bf617dc06080c700e6007c025804f00a244b42128405235e46b450451c7885a10c42198d9d238b17dc8abd0911b4d44d68dd913900fe45848e29157227201fc8b091bb238a039c89a8c51010a186289ac5f9011a09d410f8223044a00bc88991350106311a8e2c0e70bf247140468275044600bc0199113238e472404181491979471e2fb8427085a10c42038da6a38b471c8e284310866473c8e8c14919a1473e2fb9091239b052466751cb8bee354c8488d50a38f021489d51c581ce186489dc149198d1866031825d016e18fc30c866b0c76184c34185f922d244d427f913b238946ee03f80632272097489b85f70b7a16d48dd9143238e341c84885231a0a10cc2838791136e26f48e4855b19f244ec8ce51c780c609740438431016e18ec31f86130c321a0c33591c719f2472604682750bf2087c1129134a38f018c12e85f90a7e45a48e2c9c30ac20cc419d828aa3871ccc33551ada35a347a689c22d0452344a8ddc06700c609742fc91bb00e602f405f80ed066a44b463c8d0906764424040914b045233e28ddc01b0096013c0269113225a31e40c98cf5193a33640c3822d10cd45860d69160a3731ccc314516180d212340a047678bee31948488c6280ff44e412e91370bf246ec03f916100d206b419883390676031406982751a5604ec5078cdd19ee066c8df85f7006203f42038ca1032234ec0c1853f0ece196605b863b0c2619640db5161a26e01fc8dd8cc52372067467b407f8bf201fc041808519ba34ac0d49160a377035c0718c4f00ce46ea8dcd137198a018489c91bf04ba02dc31f86190d7a33dc03091bf0292050c6278ca100ce013403c83e107c641e469c8d37017a03046a18355237214041d551c18a7e34ea8dfc5f7086210cc8decd3b212234e2323c061016e191c09c51bb81c60374627877118f946e62fb91b788f6132a8dac0eb016d46ce3a386a2a36316242c18db0a35f140c2838da0a35b089411391091aa546ae0688338a35317dc8488d9ca34f2d943028b6696bb2d748a9856116cd46960ce81a119b1468e1138c7aa34334ec2838d98a33f1d0c318519da1e20a1a8cdc5f719ba33ac283909119d146668b18d9ca32f458c644510b8b52442c37e51958ac2)) (q (ReplayFast.packedGroup 6 0x664061805f0bee33fc90b8d571b6209841e780b723ae18fc222873308121af420183a706b236aa91dc14919a5485e02f80c301a20664193920503564514067857d09fe33fc1e891d70af215fc2248d5504c2158a8ebc5f70da61b5c39986b30d7a19141d380b706a60d6413084071aa533fe8eb8cff1a0145468a883a899ff07dc87c81ad19fe053465f51d7836244028bbc3a722a31ae4681c7410d9e11220fbc1f71a0635740d68cfb02923322681c1f701a2033c2fd8d0322b2452c6b64d03864e48140fb8d490356338418180d1019e17dc2fc8d031ac242446b1923d1ada35ae29f8601164d0fbe13083030022004c0b383ef042d340e0d58327240a45140fb8d4904c2066402f80b70c7e1ccc35e80d1018617dc6b583d11a060e9c1a98359242d340e06880cf09fe14049204b6787a2158a0fbc0d1019e07dc4a6d16b0af1158e02f91768abb18741d441f783ee0c9c89b8d010ac60c9c902913719ea07dc0d591450332017c2fc8d0f245202dc31f8cd919f20d34399830315ee2bc435e853f0ab9158e19381f7226e0cfc680455da4520344061805f0bee159c6839091080e34141a9835d074e0f2c68142018c12307a0fbc32701a2033c8b58579226e07dc100833d1b1a160c6c44201a2d60c9c06880cf0af244dc1a681f7129a481467a81ab0bf617e42b1855d19e23564686824d03820c9c06780c9040115760d58327240a45140cc805f0ab9158e0d58327240a45140cc805f1b1a1576879855d0ac62d9a4a6c0d1019e15e4141894d22a236324a6c2830bf2250c14180d1019e15e40d58327240a454490c41f7864e45ac89b834d240a17e48eb894d15e62d8c10681f6929b48142fc833d129a35328ebc327240a0344067916b0af244dc67a834d0356066402f91d7228a17e41448b6b15e62d8c2b592191b19475e19e8d8d247610b4218843323ad48ee0d58327240a45140cc805f233945268a48da3085e36b2916c1af199948ae31d80b6a39f0c9c90281f780de06bc0fb8cc6a2d717ec2cd5101835e05246664d0d867a0c0c4ed4cf5a47e096c6a64b5d87b2112254bd14519be1d160df85688ce70f3c22446378c6e099c1348d348c6f35141328d8c8ad344040fd455f99ae17dc2de85b50bf2085c58e86710a461d0c848863d19a210c405b43278e8a06bc662855f035632f404181b1199a099465f80e10b6a066406880cf00be17dc2de832723be492c2b48cd70afa13fc0fd851f19a619bc84886f919a2190c21480b68ad3157c0d58cbd01060994070819900be15a433786f90c8602dc1f68433239e33422b4c2650bf207e418e832112a10c9e3a281af198a157c0d58cbd010606c46668265197e03840cc80d1019e017c2fb832703f613fc2b4857d1992335c2838ccf2122334421880b70c7618f43a087430c5e19c467a8cc7060614fc10b45698abe06ac65e8083197e0384666819900be0a041a691e524aa335c2b48b5c8abf033c06185f9037206fc1118cc6864f017c3a281af036233340d58cbd198a32fc0708a97010609940cc80d1019e19bc33386f90e82190c341832724460d3414591e50afe157c2bc8cd6864f06bc3a28cbf01c206ac65e8083198a06c466682650332017c33786f90c8602dc33587330d5a19cc31b80d1019e17dc2de85b519ea331c0df8303064e085c2b58cd70afa147c66990910852334267ac1ab035e32f40418cbf01c2033c06185f9043e484c112924518e92a5e04182650332034406780c30bee17e48b5866f0cd61be439986430d5a02dc1928303198e088c019840719a210a466947458332033c02f814924761d14915826505b6495c67a80d9152e48b463c866b24261ccc67c86ad249133d60cc82db04ca495c02f8a97245a19bc33586f90e6618ac3568325060633d401e8d0900e20f6468652298bee10c42199228952f0b6c92b831b069a2a449268a96a4b3089410f5257835633625aec26700be038c05b863b0c7e1d0439986830cd60a2c0fd857f0ab213fc5ae525584b20344067857d0af213fc2bf81fb21160a2a915c14921ff06c46804745829248ac19d90ff1a011ca63a287290b5148ae91d814903560b6c91591df249a3362929c5f9128224a618f8928a49b0b6c132924ca4a306fc181924f844a0842926c083249e3414684819900be0394215924ca49f020c0cc805f0bee424468383ed1a120394926c0b70c7e1ccc335922ca49717dc2fc922b063a0c8458b4a918bee17e45488b5706462baa924c3030649478e06780c30bf206e40df91e2a48b00e4922524789fe15f2922c1850129490e6ac92031a4d49062be8d6ca47f098412b8d5ca47b14542be523b829233da91cc2691ab148de90285fb0afe165428a8d511ac234146c1826101c648d619e828aa467052468352318292343a917c4ff040545ae06780c30bf243dc0fc916b198d48b606780c30bf243dc0fc916b19f1453e8a781fca45717dc2fc8acd063e29f2914cd0721223412913c7210d5d33d667c920319e948960a48d00a447357416d8cc8a44317e490fc26f234944a68ef8af09a2f17e468b8d49011a44a290ec34d05fd486e138857ca433486467852038386480a64cc069193148661818d58a42f101c6b152158386093a360c6b30d81484e04485f90472087a908c6f90ca5230e30288c2a18f431c8ec5189a312) (ReplayFast.packedGroup 6 0xbc0dc81f905b604ec667526b84d20a1419e8d04867f02340fb85f70bf2087c1128d1d0c761d0434182691ac20cfc14250d5811a09a404181a300be02dc31f87330cd61af40fb85f90742198469d91a103f607f40dc801305b6088c1d58cd1019649aa330c08300be02dc31f87330d7a07dc2fb835907d2198406984cb08f60e941e78d3e8cc3023431e87430c2a18ec3a086610c4a020c02f85f9043e088c112801d005e06e40e18d11007a00540ec807101f20adc1e58ca121aa34da1f4c359011a017c05b863f0e661af40fb85f70bf2141c1d5847b0996034c11181b90ad1056e046808300be02dc0fb85f904d6480c909821f044608940dc815b25420fa46cc52a18bee347621d8c7b8912132a1f4c63d0e86185431d87410c5e020c02f8d1d191200f41f4415b8106017c05b863d0e86185431d87410c5e31ec01e8d1f1a7631f41ac815a9a3f017c283856898f718f43a186150c761d04317808300be347c63d83590072056e0ad8094a52b09a404181a300be02dc31f87330d7a07dc2fb8d531a564a7c6a8916308764a54663529f8a0e49846aa5119a52607dc6d6929f2292458c88c529f9ab202348aa8d45063618dc0d1808303ee017c2fb80b70c7618fc3a087330c4a1af46938da322c610ec66b9295899603ec16d847b0c8d349e1ac8d2722e30f3c6da4d27811a07dc02f85f70bf20e94038847b007200f42658c931a4e034c8b852438c7e1ccc3358d59011a45546a2831b0c6e07dc02f85f9248609ac0dd822303f2009401782db0276335a949c1a3010610fc94a920504f648f42bc8d51253a15fc9498d570d720f443a086cf0892355294ac5f703ee10fc265929125324a54244929da53636642148d9ca53710bc2158da6a533096c1328d2ea52b07dc948843f0346020c02f80b70c7e1ccc35e866b25264a646a8929504ee491a94cc5f7087e132c23d81a30106458c94b8d2b2516331a94bc5fb04ee452a94ac05f0bf234e46a8808d04ee088c0dc81faa52717dc0fb843f099611ec02f91cf06b20eac1d284ff079e15f413b8d54a52317dc21f928f89964a362de85b504e215f4244851ea51703ec16d8646a51317ec2fc85890b2e2cac2b38b22a50f490493152858a022c72941c5232503141c58e521384d6484a93fc1f7220949f60fb85f924db09d419c43e9a4da02541f4815b82b600522c2c0b70c761d0436783cf0b0a112293dc0c1054149e669c85011a8549de0fb85f91a6a0cd41a38cf702aa34ca93ac35d24e703bc21252718ab615848c2815d11c5363689c8d8ca4df017c6d18d97007e0f2c038420780d6081a936c039013149ae23d8140a4d30ce46c252678a0236aa932cdad0b7a16d42fc852323422c825b3c0e3085e2d9a930c42900be0d64930526380be49861e783a6a4bf15fc19f828aa4bb322c1278d0d8452343292dc47b027948be02f81b9002606fc1d3922f1a75495e113807ea48b03bc2cd523984fa0ce2918c5f9011a09dc11180330bee10e420351fd8a3e15f28e7c05f0bf2341c6a98da701c202348aa827704460f3c69d81c304ca347c05b803d0c7e46e40384cffa47a36720fbc1f7064f03840728d0883ef0c9c0d580d1019e17dc67f81f719d2424491e9238a203335c6c680fb21d30c0c0b341f7a20233fc0d58327240a45140cc80d1019e017c2fb85f9036206bc89a91fd03ee43a484891cf248a193c3a1863d246202da922c16302ca03ec1818ccc83ef47f40d781b1220233fc2fb85f9239e07dc92290912463451c8ea8303162e2c4c2b59230a48b368c8a49225885a46a20fbd1cf23fa033c068832719fe06c489a81af220207dc0d59205228a066405e805f0bee02dc31e87430c9e19c436291d1248a424492a80fb02ce0c0c9125255999a33441f783f6a48b360c1819244a3fb033c0688327247a43a28e8cd0f1b1a43b4181822502ce003c10851cd8c8a02da6b5c3030bf235aa880ccff064e034406785f7036206bc89a910121d2424491e9147029249528a3ccd708623342874c1af21d144d689a826104c6360c91e8d8ca26b48146a68d51247a475a880d135035e06c467f81ab064e48148a2819901a2033c02f85f7016e18f43a1864f0ce24734848923d239e44040b0800f01f6085c8a38cd6a203473c0d88303220234028e7c327240a473c67c51cd999e35446c180fb23f944d60d79135239a474492ad2291a1d474667f9255085a10c48d491d0a4ab36842148db48c2f1ccc30b5135835e06c41939205239a44d4926d1d724a944d60d791cd02ba060467f81f703560c9c9029145033202f4061805f0bee02dc31e87430c9e19c43629135248a42449268d0f21fe341c1f7853f07e608542048093044a02b463c524d82ba06040d781f703560c9c9029145030606140a48c9718ea464c9265245830234140c18185195e32248c990eb248a347289ac327240a44d2874ccff21d147361938cff01a2033c91e90e9a39a34126d0c5f721d12d762bc923d0afe36845ae8d9ca4ab35341318d8ca49f1024201524d998e31d466190eb248b06f49274cff99fe0c9c1d080cf019216f42da8519040d490627f8206a47700741015239864e48140d5921782f646b467843f78a7e0fda8ebc2612471446688c8d0e99ff33fc21581af2476342267fc0d1019e15e42bf857d09fe0c9c0d59205228a))) (q (q (ReplayFast.packedGroup 6 0x5546bd4b2396022c9c2b08b22963f18fc39986bd0c761d0436783cf24c2141c69785858b1211220adc215086e034c0fb85f924d2161410a843f1b1a056c21d85fb0bf214fc5938b1f163a15842c98b22963f16f42da85188b0b109c0418215087e36340ad826300be057c2c2415b842a056c90291371a99056e21f85fb02b6165c1e782151b1a10dc21d842701a6031c0ac85bd0b6a17e42918631043e0894330815f16022c1628392891a5d2c062fc9185163d198657f808300be19846b1858923392bfe12e82671a5d18c602f806f1a9234ac283917882b7034c10a81f70bf2056c90283391a99056e10a843f1b1a10dc21d842701a6031c04181f700be16f42da85230c622c0457f815b242634ac133929f120618720adc15b033631e257fc5fb012210342108afe960317e46a991a11b0a087c8c28335052a2c7a57fc5f916022c142b38afe8c63085421380d3010607dc2fc815f02ba4a2c318815b2426353419a834719f205546a5415b842a10fc6c68437084e31fc0ad8c7ca517085421f8d8d086e109c6a98d3b02b7099c0ad46318072103404b86310e861b4469b528385b6489629f8a82a3bf10ec6ce4215864e085283dc06b04da035219fcda71b6a14fc19f4d9399f2484c63c458f8b7a16d4953433f874216f42da85f9250634fa10ac1f7042a0f9c21b91df067e163c93991a90c5317ec21691711b41163e04785f7086e101c1ae90911b1e07dc20184091b2641ec6b091a9007e017c1ea80710c521ccc369858f0895364e1f39224867f477c0fb8215086e0cfc2fd8433085636d4308827b24e6452a308c08f0bee10dc203835d06a600c4013808303ee017c69f8d93037e00fc1e580710c4a1d04308801501f604ec66951df8bee07dc10a8437099611ec047840706ba0d4c201840921220cfc13081a30106017c05b863b0c7e1d0439986cf0d7a477c6c791a907aa110a939c08f0bee101c1ae8027080617ec136927301a949ae933848d199d477e02f8d37074a0f2c6c9421583ee17dc10a842709964a6c8ef84891b3148f613d923ca3bf0cfc10a929b084e0c0c218842907da477c91d827b19fd477e2fc81f7084e477c83d926b1a8a0b6c54151df863617e48ef834d15e148de19e8af0a0f716f42da82710afa4a8428f4215867e07dc2fb821520f635ac68e8d98a0f7085419f82610106068c02f80b70c761d043678683063607dc2fb8673099611ec91d8b5d254641ec9338d9922c633425aec27b0af215f45ae9236a47717dc0fb86732476132a5aec26d16b941ee2fb81f70ce6132c23d833f04c2020c0d1805f016e18f43a186710c761d043678303254606fc10b83eb24ce49ac92f85730afe41ec8ccd19919a5497e02f925ea4d7368c8b18cd6a4cf068c041928aa4bf13fc2b4523b8912368a339c43b087e368a10ac33f04c2020c0d1805f016e18fc39986bd03ee17dc10a8d6b0ce6132c23d922f24ce0ea2917c3cf1b4d19ce19f82610106068c02f80b70c7a1d0c33882151ad619cc03585570c7e1ccc35e83030bf617e40698da7079e48bc10882252476358c2cb85890c022caa91dc3cf0106068c02f80b70c761d0436780c101a60a7c3a2c57f089119ce10a83a1067e098404181a300be35ac69d91a10e8908562fd8673247608546d6843f22e309ec8a54215867e098404181a300be02dc31f87330d7a18f43a186710c9e07dc2fb83ef042a034c13d84cb08f645c41d2523b8ce60cfc13080830346017c05b863f0e6619ac31d87410d0648ec6d68d3b1ac610fc8b484ff24be15ca91dc33f04c2020c0d1805f016e18fc39986bd0c7a1d0c338864f0c761d0436786830606082c18d81f70bee0fbc93592332482132c13f847b075613fc2b9857f1ace48d46844673867e098404181a300be02dc31d87410d9e4a9413682151b5a10fc2bc857f0ce6369a10ac06b067e098404181a300be02dc31f87330d7a18f43a186710c9e18ec3a086cf060607dc2fb85f907de49041e792611a6e0e9427f840907d6103423d923b0fd608542658225018210fc0558c92a54b0e842de85b5254a36b421f92a784e247f2952c33f04c2020c0d1805f016e18fc39986bd0c7a1d0c338864f0c761d04367830307de49ac92082711b6949ae0fb805f0bee0f3c69b83a507d611ec10b84cb037e10fc6a2524183ee017c2fb9233099611ec1d584ff0afa36d2919c43f1b6934de1e78442867f068c041833f07ce34dc8aa9231246648969128da0a46710cc2158db4a2ab0f9c8e591198856355269bc5f703ee10dc265847b011e101c1ae8353004e00cc848831b00be17e488c91552462088c31b826b016e18ec31f87410e66189435e926f1a6e49ac69c4d3780be0e941d583cb0a0e34da88cc5f7086e023c203835d06a6100c20483e72396353c92083cb0d721d0436784431aa90cfe0fb929322320cfc8a4843122c648cc8a3433fa23209a40d1808303ee017c2fb80b70c7618fc3a087330d9e1af419f92051aa6435468e8d50a1ab481486a8d551a921624339524183ee017c2fb84cb08f60e941e78d54a1ab09b4902806b1aaa4904930433fa23209a40d1929502b643540d18083067e4a8e0fb85f71a3a34e219fc26900be02dc0fb85f7067e032c06984cb091249ae046863f0e6619ac31d87410d0609a40fb805f0bf2358493582250442) (ReplayFast.packedGroup 6 0x363421b8d8506b24a226bbc565240a10fc926808300be02dc31f87330d7a18f43a1864f04da01ac0ad8d030606059c00892869a0710dc644c63f0e661af431d87410d9e481492190d51aa50ff631d82150e8213fc36783fc842b18fc39986bd0c7a1d0c327926124c608546c2456583ee17e48818564969f453c05b4b1184be43da2b2c5651b0e15940ad81f70bee2c449488b4f1b3a42448b19147247646fc16d8acd0ad62b1a5a7c4331b692c460d18565010607dc02f8b11252218dc05b863f0e661af46da92772546159458881a30106017c0fb92910c6e02dc31f87330d7a36d493b85f7099611ec93391989623056c2fb85bd0b6a17e406380d3087610fc21b923323be34fc6d385230a0e30545888c190a7e0c7c2ad9295169e305c35cc295043d159635c8427085610b421485651b411ae66448d3502b607dc2fb925b0996159423d8d8d1aee17dc2de85b507420f3c69b85070a461ae460c8d031829496e0ad8083087610fc21b8d831b1a3614283835924c24a2435d91058e861b12644c1f7191210ac216842925223682644c1f70bee322426592910c6e122488251cf811a09ac06a51058bee07dc265847b2522020c0d1805f016e18fc39986bd1a6e49ac69c4d8f811e100a69bc05f079e4412644c1a302b6020c02f843b087e10dc31b80b70c7618f43a087430d9e1b146448d391a7635141ac91cf1a6d322604181a300be02dc31e87430d8a19c431d87410c5e10dc21d80d3018e056c2fc925b079e19cc6cc8d8f07ea0fc429f80071911496e04181a300be02dc31e87430d8a19c431d87410c4a16d421f85bd0876148c21b80cd02b6496c6cc8d8f24d20fc292dc0830346017c05b863f0e661af431e87430c9e056c0fb85f70bf24aa41818167162203d400880fb0a0e0e9492d8cd6a553020c0d1805f016e490c2838562a54f03bc06a528f80be02dc31d87410c4a01c40028568a51b17e4046821f25170a5c06a528987ee0fc46a6840d2426321a928c63d0e8619c432781a30106368492183ef0c7a1d0c362864f0346109c06080c702b6020c6d0924307e20c0c204840b081a05946cb8c930302015c0544c899aa2484c10f8c89044a02626c7c2650182031c0418409081610346c78c892426015c6a89251015549a602f800700e1473e1fb840d22f334ac9098c7ca2e314146dc510587420e941d4835306b24a7c8d08dac9a07156c6814745990e484c6a6461989fe0ff63a28574842b068c0ad808300220d640b38303239d056e19381f70bf2056c88e917082b744141fe815b22e2085404181f70bee34fc6b38d9d233242440d08da7086218648e48d54842b49fc8b8415b8bee07dc0ad84cb042a36349469268a20b441489b9170a20b0ff42fb81f702b6132c10a92891b1a45c488284890bf6165c2de85b522f23582944c15b0aca49a68b891fd8bf6461613e914aa2e30ff42fb81f702b6132c10a8d778912360a2b2c5f703ee4a3a1fec21507fa159489b8d86929317ec8b8456587fa15941d0815b042a020c02f85bd0b6a17e46bb8d8d0a4610cc93b8aff0d7a1ccc31f80b70336057c67b8507129119161d086449aef0ff41d0815b042a16f42da8d8704fa47f26a5c35306b24a7c6d346458b7a16d48fe43fd8aca17dc0fb815b099611ec10a808300be10ac1e783fd240a2c146c691371a9a3574131858908921b4c36b87330d661af432283a9016e057c9444b0584f64a2a1fec3cf085615942fb81f702b6132c23d82150106017c57c8d8d15fe2c140af80b7163e0ff2582c5b5074216f42918b0523092be61e7842b00be4a2c12a827d04ee353469a81bf15f20e941a98359253e361257cc6b90d7e1d0437c86cf0cde11240fd857f09fe15ca2b2c2150aca2be2684c5f903360ce46804af99b0e342487c8d4a8acb35dc13681f702b649cc10a85f924d2085402f815b0bee07dc265847b1aee09b41e7928b1b1a10ac04185f906b20e9435c86bd0e821ccc367863f0892110c20683eb0aca02dc0af849b15f1159690282630aca31fc42d92a581de41ea945c42b0af215f42bf915189fe45426bbc3a102b60854041805f0b1e36342198d77251649dc35e87330c7e02dc0cd8d08a4ef10cc1d085f703ee132c23d805f24ee0d4c1ac929f234248bc1d4529f8bee4a6e0478406a517099c69f5277886617dc0fb84cb08f6017c1d585071a7d35de10a83a102b6163c6c684330bee07dc265847b0106017c1e78d7707fa49dc283928b04c602dc0cd8cf6a4ef017c0ad85f703ee132c23d82150742163c6c683cf1aee0ff421985b50b7a148c041927723094a2e1d085f70bf24684283808f080e34ac01991f0a30b10cc8c2915087fb10cc1d085f70c7618fc3a087330d9e1af422183a5075210241a983fd234135de1e782150742056c2c78d8d086616d42de85230bee07dc265847b0106017c1ac83a50d721af43a087330d9e18fc224844307d635dc93bc15f016e095413392769aef15fc2fc8b270ac22c020adc2150b7a16d42fd843b087e36340ad8d8323be35dc6b08597226e45e62c485231af726e44df8567138d35de0fb80d30bf2085421d815b1b060cd41a38d0502aa35da0adc215087e363421d85bd0b6a17ec0ad8d871af6165c89b8d3f0a46141c4db89b90ab626f26bdc1f701a617e410a815b1b0e0cd41a38d091a97)) (q (ReplayFast.packedGroup 6 0x16246118b151a070c7c14540079a06023400886370106017c05b863b0e8218940ad82150aca17ec2cb8a0d15f201b45808da11a8a001c03883c507aa365c1ad83bb08f612449338cd6800f020c02f80b70c7a1d0c362864f02b600dc003800300720fc40b18c89192610240c08225015d340e00886370106017c05b863d0e861b14338864f0bee056c10a85650bf6165c5068af921222c040fb84cb254648ec94a849508f6499c92a4b01941a15942fd80110b2e08540ad8d09240a2c0467fc5f71b1a360c6a685892122340a580d2050aca17ec0088597042a056c21d8d1687df36846ac921907de2c0467f4d178bee17e46d18d510b120c0c58a4d09941a15942fd80110b2e08540ad843b15f13226041805f02b6492c8794b01962a11041f84af98b7a16d46d1852307f928362b282151ac210ec0fb85f718f500460fb85f9247215940088845887e2522008c21503ee17dc21f8011034606846c183f5a2b63332008c215108a10fc2b2815b0106017c2fb80111b0634d4848929704b236146a680b7037e18f492f87430afa15cc32786c5018a02fc2bf919d044a08a41138c871a36015405580a7081206041fa820d02c900462b285fb0b36020c02f8215108a096c05b863d0e861b14327863b0e82189421f815b0bee17e42b98a0d060633fc0b38b150022003c220925f07e246f2506c215108a10fc2bc827716020f646ab48458aca020c2fd8d5d1ac2068c21e9297247a35246979299037e497c2c2c59b0ae508562b2815b0bee16f42da85fb074208542cb8585226e083c29183fd15fe34bc2838631941a30522c2c5650bf608542cb8631079e056c0fb805f0bee2be49028c890b0a068c6c684cb0b120ff423d91508b0b085457c9205249a056c2b285fb0b2e322431883cf0106017c2fb80b70c7618f43a087430d9e1b142c28d8d1a9a16248a38845088a493c6c24585842a2be4902924d0106017c05b863d0e86193c31d87410d9e18940ad85650bf6165c64483cf0b0a0c0c67f45858b0a356257cc5650bf608542cb86310742056c041805f0b7a16d431b852315f202dc0d18d8d07fa357257cc1f70bee18fc39986bd236e34da1fec58915fd085631885650bf646142b28631129207dc2fb82150346132c23d8af8842b18c41e78565010607dc02f8215247e02dc31d863d0c7e1d043a187330c4a193c35e866b19fe0c0c69a928f21ee01c427f80070afa0e94065847b026e050466642158aca0ff410a929904b234d210ac3fd0c620f3c041805f016e2c049188277248e0852580c08300be02dc31f87330cd618f43a1864f0c761d04341862502b634ac6a6928f00e213fc00180050ae6059c0fc857f063a0a2a1fec5651aba3524918827707f918c62b2815b0bee17ec3189205087e44dc2cb8c891602068c6c68d4d086e1624681cd850a7e306a580c15b0aca18c4902843f226e17ec2cb8c89249a0f3c041805f016e18ec31e863f0e821d0c39986250d9e193c35e8b0119fe0c0c2c28d8c99ff056c041805f02ce000c0384c898bee17e49038d6d16262c5c58fc55b16292c062fd85970bee35246ac85891846306c2b39261086e354a318c3a10aca056c2de85b50bf610fc2cb85230c62068c6c68aff0b1232246ae4aff8bee308c60d8567182d18c606981f70bf20ce42b2843f0cc218c4105808300be02dc1d085b50b7a148c2fd8597079e2bfc69a8d45086e0c0c58f91a116012bfe041805f016e18f43a1864f0c761d04312815b02b24a3c03885070006363490c81668cc318dc57f820e8c6317ec2b280d3018e17e40ac83cf087e18c410f82230386094c11280330106017c05b863b0c7e1d0439986250d9e1af467f8d030cc2349c6d64d03879e0e842fb84050812105c222858924dd18c61d085b50b7a148c2fd85970c62356267fcd2f1a2e35b40dd8d1e991307dc069911a96bb0c0c4a343fd879e1594041805f25320ff405b456583ee15945ae8c8919fe07dc9508d9c99ff3224213842f24e6369a644c427085610b42148da1247a49cc6cc4b5d8aca09b40fb8d090aca09b40fb85f9067232245ae856504da477c67f92431b0d32262b2826d03ee17e419c8b5d0aca09b4902815b010607dc02f8d031a96493405b863d0c7e1d0c39986c50d7a361c8749273191248bc1ac91472481352e02f857d1aaa13fc6c38d4b1b6209841e891749a072d742b292050106017c21f924d016e361c31e87430d8a2d7421f856502b6020c68184372466451c6d34b5d8aca09b40fb8d090aca09b40fb85f9067235dc2b2826d010607dc02f914f226a02dc31d87410d061b3c5ae92432542360a921d20502b607dc2fb85f9099648ec93991bf06062c4c29f92a11b3146fe2448d50a29f35dc2b2920502b6020c0fb805f079e453c92680b70c7a1d0c36290e91a9a36348a392731b0943a631f87330d7a18f43a1864f0aca056c04181f700be17dc265847b24e60e94644801121d1453e2b28b05879e07dc02f85f7099611ec5824d778aca09b40fb85f9067235da8a3c35907ed35de6bb91470346453a8a3cd77228e453e21d8d82a28f1594902843f249a020c02f80b71aee056c2fb85fb0bf2494486a830316262c5c2ad85931629435621d8d509aef159413681f71aee34260d18d089aef1594902843f249a056c041805f016e18f43a186c51aee) (q (ReplayFast.packedGroup 6 0x10bc04392990bee17e404581f702fe03fc507805f016e18f431f87430e661854335861d0d8a269e662814519411b162fb85f9011607dc0bf80ff01ea283c02f81bf002a00ec64b82db21ed100e21f815b000e3384675825b010e100c13d857d09fe33bc5b386a3833e3362201c15b000e33840fb85f719ba132c246849b197a33b41a68cd905b60f3c19e8a8a87fb48fc67a8d4882b7001c0fb85f70bf2056c67286a301162baa0adc3fd03ee17dc2fd815b134e481413686c50ce6023c201840724ea41ea4d3c15b000e07dc2fb85f9134e2c5c0479091080e33a4018817e962f269c1fe815b03ee2c5c362826b194717dc2fc808b03ee05fc07f8a0f194628342fb85f9011607dc0bf80ff141e001c0bd853f1629328e2fb85f9011607dc0bf80ff141e322258bc00703ee4a8467449a787fa18dc0ad800703ee017c2fb85f9099611ec4d383e7011e101c019803106a6432c6788cdd233610cc1d586bf0df219bc8f8800700be45a466f49a782b617dc0fb84cb08f60ff431b91eb07424524003805f19e2337467586730a0e0d6490183ab19b61afc0dd86f90cde07ea362c5f70bf21b12339c007242d0fbe042864682b7056c06980c7000e05ec0fb85f70bf248cc21b8ced1b4e05fc29f802f044635520adc15b01a6031c003817b03ee19cc950843707de14fc6cc415b81a6033406383fd000e05ec0fb85f70bf22c5c507817f005e03fc11191d7134e080c27f84371946056a4d3c5f901a6031c2fb81f702fe00bc11180ff141e001c0bd8437134e328e0d28cd719a2323e29f8cc6934f475c003817b02b62c7c4d385071913335c5aec1451975056e072842702b628365068cd0963f35642838d2a962f001c0bd8cf1162e481458f4b17800e33c413483cf01ca109c0bd8cdd0a0e2c5c58fc43723592c5e003805f242645f463b4b158c22331a582c2651a552c062828cee95f31a8c67285f70bf2022c0fb8aeb82fe03fc0a28cac87fb09c400381f70bee17e421f83fd19da1b16045912302fe008c07f86c501a90ff621f800703ee17dc2fc8aeb07fa48f4674808b224605fc83d80ff0d892bae193843f07422c142c74a9199d2283c0bf8ccf01fe05146574a0d828a32c2362c0ef032d18765078cc70bee17e404581f702fe03fc308c14519451596892862487fb07dc94843ef800e07dc2fb85f919d235448af817e82b7017c043861d24c1001e00380e101c633ec93f800701c2056c680420f9a6a36342fb85bd0b6a148c6c185071829056e2fc85f702b62d7400380e301c233ec00380d901c2364a003c6c5042a0fbc2b2815b0bee17e41fe820f0cc2001c1818b13162e15ac1a68d0f067a2baa003c3ef041e001c2fb91d51b1a42442198d9c841f0ff41f78427000e15940ad81f70bee17e46c38949060634fc308820f233118462b283ef084e2524003842f0c22369a505d24b15210ff61f780070aca056c2fb83fd0cc21f9c21984311b3a0d3491490911b0a251e19e8a908fcf17dc6c6834d1a1e0cf44ac46c587de001c2fb8db5086610c48ab8d9c8cc345646b643fd87de15941fa8d4d2232472c1f3929287eb109c94b43ef8aca056c1f783f507fa44e489b86610d8a017c03785f70b7a16d42fc8947135626942b3820d0a7e156c4d18a0b2122148a362c3f5000e49f46aa43fd842a0fd60038d8707ea0ff4003856502b60c0c2fc85f7162e2c4c2fd8597163e36d21fac3f5240a35342b2815b0c53492c1a68a9087fb001c1fe808300be0fbc2b283f5240a33d405b863d0e8619c432786291b0e001c2b2815b010617dc2fc83030fd2059c0b2800f01f2060410882250452089c65a8c8f1a46252402c80c1014d18a69028d5487eb001c1fe83ef0106017c1fa8637016e18ec31e863f0e821d0c39986830c9e19ac31486c51b0e056c00386370bee17e41818b1323521f9c4d3d1c11a891f9e1fe808302b60c0c0b380f50bf217dc3f38b1703ee017c8b489a702764402362c0071b0e18a4951800707fa020c02f83f50c6e0fbc2b2815b0d89269e2fb85f90ace15846818b128d8b17dc2fd8d550b2e36d436284ff232a2bfa362c08d016e18ec3a086830bf215a40dc924b044208941424629800e0fd42b2815b0c5118c61108225233918a62da85bd0742148c2fb85fb1a7e165c6da85070c62305a1fec1a3033634021fac3f5000e056c2fb85f916ba361a1fac3ef000e17e469f8d551b0e09940468277043e068c1128c8887df001c2b28d66842b07dc68940078aca056c0fb85f70bf2001c213842b085a10a46d0862923fa0fbc84891631b0a34ec10a929287df10b421584291b42056c2fb85f91b0636649188b5d22a908566688303041f0b6c53e40118bee43d2003c56502b617dc2fd80110b2e001c89b820f141a16244d340078aca17ec0088597042a056c0fb85f70bf228345808007240a33fc1f78589162a0c0c8df84ca87df00440039205249a020c02f815b042a15942fd8597141a33fc0d180b70c7a1d0c36286710c9e18ec3a0862502b217dc2fc83ee800f2c0450685650bf600442cb821502b607dc2fb8af9000e068c0d083f4800f004431b8a0d0aca17ec2cb821502b6020c02f85f9000e363469a8cff0b120ff404684ff233a15a411291c6800f004431b808300be02dc31d87410d0628342b285fb0b2e056c2fb85f9000e) (ReplayFast.packedGroup 6 0x18442c780c10bf2023413584030445185e30b86328c23001410a8c64880700941f4c01d00e508560028c4f18d2313461f82650086103406f815fa3120262001c5bd0b6a17e400181f9242e068c0d08d851a6a35346c68ccd22c614fc2918d83041e141c0af8b1c83f3085467281a503f232f210ac1a3034207e466640038bee34741f49291242e16d400285bd0bf2148c0018c5b1b0a34d46c18d8d00ce03c4283853f042a083a001c5b5252216f429183e9242e000c2fc8303080634ec6688dad23420b6c540440387d24a4490b8003000e4514201458591220c8445044078bf20b6c6678cd70c524a02201c3030806101c2afcd6b1a89101e8b781bf05b6333c65f8cd319ae18a428380e90abd100e2da85bd0a4617e45418a810a7e35148b88da287fb00142fc8c4f188a4a0c63743e9a522000c6a68d2b198e0b6c9508164864f10741ef807682cb35642de85b51aa2148c58f860115b1000e0fc92170006059210acb1d02ba238c8bf807282cb17dc24684ca816714fc5914003816607e48b180031b0a36b4181860124c9000e2da81f90b7a4514059821522c6148c8b784270182001c2fc80031a6a360c0bf8d8d06b2141c05b853f0c7e083c58e873302ba1af447183a7078a4602001d16f084e030409a85f70bf20c0c1938003162614fc68780e9016e18f43a1864f0ce247440b24327867e4662001c30322de35ac21380c100d2351468781bf01d202dc31e87430c9e19c41088217044a0fac8768161000603e48c68cbb1926014c88a4215800a16f42da85f9189e316c6328c6f060614fc8b185232502318a0fcc43f22c6163a0fbcda701d2341a0bfcd8701d234020adc005189203a463440b58b022b5a059cd53016635642188d2b00c6001462880f100d2001c8a28cf9016a056c05b80db0ee231fa0adcd59086234ac03185f70c7e1ccc35e91630996354423d8359163e0eaa05accf91aa635642188d2b00c6001c05a80b701d2355205acd59086234ac031800518a203c431f87330d7a43541ac8b1f1aaa0e9c1e283c71a9e01f6028807c8167001462880f100d209c421f858f0afa035400c802900ea0ec409e40b180964452003c00704c2097c69a4007960a3532002c5f903ee001488e81f70bee17e40bf808f0806001400381f70bf202c49368cde8163001c66e85f702fe424467483e702b602d405880b3000a017c10a9139233645a430d83cf19d905fe00281f70bee17e40fc808b02fe00bc8ae81f9141e001410a913902b6001c0bd89030a7e44ca10ac215000907e600281f70bf249b400281f70bf20fa20adc1f7000a0c9c89e858507fa056c2fb9091000a001c02f85bd0b6a33746748ce104b207e489c85230866141c54b879123910ff600283fd03ee44f21fec00507fa101c91086c4880f03840038cd887fb16140ad800719c233ac66e83fd085233b21fec00719d6021c00281f70bf247241f4d2390ce5056e93f8005800e001457c4011884e10bc91e8d82800b056c003800507d248141fe86110022067c5758a0f19b100462fb9091011e0f9c00381f700be17e43188da1002233a48e580e302fe02140188407080a109c20480b71b3a18ec2c487410d9e111a318c5f7011e07dc2fc84030c6119162c484448c63001c0fb805f0bee33848a28cf101c610cc05b863f0e661af421b929f06a60d7467383cb236e0e92308c43912910fa62fb800503ee0fa421b84cb091a2baa1f4c5f7000a4244047800703ee17e4548815b000a17dc04781f70bf20fa4201c17f006242121f4d29903f20f9c003805f19e2338466e919b0866038c21b929f06ba339c1e5928f0c36002c0fd41f98bee424400381f700be10e4918929f00620d748658ce719c233a466e8cdf007e0f2c07180710c4a1d043338b0122d100162018005240a19cc2fb85f9011607dc0bf80ff141e28342018005240a19cc2fb85f9011607dc0bf80ff141e001c0bd92050c2100161f4840302b618dc0fc8a0f15d6056c20183e90c6e07e42fb85f9011607dc0bf80ff141e2834201863702b60fa40fc800702f61a8c002866108620fb43f34005a3a617dc2fc808b03ee05fc07f86c5141e322432289a7010e017c05b863f0e6619ac31d87410d0618bc112800702f60a1c8798559249615a40fe83eb000a06ec16d8099198608f463a41f9800e07dc678867319c233ac6748cdd010e10c40fc81a522c632f20fcc0e3011a001c0bd805f0bf202dc31f87330cd6192c65e82db169e07e42ac81b90c61192e0fb916287d3100c1f492050c951a8e003817b141e18a42fb85f9011607dc0bf80ff2361192e65186728c2318a4308853f16b918a66478cd68c3b358c6a4853f1ad90fa60ad84030c6e0fa42c2c1f723d50fa61d09149000e33c43398ceb19ba1a8c043800719c2038c1f4440382b610fc4a48403087e18745078aeb087e100c30e808b141e07dc2fb85f902fe03fc4d3843f02b617ec2c2843f0bee07dc265847b02b6100c30e808b141e1b142fc817f01fe253413b80f52532017c27f8b1522d202140df866f24be1be4325862919a20b6c09c462982b6001c0bd83ed0c5119166648145194d187600381f70bee31ec6744403887e056c4a4843f0806283c575815b0d8a17dc2fc808b03ee05fc07f864504ee18745064aeb834a067c65f46c581c2038c67d461d86b2))))) (q (q (q (ReplayFast.packedGroup 6 0xd3400392990346020c2de85b50bf609fc19383f500ce005404480ed01aa10ec2cb916f0a460844181833f02be18f43a18671042a06fc2af42158bf2085c29f8d0f067a449c57942119ab233e46aa833d041f16248a940158006001c1a683270bf617e41278193041e08540018007069a0c9c0c9820f0bee00540df806306064a640d18083087608443a1863d016a0cfe19f8d9c84230c0c04186711ad608441148c92841f4a646958063041d0fd600285f918de3144624853f060648da193cd491ad635b2003c003000e09dc19380d112990c9e2fd808d04ee17e410f82230386094c01282252532068c041800507ea10fc06a80ed18aa00146278c492286018c19e90f2800f001c06880cf0af2000c8b5421599ee343463e40078006001c0028c650bee0d34683821501da012c21f80758996019c03a42159aa6358c2fd85f924b9084e00280b318a9083e0d180830bee352463f8cf9030a037419e81f9836e22d4459865d07da32aa0b2c641016d057e21491b48167012c0339114800f000c00380670bee02cc076804b087e132c03ac49b00e902d621480b701d603a467d40b38bee10fc00ac4cb091a0592003d2990346020c0028c4f18d2314462a806301d610a405b86410e421abc0d180050bee312419e843f0996492416d848d1889000e2fc80030186033c0cc800719ca33ac66e808700c6099400a921719e2480c909821f0862336c63b8225008602cc0af80db19b102ce2068cec802b3374132806319d6021c0cc80d1019e030c2fc857d19da13fc21480152426088c63b81b903f100566758ced0852033c068857d09fe33740028c470332005406f80b518ed00561328063152d001e0018199010602cc69a806323c6001c31b8d8d23aa00543a28d890a06361c0fcc0df0ad1005600180b3002a34d46c280071b1a14fc2da90ff23aa18dc8f18063000a316c041819901a202f406480c30b7a17ec0bf80b70c7a1d0c3388213044a058402580ab083a146c1ad83df077905866c38d850bf6321c2108193081a06144624007816636140028c5b002a000c05e80cf0192030c2d685bd0bf617e46c38d89000e082c901921304461d1468d84f708420074206807712fe0f7c2728d80800f02cc6c28d870852000c06780d10afa13fc69a91e300c6020c0cc800702fe15a209ac04f212502d602590928167000c06780c30b7a16d40b080b31a7636b40fc8cd105b604d428d8dab0a06101c05a8da6826b36b42de85b50bf20c0c5448a830ace146c54040b38bf2000c06780c30166088c019821f044a484c90185b502c20054041819901a203242de82150a360f841de40b3800607e40b0801507fa16f42da85fb0bf205942c9851b041e0c0c05985bd0b6a146c2fd85930bf2351466b8db905b62a0409a8a85083a14b41ef8a7482c3020c001819901a2033c061857d0af213fc1938d3b00c609940d78cd101f60b6c2038303037e07fc337866b0df21ccc68386530d5a05840d99248880f17e46a9821f052a494c4954327800603440678579017a032406180050bf617e40fc83272426087c1118421052a00740c98611080e01cc627440785b632fc63a8407030a0c744374611941604d40ae8610864f07e400180150106066405e80c9018600142fd800702ca083c1818615198a313c69f8cf700c203ec025842901d202dc31e87430c9e05840c083270151185605e80c9000a185416d8771188918560df8063019e03442be84ff033217dc2fd85f9026a2a0c53e81ff083a0fb433780570df2190c05b815b07be41d2107c0bd019200143b88c5082cb17ec2fc84210326083c1818135080e0b6c69f8cf702ca31f2203c5f9197e334c0b28c74841f355467c8d2b18fe331c206818505b622520b2c185081a228a09ac5f70bf22a0c53e83eb14ed00560418003033203448b7858f229218dc0b28d851a6a36346c191e306b204d466680fb041e14fc6a687452406346c02180150c2a1d0c31e80b701b643fa107c5b51a6a03442c78d8d1b06141c0028c5b0b7a148c2fc820f163a05744718c9d032104d609a922c82cb16d400180d10b1e16f429180cf018617e40b28d3b1b5a46840d7863082cb000c068858f0c6e16d42de8523229245bc0418199019e030c2fc81f90c96059410592032426087c1118193044a06e420386671a72331467b91791a220d6407d81850086036c00a86170129199e16d8ccf197e31d428380db0ad1101e2039279235e101e2fb85f915022b140ae889882cb16d42de85230bf205942038d391a56350c181853f2509192e2da85bd0a4617dc2fc8d4519ae368c16d8db90a0a2a04562921902ba484c0c988988c63334416d8a8115aa2b64181831f0ab6354c54a86b915ad101e16d84070606331a0b2c5f902ca100e181922487fb0014628830307f907e60d78003800600142018c468007000c002840318b5000e04181f90bf2000c046826b043e089490992030346100c002821518c9100e001808d0bf209ac2018222842b00146378431189e018c10a461b8c16308a308c5f9113e224418f8892880703c420141f98bf2000c046826b0446001430880c103f2100c62341f98006184421e80c10bf202341358223000a07e42018c5a8c2317e4046826b04460094946857883f3020c0fc8003011a09ac2fc821f044a484c901916f253a) (ReplayFast.packedGroup 6 0x18fe046909c87ff023c1ff40af811202ba055c089015513de2e684f685a317441684401811e1002202c08f080908160358204840701ac1014223811a088a10dc08d04350876046821c843f023410f4221811a088218ac5f9062912ee2fb84ba877b01b41de413b80d204ea0a0c069028101ee033807a8153022405440a78112029a056c089015904fe034813e827b01a409e44f58b9a13d227ec5cd09f913e62e684f889f7173427d44798b9e11e203bc06700ed0b3e2e882ce85a7174416942cd8ba20b3218bc5f9062d0c4e2fc83128c7b022c8344179811605e20bbc08b02ed05f6045817c877f01b41df43c180da0f021ddc06d077501ce1f3807280f3023403c463b800a1d9a31bc5d1211118c61b190868c53013c83a420980d6082230ec00518dd18660028c688c2f00146324615800a318a308c00518bd18060028c588b0f001462a455f800a3142213c005189d101e0028c4c8807001462443fd800a31121fac00518850fb60028c3e87d3001462343c3800a316a1a2c00518d90d060349106867f1a54193c7250cf90ae62a785fe85130a240c281831cd10a2674d81871ded09fe12d80e7067a0a1210ac02300620ef2109c06d0785084637c86b083ef099403181a3249207dc87b4201a42219ba0fcc26503460c0c87b832903ef19ac39986ac82ff05fc7a882d71fdd05fe16d82d51ecd05860028c4518b20b646274073800609bc15c40158bee0054039815d11d649c447340738bf22c8a00acc1f15fe158460a401184022d42001c0030022283c0028c451892252c89d401182c200540338073222a02f4008416181fe327486540b785960bd2058c031073901e62fc91f0802b013404585f70bf2434a008c1972245001e017893a8007001c6758003240a485c00a8ce906b210bc13d8ce519be09848a28ced19de0f3466c8065033e03a405b863b0c7e1d0439986cf0d7a18641d340078022361400192051a9a001c4228d8d0a7e34040028c5b00d602c40b04011800e0d3400192050bf617e40088d631a0e354c19e830315ee2bc442281f91b5901d60e081ee8023000c003834d0022481403a81f7060605fc03580730bee02f406084cb093601e20fbc5fb0b2e35246ac8cf91aaa0cf42c4860116d505fe2fb85fb0bf20134025917f00a2460c21188a5114e0fac45140758006001c4224011a40a001462a884507e9001e03a8003002200140038c5a80eb01d40028c650006004400340758006004403a80078bf6164c0034075a40a00146378d6b18a10046001826d087e00542bc857d0afe13fc03a8d850022361c0bf8d831b1201941ac83cd22ed01d6001826d087e15e42bf8015240a45140d180751aa6369c0fb8d991b560984032842b079a41ca03ac003002a48148a2826d087e15f427f81a300ea02d6078806b07d2436a03ac00518a2056c6348c6318da0984214806506b20f348ba4015887a48f2003c13501e209b4902806b0bf60a7c3b882508007001c675800319ca4a64670834d19b2339466e817b002a0fb44a34015810e01d400a8cec80eb039c0cf8063016e18ec3a08683246900562c68cee800f001c0018d85069a340400a8d8d1aba16f42da85fb0b2a146c6c48583068a454a00acd5d1a02066c69a825900c6020c03a8d710686361c6ae8d0101ce02d431d87410d060054145420f80ce013c03b4075887e0d342fd8075019e452a03ac5f70996127417e40158b1a3622003c00700064a640d180830bf20d3400a80c3019e01d469d8d631b5a341c031833d01ce06bc66891e505b629cc54d83030ad6156c6a99259051101d600a80cf0186000c1a680070bf206bc03a821f041e33dc6878cbf05b6494c109420f844a282c94c81a30106083c19e80e723ca0fb410a8211198a01842c38288842b3514108c06321e5083e6978d6d24460d041094075869a4a642fc8075041e33dc67c8d0f197e0b6c201420f9416068c041833d01ce47941f6862900c202dc32087210d5e083c29f82151a55083e0d18d451ab20b6c92440758bf218749039128802b000c1a680072532068c04180050bee00546328d3b1ac636b46838063067a039c1078211009603b403a842704fd08466b18d0701ce020c6458193030a22dc45a856b0cb1083e6b18d07067a36b41a685fb0bf2354c1818af115ee07e62ad859715e50056001834d000e005410881f9041e00140598c48842b0b6c109c6011535083e94c80050bee0cf41098c4f009603b403a8d450b7a16d42fd843b0b2e34fc291820e8427039c19e81a3010617dc1098431042a012c076807504ff018c04685f901a6087c11290f2842b068c04180e700c610c405b863f0e661af419e80050bee0854265847b24ce31148b1916518c5085604680050bf2034c10f82252299084e19e81a3010600142fb8c6f009603b403a8063011a17e40699233043e089487741f9a532068c04185f70326057c06984cb08f607e467b8d0f245231e403180dd016e499c31f8cbf0e66458c35e91651a0907e60d18083067a039c1098c7d030a1d5c0fc42138346020c03181f9030a324c2189267016e31d431f91970e660d6428386bd075507e62fb81f884234a646978cfb0cc235b410980630346020c2fb8c8301b602dc31f87330d7a057c06984cb08f6499c664916322cd057e04685fb0bf244ac10f40158006)) (q (ReplayFast.packedGroup 6 0x1f6422884bd0fb51ee63dc811502261f023dcc753022e1d8216ec7b900520064179812905be228c046808b0fc61d843e082ab057a1a3c34d87c5097a20b42f1813719fe0b723dcc74f00520064179812905be228c66387b9054e0af434b86b30112022c41d81370fca12f486087e8998f00a400c82f30252331c3e2483b9d86394c0c28ec48f8b228c16f82f3018a00ac89f849d0556023404587c5057a1a3c67d8cff026e0b6c41d815d1dad33fe76383031d851f1604587c70f8a057409b8ec299f70aac34d91b3060e057441d8cf98bc642fa663c2f305be023c0458cc7097611341558cf519b61f1267bc44f08d133d62f18137022a33be23f8ceda15e11a2673c029003204aa672c20d07d640247ac82db1fc93386268820d07d6151a66dc46919b30af466bc6990dc5334e22a84ba99a3022404581929147030c4514ccf8a9a093a666c6af0d51216e044808d01163a0c7c581891db11f763ee832310b52a162178a84998702240458cbf998632fc77881871d291dbe302876e9987330c7c74cc98ba217fa663c08f0116116c25d47018e020b72310c62108d133160c481831d1d330e76e81891d0d32fe0c181851cc532f602b80aa9977262c4bc837312d1073e0e781d10b9132d62e481d1063132c60e08202995f03bc11c80aa995b10542ff4cab84d60872653c26b046e070c10d4ca38c0a182c6194ca18c1618145d34b69992e3284303860916d1328661e860f16d9325e3058b6b8c0a18345b54c9389a213aa647c05d0e85322607d80d501160c62643c40d08163992641c6dd0e3131f67bf8f810a063d3a33bc2290ced31e602c812e8cef025433b91f898ef47ec04a40fb811a09d406a40f781ee03ec72a4c7582164322637cdfb0a7e37d2636c05d006931a606980c10406007403b4c658b120a2a5a7c1a7020a04f242ac48910a710ec1e0485183520c3c5a7463f861e18fa427c49709360e5a420c247054703bc055429d854602fc14e482f814a065a40cc923124a14c448e47fd899e13a2099c0ff02ed04b6099801b02591ebe3fe885310322104041808709461ebc417484784ea0cda413c4bf080120662fb87fd10a6172c043808110aa21442ff8549109e152c423871d104e1ac42098373094e206242ac60710a9318e2fb85fe8f5f1ebc579439f8a92166a1cac395003e0e7a62fc057082e316e1ae839698b31a6415d4c558b8a13ea3d7c6f510aa181c3d7885098a30ab418c4c4f8db61bfc27385a308cd313622a8478989307941684c478ce619e2622c38d09f5310e2ad8544987f1b743534b6789b200d25aec083010e2bcc2288b518de61b742344b4f84ea0cd2591c12308f12c7e26c84d700692c76147928a962f04941684b15850608c2589c3270d512c4608c818a960b1a041194b01852a0d3257fc2950b2d2bde1548308941b070c10e4a0b810e021457c417f941a05fc5058ff68ffb181442a47af8d5e213c57b87fd0f5d213e04380850a92211c4278af989a2151a57bc08501020c9c11882810b351ff657b87fd0c12215257bc54d010e021414a85970aae15144274af388a212ca578c275061e469235fc0630d7e45cc3b9917b001607ea575c08708621ad256ac01b03d52b161ad83dd07752a6e02b80a8952f363c94d835d08492a4607280d901c63aba542c35907a20e9c2b2805e9507062404a4a7d8ba217340f84a77807e038c1eb805e8423096c19e879504220c92539c04b015128360bf8f7094170b6c16c901c934f030405f8578929b09bc3b3829e9297042c15681769293069c09d494783da07bc15782ce9277037c02284110131240e248813e91c700f402f450b8a1614442e448c58956132a45ac36706ca1722459d10d03f5229e1af8396914b1bcc25648a3805204ea450c069035a035244ac66b0891224600d9078908b153412847e7865a03523c8c1b10e711dc6095813302020b321d2c35507491d9e2a585fe8eaf03f409e474780ba0e5a3a2c13d00620eea3a1c35f07351d060fd8013074d1ce613e907e8e6710ec1dd473185520c12397c411012d1cb61ad83968e5700cc1cc4727838a07ba392c5cb0bfd1c8e12c85030b0642340fd4721817a0ce238dd1b900bd1c56327868e8e271414388c355074d1c3e13e83368d6f1adc32c470b86b60e6a1afc36106be1722381c2490bfd1c0634d868e8df7013483c46f9809e41e22b4c0630ad11bde0318b4e83f3018c0fc46ed84b648d21fbc08707ed1ba613292668dc3016484746d78bf24252038c05921cd017e02f80708133020404c41638106058a0b3c08302cd0e9e03283a6812b020404a43f3810e0fca1d2c06507490eae03283aa875301941d441ff80c607fa0fdc06303f507f603181fc8273018409c43f1810e0fc204bc081012d085e04282168d971ce439546c98e721ba234fc7390d3d1b1639c87008d7b1ccc38746b58e8248aa34cc6b50d311a0635a86808caf1ad432b46b98df61bda35bc6fb0dd91ace37d86e08d631bec36546af8e4a1c6a356c7250e151a8e39286c88cfb1c94381464f8e8e193a339c7470e2919c635987228cdf1acc389466b8d661b5a333c6f90e21199637c86648cbb1c8432e46638e861ada330c7430cc516a639885a88cb31cbc2d446538e5a16a2327c7270b51192e0318b1080d701ac86d4643811a428a320c08d2135) (q (ReplayFast.packedGroup 6 0x181c3d2477d894e128c40b837710211c7e38f854f0f111c7e3c78081010a1df441587a90a96215c3d98a0b03ae2c1438f47a99056020404287a903ae20a47fbc233188e282a415c54d0aa620aa3bec77d0eea154c3c4477d810202140eb82330cf619e4349867314161df42d284cf05761ebc30582df199e21623bec0850102075c11986790ce6282c33d86c50d2613a429285310f5e21642f285f505be0aec153877c9fcb045c67b4fd3805e006c0f84fbf838208127d7c5c50a3d3e3e156831499db113c6768f8e9f270ddc6494f8f889e12027c5c5e10bb2177461a4f518a663d427b9c3cf1d1d3dc65cc8b9d0ab22e8a5ccc5610ab62e627b3c9750a5625c27acc319046e1b5a7a9c96f1ea314dc4d944b786ee0dd44b3410d821a12da39cc06701da1ce2539c0ed14e53d3e0e181ee9e6306ac0994f1f89ba00d2320c31906710de60e48640809301241e984e506f136d608290d88aeb0a6c2a682a08ae715cc06985749b2f015c0534d5780f6435c6a2c0c1003e0eea034c5071a8900160348067000a355c6cb8df69aaf36d40028069079e355a6c9c45108cd00166c980051e3e05140338e0c9e3f050c0024d93800a050c6c94ef78376352a6c9cdb5079e364a777c4b902f13b6e1e590549d1f3a3c1ea83d720b936d60028eef022236d476d4eef800a053c76d4edd8312036c04b4ed99db237ca76dc06700da01a46f980051db3050c7054ed38b8611e2765c06d00ce3b4c7658e3a9da737f472083c71c993b2e72183d31c8937f61e68dfc813308b404c4e8f9d1e413a763c5491a2d3b160a48f7a9d871b6c2354eaf879a3782755c6e30d320b0a74ac3450bfd3a460df85689b731fb4276468584be463a330c6610d0936662a685fe8a43009c00b85cf0b9a0e6a002cd99000a3a4429083c51d2a0f1c6dc4e9fa4ae157a6dcc0671d3e390423b8db89d3f019c1a2806718d617fa74cc0730c2d3a566cc80051d2214840338e4c9c9339242078dca8a430f140338027002e0f341e48e3f0c321482748c0051b320f140368067004e005c30a8e431d220f4c2908e3a9d230014033806d1c89001600283cb07aa01b40348f7d02923f0a002c0051b313a3e1ec90509b73009c00b839b0a9e0e5a290c4770a41001600283c5004e005c6dc847707360e5c745c5cd057136e603680691d0e0f3c6dc8f749d0f3de40a48fbe8a430e6c1cb854f0a4136666cc806d1e3e01b40338ddd07b23c826cccd99079e0f447934d9980ce36646ef4e7f8be2193c39a4dfd879238fa6e7c4d509ed14860118017199204ba28ec5210b6e14726dfcf6302923eba6decdbd1f26061c74c4dbd8312060c7454db982923eea6dac06d00d23cdc0a28ef49b6303340138d9c87e30d641f84dad9b46369e6e98dbb030a37426d1cda31b7e061c6fe4da38312060c6de4da183ae13b26cec54b0801366603680671bc20f346ee4d038bc6113c681846a9b2f01b403480671bf20f346f94d9380da019c70783cd1c1536262a484f49b0f133c2734d85889e11f26c1c29506a1359e03480671acd36062a885fe9aef045c2374d6d8e2a0aea3cdc7a30c0e1e6a6b3c6491ace35b46b8cdd70296373a6b6c06900ce05446b5c1431bd9359e034864900ce37946e981471c09192632481550292053c76546498c923bbc0a68ec48c9305140a98f30827307fc32481389ac737dc0a18dde9ac305cc0c84d5d8d220af26acc149029e3b4a6abc3d11f0d35562a881e518aa0b326a8c55109f9353e26a851e9a9b41e400e913e9a9709642b44d498376351613381fa9a87110c38dc71b0da534de0258d369a7f014487d4d3b887a0ef21ffc0c1017e15f20b1c35d07fd03e607c818702c512de25b90c88e7b1cf489f467784ae19da69cc36b0b910406080801d055e04a205dc0bb01720d7402d80349a6f03b403b4d3585d62492523c193032e03fc86446f58d5e1bd2465c68f0d32193c39f84e30be122264448113022e232a444c889022a291a697c5f90bfd34ae02690d6857f0dd423786df0dc619f434c84eb0b4a0afa693c3751a4713442734cdb8b3e168466d4d1f86e614d42734d1da27209f42ba4d1b8326064402980aa9a2f135427a4d138d621c1262dc4f709ea017462d4d118562047c1684d0f8aa602941274d0d86f60e2c01a40b1803602c2684c057015d341e8148e2f079640ba62cc4d109d231643834d05811202342a881e504a122ce459805e9a071b64372847e9a033dcc7b682d51ea533fe09b8cd299f7045467b4ce7822211a2669ccd31cfe102c73d4cd3881a103c7bc4ccf8bca17d2663c02b227d228e16e80c501860ce41a5486186ee216e32c883b8d66119a3dac5490bfd1dbe7778edb030a398216ec2dd0f421dbc41d86050f691f662a587d89077182c3f4882d8c0a21823f6c67d0d291fa6044808d052a333a3f2c2a705791dbe16e87a10ede18143f647e38456089c75547dd9d3e08a47e947d9811e022421047c189a213a23b7c2dd0f4233443e0876f0fae08343ec47db86720d323ecc0c501860ce43ee8cc28faf023442d87d7030a061c77547d790b602240468e5d03063a423e8c0c50186023c3e2c33900051f0667387b7018e030c24b84ca85bb334416e44ad87d612b23dbc08f0116334a16ec4a305e60b7c3dc82dd0fa21edc3eb82a9057a1a5c359846919ee) (ReplayFast.packedGroup 6 0x32d48a443fb87f645ba8aac173055a46248aa8846883310640c951d596460df48b751d18fda1f028e5c533054e0b8c8e4c1d718b13d7e09b8f5e95e714cc4b446c98d9211fa37acaf30dea150287fc46d1a86348a87bc1d721ed20c61ba811705c620c25cfc3eb06ee364c5cf86df02b21abc87f8318a38f0d7c1cc483183ae20c2232c5f922920c640178464a38b166c09a83e488cb00cc23281cea35b007401791aca3630ab417991b0a38306440c991bf80a604ba8dec27b0e7946e608b8cd88c8717e432151b7886e363a8dac3e706de10728d8c6d7059946be09081e905a146b60978190a353181c4fd51a7908e02f468d48478632211c18a51a5871613e27f2c1171fc946860e0851ea33710dc200518d8bd246328ccc1c31955465e26a84f8a32b15246e7518f8a9213f28c6c3b10a3d41ae17182baa02b11448355007803a00cc1cb467785d22432021d0151d6e401c02186768f77030c8aa4219800a1eea0e9c02503a6086406a5189811600ac8a4518585de0bac4b151818baa176c2eb8ad8a2ff176c2ec8a1ea2fb09ac8bcc0ef053d45de18a8317011a45ba8bac08b011a0c5a8b8c16f229145be15982b5006945a604580890329459e171892aa2cb034c060829e8c870c4c32185c8a2c717343da515f871a0d742004eab889a169c7558478a2bb1524392515b82b241aa8acc51f0a36455e21e83baa2ab033c0d890ac99eb153c67a51538b9a153c69751518576453e34886e6a29b0d7420246c98d921bca8a5c053014d2d962a68d2e96c72d8c5b2514986320c548a3c275043945161728936a27b173c89dc54b1a5d44e60eb88fea2671a4c36282c1226613aa855c2a702260b8c855818aa26f41bc2f8513582221f9287ad0f5192544ce1b7811108f144ae21c8598a253017402c8478a24f15242c94aff8a9a2bfa41dc83b1a4544961ba8d27107720ec38248f983ae23e2891c5bb0be92dc61bb837516e1448608b8468a1a7434c447511d86ee313a88dc033043944664ec8137140144562d585af0a3142168779084a20f0c9c35782350a820a04880c5570b3143fe1058af899b333642374efd9dfa1c1287dca450c0a290a5b3c1d506de20c21c8c4fd09ee0e445b3480f800a203a87bc2a7057543d63f682c2a1df48242cd50eda436166a874c09104693f9666c8fe49a27045423744138826344c27550e78d260aec16f85f4a1b7015405750d585021662869c605111934e61b48d38a187024c20950b78d320b02851c44d08d1427602a80a8a1371fb416050958e0a1c1c34c86b30582169c2364efd8d6611ba773cee71dfa0614737508f86ee4262846c5e90a3142261b184350801421e2e68d2ea10b10e42be507f82b212c283ec451089e2fe283ac27d0b2d3ace75f8eb30b1a3b02839c52f135941a6172893ca09f034419b4b23871e2c8a814c7190d8a348a40fc005103d2d5681486090c0a2d52814cb570c1a3092355c6ab06112fce81486070c0a2fca814cbf50c162fda40ed0290c122072814cb490c1a2fda80ed1a70c1247123d9d0090c1a1eca804ca710c1228ca7fbc26b04453c8e01780310446034c94d4d35819e034469a4edd8062007c0974eab82220af26fec2ff1a31350e35987049a6b088c019929a99eb0e1468b4cf18e6e1a4436d82bd19db169c2344ceb887215e2641cc8308d133a626a8cde97cf2f9c5f64cdf8bca14625f3c56117cd2e6e2ad8567173533762ad856717d1319683e85c897d7117c2e44b9f88a22bcc5ccd0b708cd2d8e17689c0968f10e42cb4b4595ee430c8ec4b05960a2d243038b44960b18243078bf4950715645f54a0b94a2181c52649498746142242cc8590c12478242ecb99173d21668f38b6290af0e8c7914387870e10920f3c39103ce13ea421c8430c0e181461b4843a3b630ea419c6050c1629ba3eec7dd0c0e182c53848319d5611ba414c5331a4d20763028b46903729443028a4e902318145ad47e3839209cc11147dd94de1814536413181fe04c23e8c2770af11f162ea85db14551ece3028a348f6303946a147af8bb233b233bc0dd0ced1e3e3f187dc8f1303ac632473981121ce204cc04301311dd61e88dfc8e5f0bc469a40df81be1cba38fc44f19e91c760208a828e1f152c2cd46ed81ce1bb2366c0411db91b1e0d8870e8d6304144a44545810617dc0438ceb212233a40428cdf240a33749188cf10b7a16d42a240cb8bee17e40be80312242034494d81a9000503262fc80cb0192009c2fb80cd25361f12340c2ad062504360d5810c8cff17e43e8467988320904339c4cd0ce602aa0f9c05503e519ce00e801f043a034c20044cd817e030410e8033080112963c487790e3e020c0438081010a133442b87b10a9221240eb82330cf619e433f86930dde1ac4258841310860dbc1bb83731062206c22a8479094a04444088858899b1de438f87890e3a13342a48081010a1e3c3ba8ff70f1e075c3ba45458a0e148c3d744cd8e3e1c7420487b30aaa021c04080851052217440e86c70d9a19cc34085450a8e08cc2ab84cd09a607543d785e509f21464415c43b09122b1240ec82910ba021c0408413094620cc1b884a7103920a6302885e8e3b021c04085510a9a212c505871d0d62104c1bb83731066128440e47b190ae15343d8481783ae08ca408c2ef05851ea60e0913e8f13)))) (q (q (ReplayFast.packedGroup 6 0x2e0c61244c9a03a13244f3881d8c122862264c4c9103a2da42a585f919922d543d981d70936261c1ba89d39752182459d4987a42e364a07dc9e313ca27842289210819b46a44fb4011819a00444c380fb13a6302c60e8aa115b5274e4d28b9f135126965dd8bb515422ab207dc987019a00442fc817322920c640c88193003a044433984bb089a16c42ff91ad0aaa11a407d86d9181630ec56d86e50bba427a4c3c0cd00222642258c173235a452207dc1731906155c0c98caf0b31004600880fb02b205cc25884a7132a11f4228898716e22e324c3c4a7173e25ec2288a9c88fb11f44c38453095e1bcc4e98916932b26244d2899516de113c23386df0cfa324c89c891a896300442fc87250aaa03ec5a7817302b20bcc1a882cf059a0d2c2c8895f0222075485d84a710a62ac4258845116a212ba258c47d158e2eac5bb837309612b1e22990b50d8a32ec6494ab195622dbc59f8bfb240a2b1a59fcefd19252ac65e68ab117b22de409b83a318f903ee8a491b12359004607d91a702e60564253801108fa2dc46c986d90dde42946068609169503ee8d3817302b203ec23284a7170a2d0c5cf8609167d2d0e3048b42970b114c5c28b9f15392e1630484530d922a32232c60912b103ee8d38173135603ec5ea8b9f176d03ee8d38993173e2abc2298c14819b462423280fb16a62e142a587bb0996033421b84210a962e763dd809f21051eee0b587ba970b03ec5a98ad7170a2e743038c0e973b2fcc3038aa115bd2e165a98b838c0e308256bcc1317ee30945718aa1889e178c09b86c908fe056437381910db6339a07dd18915422da42a580fb1552027c304880315ae462418a81b1210503ee0b980fb004a45225bec5dd0bbe2afa550c5f91432218c5b4854b199229c40eb80fb1552027c431854b0bf2332489d918915422b5e0b590829553152c551c421086e2a5a550ca7117ee45c436b9149003a04bc08b8c9e81f705cc18a8319214212fc26080fa8e130bcc1a546f585c60afa232d1710e122aa4253850902b2119423e86eb88a22e645c186c9154111f65e78b5f156511963848aa922e214240ac84a70bf2477c37a860708fa114423285e515460dd441d8529180e1b2456b4509a3624702232c47d08a212ac2e5846502b22e64551447d89a22f445be85dd08a62e142f28cdd17d214a41d1847d0a121ab43754b8597a2114c55a84ab0b96305423246f589a2129c2fc91df1832114460d85d30bca305c9088aa713de2e747b8852510762e141b78a3f05e646c41678159031a479c37a4c1b938e48448f88aa71712486451f4c19894e17e48ef8b8113f62f545fa8ab90a66114c2f18b8514a246c460ac1590d912e1626881d7054e4822551cb850d922a8a5afc4530d912aa62fc91df10b21c242fc91df1552114460a85e5094e2b2460b8609167248dc5af4c17974e48dc6194c159552114425585f923be172c2328159094e2b244e3860916722e661ba8b8d973212ba564c60f0c0e484459e4aa98bf2477c58247098bf2477c5548b531592174c2f284a7171a2e2c5fd8c1f17b6306c60a83750a660e8c2678561189e1c242844b8da3ca2e343038bff183244945c84b8d97fa305c5c6844f246d4496227852522492b265648c1f0c0e306a8fec0c109952b268f291fd15922ff48f8921914c147f63038bff089e48442538b90a3cb2f743038be096a705cc18a832b065a4552554c5f91552477c5a98b578c12183c6114b5396ae181c5a95155a31205cc8a490a1004a12fc06a4aa9a2e205cc8aa91c0953f0dd45b949d389a21b148fe89d31552479454f4a9d895e1bcc36e8d9306ea1b2454e523b854e0dcc3f64b6f86ee2dba91bc3750a5220ea5b7c37516dd4516228845317a51fbe00287ee944745141748a22a46b43741bc8680a46702440cb51d5a3aa11e23f6c7ed0575426e0eb909b192548c651f8d1f148948be8538350a0ff1bcc38c8547041641fc18c522d8bd2172478fc4db1e3d232e2ed88caa3c305cc18a518586fa11e2899c05d073200cc0f7465f8cd6197a264c17309911d2e362869305860aec08885a523c211e20e8d18902e61b5c8a4831906f207423a4c7490e9644cc394472fa30a1cbc51944c98992211a915d13914c512c664983eb0dfa1bbc25844c7930a44ec4e3445b866e09f413c851c83a70a9c2ef86ca83a305cc18c81d100660c54196845b098e12ec0e990a108013e4e2a584249a870ddc7c98d431b2543a6234846702221394874819699070ab436b831905a2082c0888c82a05340a48ed48cb854e0b94327885b11961cd415d84e50be135b615382e51ad948a62f1885aa0df41bc3e051e38dfe1b6c3e091e308d11b262f186c8a44b0bf431b47158e2a0b02364c1370d91488e0eb890aa437113c268885aa4330a9c1718fe48fdb1fb464946c98d9212ba90bcd431925484e156812505e60b3a908c533224922968fe88a4a2e300bc8b852098c9e1bf43e0520786ea216a902c1371a05480e15382e3022e0af2899c44d226547f615385e30d9547e60ac8190a3e30bcc2fa51eb969e04fc01782b52291479e1f3841ea3cb075c1b98c92a3c704440ea82d09907320c8ed51e186de13aa55ec5dd0bbe2af250fc5dd0bbe287a85fc5df217d459e1759166a3bf152c39251db89a2150a8ebc1d704660cfc1614cb58bf2) (ReplayFast.packedGroup 6 0x6540ac83170fda407218bc1d713fe280c5af89d6832b0c5c414819486f30be402180110946125c250881f0b9e1f3489d812306f233440e9816b06db132c21b843b06d90de60b987b703a50be602180110b9e1f3489d87fd061a346a021c09f0022128c39782f9092e47ac2e787cd22761284021819102d605cc80484b1032e19cc69b86b88087027c00884a30e5e125c2398043062a0c4c0b58173201212c43a58719203a0de410580110b9e17e48ed84cb0aae034c21d851d043a17ac0e744b18962075c40e40438022027c251872f05f2173c3e6913b0602469c0b58173061e0cdc069826f04fa09e46c780432039074e0c981d321591ff605f80bd066d0fee2e387b707f612ea3e6c01109462da2021c181031a07b43e687fd00850db62e285c7024611dc1b6916e9053015c65e8399017e446a3fed22b07d6260a3e6cfcb1fb614fc7eb46eb86b60efa021cfef0376010a2a0c4d10a811b262e3916923a91ae670a8f4502923e8a258c8f91465027e00885f9092e0ab40929189059e0b4416f81d50dae05640b581730962484c6648197246a01540f780250066070c0e3831306561bac2aa809f0836322423c84a10d921e4421d85b90d72147430291810be21cdc37f87c10ffa30ba375d13d0ce51b260cb8555083611e422689c90c0e303c56f86c918411ae6293853522b225c2339c19700aa065c8fe80aa898f14d42988972896300441568125059e11f625182fc802311f48f78010895f17b4421447d8022181425784b1054a16cc15a82ad22760afc339847d13b22b34515883b155d11f6452845108fa20a2258c4af0022182c30286eb098e12c433987cd13b22b345158b9f03ae2abc4c3854b06de0dd420e86b9154d1f3666888a5173e114423e87cd148a152c5ce8aa8914b2814532847d03ae0b9415387ed089e0dd45ff849b172119ce2688a51157227ec5f081d705ca0a9c8e485db1ada14d42298b8109362f52263c9930ce617444d58b9f098d218639b85f08ce7174489d81730dae0c5418c8193059a0d1c33984bb089a440464146f3a0de17c2257c0110c16181457080110bda2fcc30586050bf212bc2e385b3055a17fc537855508fa10642288c22895f00442f68bf30c16181437984b114de12bc61146f3802217b45f9860b0c0a1bac2fc8cc90aaa2d4c611845110c2126c3798ba690c32a84608482988a213445158829148920ee0eb8d429053176c43046f386ea14d441d46eb8cf6004235cc49b0f7645b233dc60d0c0a2592284c26f066d12be228847d89a2232a07dc2a723910336229909e8023004415285b3056a0ab406680fb227611f415f84af0a1228445e18c1d15b6075c1bb8d930dc61a64835450989a226a42288509093619644c3885b03ae28642ef89d68cb30ddc54f450988a21344284898710b6075c5be8a188a130ddc4d244af948629a45148a6314e20ddc26884510bbe216a23ec9f917de2ec45278ab703ae134415f8bdf07d611f424d8b7f06e6426c2098111246511f65e9914511490afe0b991c081f7004406685b30bf203ec41841d3817e02aa07dc2ad01f62fcc42184bd0936074a07dc5b3054a171c2fc85ff17e6106442184d115ae2df45c191450c9e196436c86b908d204440c88159095d033624e80cd094e0ab415a80fb238205640b9899508fa114425786f30dba448207dc0cd094e0ab415a82a5238205640b9899508fa20a422884d101f6287c85940fb948a296c51583772451033624e85b322760ab415a80cd01f614242538159061a05cc5a7834b05be07b433d88290dd62e2c89c8117057d20a652a8a251542297a33dcbcf17da27d45258ab315e6075c09b8f4881f703342d9913b10b103362d9913b055a0ad415280fb0a12129c0ac830d02e60d2c1a682df05020334414894908a219ec4f289fd0d9227524f2c4512422181c4f7467b8b760a940eb90e7057619ec34a86970cfa1acc87487c0929344e43f6837512d920a64148451129248443038a3e9293295c5508a26819b282c06681d7131e0aec57991d083a3181c52840fb8b6644ec15682a503a227944f38451094e252451080fb1592182450b4a2188a2075c4c3837515922e9c3048b3893cf279c2538a2116ae03ea510ca2106ea045c84d4a219722182459a49e7894e20a24f2c5f90e4a171c20cc173083212ea4a4c45109a2252452b8a3b144e178c90349498c1e4844518482989a2294c5308a211472113c2f1910b10511bd6229864e899315644a441d18b6644ec58240118022127437a81d1203a279c26485d114d1074637a801103a212744f28b9f13052796008849d13c312f44d448318aaa17fa37ac01103a212748b88bb117de12f45ef83eb0912130c24d8c991b1e0e545bf8373209a3ef47bb9053079e050c71e8d2b1e310746008849d13ca07445f78a69099328440eb849b1742045c37a8ada83a3279426484d103a22a720e9c9e108a2278c1ba9211130e28540eb8a6c83a307448b8849b238205640e98a0314c62b2c4188b8e83a7114425786f30dba364c1ba8ba9154a074c51e4a9d906a07448c484c30f762fcc2a590a71552165c1a6809f0f21279e0e88c1d08a2120c245849b196a2e840ac8b9893cb13242e8913b03a22fcc4f085d122761144241848b093632d40ac84af0de61b746c9837513c72ea43038ba493c3)) (q (ReplayFast.packedGroup 6 0x1d2427d8193032e27f48d18071069528c615682ce944b06a48644a21805e2b523a4c0c90326065c04589fd01fe468c02d800306db0d7401a42ef85de0db20f5c40509ae0d7427d41df852a094a08ec5490b9a022408e81eb03be1d242ff80c90952131426190a7069a48e42cb47498a92173409285ff0b7e170423c91af05a20e340f29245015507ae2a481eb0e91280e2de84f683d7015450182df023a34dc2a485cd0bfe17dc6c1835103d600cc87e8e98919703bc4654a0f852a09341a68a0b84ea088a0fac1f51d3d280e69b85490b9a17fc17d860093fb00cc01785f72192444c0688195a53e000a08ec1df023a34dc2a485cd032a17fc2de84fb13fa046c16584030c0232640a583fc93fb0fd42018191141e050c1fe472f817a47f20cac11d0a9217340ca872f09f506560ca811d0a9201540f584d909e9250e13e857c85db280c50c423d965a0c7457141958a921734052823d0bfe17dc2028331000505c62318171032908f6052811d1d8e34dc2a485cd09ae13ec0f2823d048617fc2fb855f05fe180417686a11286185c30e853f0c0a282a350cb471b1d077e2a49086823b015c04485490b9a1a846e789fd013a077c12187031442165406491f7070215c401a80d5023a05a2510cc5f0b9a02940f28703212e000c88991c08fcf41c44a48a20899b13343f349fd93fa166a510c11b059d287e18f8a74925325044a8831d12c920a641489291255282e5b18a68940b04242e44a039876083459646a18a921a841cf89fd81de43bc14d49f5879a0f6471449e78906122c0e249e589ee171416649d589ee171426b84d905a2269608d8034932b0bf41664949855e0ac401a481d870220724a1c59f0bfd232e1ff85968d431eec12186a118be44ac8af48a58afa1662414c3210646250a410c27b04051a862e685490f76090c2ff85950b3f1a8400144678b3e119a40ec1250f991f9e57a8323153105a60b481908f9b344416882af00691f2e09282d28f7715243a4c5cd09ee1cbe2de85fe85db1cbc17689c88e5f2db41778a3485db0bb449346fd863e0c8453d46f59c4a3c340a78fac8d9317ac2e446c592c61ade173893e8cef2b9c1918a8c899b0c8418f8a868833207c002860510410fee8b3890d05ce24421bcc5d516f90cce7b3897285f3175c60442b38c0a2caa0f9c72f03a70bbc33b40bb86561f9a04fc5e90a35010e5068680802317e400885cf013e010c2ff81d303e6155424b80bb05661284177860505f22f1456e8a1317460dcc15381d70a6a36e415d42f989a20be45578ac110522a9a17cc4d10bb60a9c17c8a0506f2280437a86fc85f30a9c2ed84d103ae47246b685351712114c5c842b38942125c33b917f0c0a29ac51f84d10a6a44dc91840bb8bf2173c2ff8cd108aa05cc25e82f9097e0c5c0c88d1b03261eec15282b3056a0f9c6d89089017604440768091027a48bc25082df07f6181419982bd08321a545e28ba30cfa14d440e433393e6446419989ee883313440eb82bd220e1a521fdc60514b628ac51f8a45026e0cce1b988a483e700442fc85cf0bfe07cc24b913b03a6027c1fd85ed10861344302861b066610643058ae08833075c2ed8d6d0c16114c60843fba27620ca1b6c2e9145507ce22a841883a7010c2fc80110b9e17fc0f9836d0aaa128424b84a310761b142e382a503a60fec5088c1d15b630ec60581d70bbe1f321fdc4cd07f61adc36487ca83a7128c41d849723d6128466881731ac20c5c68d8193024611dc844829901da074c18d88cb03ae0aec347869b0e922b6c61d90bf18151d261fd8b7d0e91232e4ff89f113da0dcc452813713ad22967bc8df1079e3dd23a4c4d103ae1d2488086028d8b0be4362483b85c624fa362c6c51422307456d8c3b1816075c2ef82a70f991b1626884cd07f61adc3e581d70d920a9c55683eb06e613ac362907e8f9727fc4f8861f13ad1b265be81d705761fb434783730dca2ed40668aac8d6f2e1c552861f16e50fee50c8ae317520fec5e544cd9776280c5658b8f07f7075c91d436d8946125c25085cf2276207c35b82a507f61b24088836d05be133460e8adb1876302c2ef80cd229e0af2266c7cb09990db636483fb092e33441a5832d06d91f2e3e58b7d13c6181c50a84d123920af4299868f0dea303a3e5c7cb17511ade251849716a61adc5088c1d15b630ec60581d70bbe0a9c17187cda2a2033235bc4a10946173c89d84cd0d6e272430382e315bd1ade26884a3092e12842e7913b13c61f2c5be860715be303c15380cd08a61ada3e5ca19187a2b8c29980fa899b30845018acb23962e3a0f9c0430bf200442e785ff013e1f342aa8cd10942125c25191eb14d227343e58a59145228f4521813706e6187c531845502e6358417c84bf062e346c0c987bb08ee0acc85384cd03e63d1c7ae82271ead187e2f1845307d6187c06647cd8b9e44ec25187dc8e972ccc09b8a8a87f7171c591817307f5010e3a580110b9e1f3489d80430bda128424b86050c1a40745a68b41167a134417788298bb2209e29a91371a3d20761b98da08e97010c2f6809f0f6519ce2688d1e82af0f2c0ab44b18baa176c570437993e6347c4f7431782e612ea17cc45502e645240198195904e12ea021c0110b9e1f3489d84a3013e125c250872f0086171c15282f906f211e41b78d612012) (q (ReplayFast.packedGroup 6 0x3a96044808d0f1d3a7e2dd8fae9bd3023c04585b9097531be6378de89c4311dc1cd4e11a2e60e9a14dce9f05353146046808b18a1370e6e18e11045a388274fc57504a10e462a783909d2f153c27a4e938a9a1c92744c38d1da62d02605cc0b0975378e2e685d11bc538166358e051b5d3a1609a83509bf737ec5274db187ae0f641e88d911b62366a6dcc3cf07aa36e270ac60514dd36e66dc8d9e9c0b0f3c6cf4dfb86ee290a6fbc5b314b6228a071c0e501c635926fad07b0a3537ae30289929bc7090c0f64dd78b4a0aea6eac2ff1af9374626180d49b7336546d8c05d1ab936860dd8d7184b207ea6b6c417073935ae08c88c08e1701443854d5d8b9a173c3854d4391a2045c4464d1f8222173c2e88d1e8b2b15c42ca4d1fa2d21ee25f4c0eb17d10c26106830899cf173c2ff4cc784f2437489f81cb059912d6244863086d30da425a929a995f3cc425d472b803a1caa656c053015d324e13c873c991300cc89f4c83855e0b3263ec55103ca373a62fc55109ed294e0d58a52899314b42644c4f873a12841cc46618ba20bfa0ecc5fb049a292a0dec0e304ae06f401e8227050a19840ec4487890e1cf256bc5cf18c5012e0258ad6988b06541ae800298674264617c44f2161309619182ab06092f0621f868895df2bbc5e081871f192d862a784fc95df06245e04a9596c22bbc1918a94983b036402f4c1b84ee088a60ccc191ffe41642839060983330647fd850120013066282850320b5305e60b818703063a5a60bce8903123e425f7cbef1ccd2f865f08e5a982b007c03b4bfb9dbe06147794bef9dea06147704be19dae06147744bc19d26060c742452b8a5626cc4e2852513752b2e4d9892503ae2422295cacb136214ac4d64acb8a4e14c44dc48c3998e0352413c2cb06a1005e23b80168d1309f42bc465b85961b82223c1b70cba1a2210dc3810aa9058e016839881f3181430588ee81b7073c10d4017904e2fbc00b81431186125c2e7882b180e054406d8091067637dc1fe8df3151a10ac07c819f033637bc6f18347011603cc56581631bea103436686390cd6110c22380050b121e446fd4163995a10dc25c816281f3010406d81b70cb644bc8cf8097081210346fa843702c612ac25c80f91bc5284e017813e9187053c413c497002e128425188c3142620ac603882694272fbc00b84a10946230c4158a12918702440cb88c3118127be0a48ed4802f2fbc2e784a1094611dc00b89ef1782278c5b9c54d0a9627b40498b7297832fbc4158477092e06140c48c15169e209c509cddd1d5e377a4f7c18907ea17fa413c1491ab20f3c768401797de062423b83f50b9e17fc3028477092e06240c28bef17f6125c00b85d9133d005e23b84a110560dbc3058827174e27bc00b8c1493df0dbc1c68c2b182e30e200bc1ab030202444f78551002e05dc503c01b17c1209e2a6854b104d27be50b80931791209e2a48bc1012627bc5038a1309a2209a5e0cbc516ea2f0460bc4d10a6a44dc2734c159dc23b941e78dd097f706240c28bfa860f0aac1834bfb85be05545fd8b4f1ba130368e7868105f5005e0d5808b0aa2154c00b8399004e00c460640178356022c00b801b181b05e425f8b3f01e602ec1a64c0b835605da603c1af02812ffe0a88bfa96ab2d545658dd497f719246b84bef80a2128486b4beb810a020c7414be984ba43c43c44be180620e625efcfe30a7e3fe25ecc05107c601da5e1c1c904e644fa5ddc7a9009e02fc83c4bab809a04ba5d2c43506c6084a5cfc00d002615a25cec36b097613e45ccc35d23352e362a6824c971703f409f4b8984f6081a5c2c1ad02812e0e08b8d5c96fb04643f24b79885211125bbc6e706de3b0a4f9d123059927c64f989f096df136c1db851e93e718144f9436b8b8612ec1b5919a968f134433e86af168e13a25b6c5f719911916075864496c706340bc4b5f8b2217fa5abc08d0112092c3bb4049881601225aac14f02923b22361c6db0d852d4e071805e96a33b2c7478f730eea3b6a5a5c1450286383a327c2a90c9d2d1e8ed81d5041609325a1c5cf0b9211cc168478984ba1e220f3c55303cd2d062a78c448e7306c439c409981ba026238ec0db0e3908460cf8210967f0a4c14680d49677016c84b812a9673136c1dd4b33809a01da591c05b072d2c16876859295eb033c068857888470224047842295e709ec2ca4ae78b7216ec0874ad781da02aa56ac4d7070213d2565c14f028637aa564c5130b912b1e228846c903b0e4c40e47e38fc6146c2b882229563065c0c980ff18f12aa62828970953f016c097423d847a2db254ec03502de45da17ccf8b05f11f9e0f487e695330ba44954a5f832e064c08d8a5e845f08341174a8d8c9238146b58dd680e301c453dca7b139218344b24a7b8c0a0fb6304896280ff161c03f83ec94eb0bfc7e8473f8d321cfc2f84a6b922e244c1b8891494d30e0422b847894c717a45f54a5f811600d252dc08b011a0c6252ac3ff0b311e3e3c790031d4a08b47e6436d811e0db2529c1b10629273e190831f139d292e2c3800303ea101a51fc0b9018a0a6a51dc51d013e18c251cc52f137928d62ff91f3032528ce02890d693fb033c88b411d8a9213da038c11d0a9217342ff8193032e01c48d18b0080ff442403f82290abd037e02280de80e317342ff85bd1a5e) (ReplayFast.packedGroup 6 0xcc0e681cb07c212141dd80c100ed0396072805e919b03ac2c684489167089c1434369886e0da203ec35906ae399c73283df00f922560428e9091170f1486b484f804239b23c5c0e71cad1c8e72b819d109d087e2c185030f160214041800b1cba3954391830f04ea089410f478b84b2018c2b4919d037206fc11291471cb90006281878b0002002c459484f9ca612545a747899cda1af642787890b1203ac1e6842b0d7a1b4c22446bd8b1214041e686bd0c1a14ea427c3cd0b1203ac21588950d1920b62158e6a902b1ac4223ce550336395a13fc27f067a067c223480d80b204aa3b7caef0edd200654a8b21063a2b623ffcad316b60c7458d47f98ff22a4c1918aec8ff30c8418f8a7e8fe72a54190831f1501121624784850b91133626689d113b60c8c4f444cd939e276418e89de847b133411e47eb817a41e23f0c7e10456089c73a47e19ce208a47a1478d9b7e05540a68f348e37321c78d46618cc23c942078e6a8cc310442058e68852f039438d87c8851f172c2e8829505fe0a3c3c68cfc851f0a3c14a87bd052e173c2e88bab052a19843f085cb0ba207cc665814319511f8614b8c988f7317342e881c103e119862e586608f6f007c1de428f8b96174414a82ff051e0a5c2e585cf0ba20a540f991bf0f6e33f23c6c5cb0ba20a540f9428f851e1ee401e85cf0ba20a5411287e101b23074313919f012a0604096878d0a411fa602e839c8fc3172c2e882ff03e632123ebc5cb0ba20bfc0f98d188f8f015c2e685cf0f8d1f3e20587c90a7e0fce368910507e51f1e1ae8d6c8f730a543e387b88f93102c5bc47c7852e0a542e585d10f8e05546fe47c78b9e17440a78c790a411ee62e585d105fe07cc67e47b7829e14823c5c267251d0a5e2e585d1052a0bfc2e885cb052a07cc14b878b01fa332c3cbc14919f91e2e14b82950ba2172c3c5478d852a17442e581f305fe053c67e45218b96174417f81f319510a5e00d8297052a41e43de428f852e0f1429087b7051e36bc6c88d9b07a201f4633428f8f7200843c687b70a420f1414b828f0a9a164c6338d911b621e4c3cb82508f730a543dc47b78b96174414a82ff0f8e0f5c14a85cb0ba21eda3e3c2950f1a1ef62e585d105fe07cc62b47b98b96174417b87b783e635f23c6c3c5052e01ea290c3c50a420f4c1ea85ef18d514861e285211a6e1e343c98d9507b231723c9c0571ab91e3670283cd07b23182290c54d0b260f142e685b30b9e0a5c1478793072a1e3421082510a420d7421c91cf0736007452982228f2f16bc2d585b300da10f41ad8d5d01aa34ec00e8a530fc51e4e1e28d9507b201ec62e478d8b9a173c1ca805d08420d741cd478b85fe07cc67e814f19511e1e18c81a906251e0e466811711151dee08b8115111d1dde08581768ecb0c8450f476195722c2c18e8b488eb72c3c560831d16991d4e48888f912b519263248a8d17fe374c0a38de48e9f0f3c1e38e408e1b03c403e45ef81e201ea29ccc5b072902de0929168804314e43bd8021016d108e2a78422816f02dc45188008513114408a8468804333440108539016e18143e74021816e0a24010860d11461d6c3eb8c510fc21c343bb820d0ffd0a2605b87d905123144306870d0eee228c3ad87ff0ff21fcc2f787e08e1b1fa43c145ef841a17ba144c7d90a7200a400c8129051117be0478089011a022c0498ea71d060fac0ae87ea85131f1c3a987bd0f920fac1444539902a14e400c8029056e1c340c081290512031c05c8089005a022c08987d9092e12841dd807717de1e5c2f783d11b4d17be3db83eb10190a26047808901160a242f78f9503123a32386c08901161c340c7874e8e1b0adc04480290032022c0c981288a730adc04480290032022c097818f0e9e14e440a82b7003200a409780890116063c3dc85ef005a1f64627870d190e1e2a386c08901163be477281851cd514e600c8815016e17b40168539078a14bc25487d9109e3b1c3c945398a7213fc15b808901160064014812f031e1ee406380c5005a00ac3a7878704062f842828bef0936084a2f7c08f0112022c1448ee28a73138440a857f016e14e438691310bde0adc044808b003200a4097818f0f721d843eb868517c21e34062802b105a080a3b0c7650ec220b67638b672329205605b860b10591ede3db84a11029108e1c68422905b20b405b48458112023442248c3803200ac0f848018c1a182c40048a398a2228a010c7b7004202240168029003200ac0958a5f025d1e9e2a58592853719fc06280b905351e8611582291e0102de05b80c7005a1e8424e84a7077519be2a48b048c5b16ec2e285188a7b00e429e8c1d0cde18b23c0cfad02923d823bfc5e3026e1c022bac3d11d1d02de05b87a0853715d439240b78f4e230c05b8dc30f0102de3d388c31b8a1d3c3bf8783018a030c180831d065e0a6c05b8cc2853703143d380c306020cbc3c1877f063a02e4044808d053537163bf8783018a030c05c8089011a45a417a8c5105960cbc3c0831d05370a6c7528b569b87314417a48c38186031c2fa85e71bd2132a3d3c8a30042030c06380b9018a230c0448029003202340458c5122ea190474f857d19a204a43cb87a70f261dec3a7856702263b9a19fc33f045d36f62828e4697df36f45f74dc19b86384c6e082271b89384e114822b1c25)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12e439780d48343004c72a800101a606840438e690972132a0d0c00b1cb6003c729806104be45ec8e181a11cde09dc3258e5c83430414733825f0a0e07f2005ce5707e6084c1398e5d010a097c1368e5f0f16003c72982791cc6069400d8149001636ec1d890d682cf004c72a8031005e02140438e5d02ce39a20bac56d21ad059e21c822302ea4a6a0b2c6bf173e0eaa009c1051cce20b40b28e630052004c72f83a5004600043c5820101aa003c72981a101060564030825f01ea00c400d920b225e0ce4180916f02ce043c255821082cb004c72f81651cb6003c72982db0391004e0098e6f001e394c014800104e20d54100c01306ad07261d2878b005e10cc10081c9090e3972223c4ab0e5d10ce082882d1ccd0e963c580131cde059472d800f1ca60414733827d04ee398c72e82db105a0802034c50f1cbd004e2b181051cce10cc0b28e5b0a0e003c72981a10106018412f8795239a1dcc36083a500d2004c09b83aa874b04147338433001e394c0d0825f0106059472d85070ded05960b28213805e0812108c45f0e5d07260078e53010601840e44201801e394c0418061060607261088e5682cb003c082815902ca09ec1f9416595ce18b428c85c3021d041600d81051b7604261f090d6820b0724007c031001e39bc0848105092a399a082c165001e39bc13d8e5b020a09dc72e81bf04be23e40fd410582ca003c737827b1cb6018c0828e5504fa398c13b8e5d060609c472f878b088e034c041825f01ea00c433491c3225e19d48bd410982ca003c737827b1cb609dc72e81bf04e2397c3c5827d1cc6034c0828e550212041c12f8c7318e213fc2858e670e2608040fd400f82ca003c72f826b04da397472d83a50cd2084c27f868484270e943348165001e397c1368e5b04d639740df821300d2399a109c165020a041c06980310926084a1d2c1051caa05940078e5f04de398c1358e5d060609b472d81bf088e034c12f80f500624644897821702ce14fc338400f8212041c0178c7318e2003c72d83a51cce12d410243a5801e396c3c585171b76041472a81070212097c01783a50409145e0b280bf1121143e3c48e6a801f0384031878b088e041472a808304be1e54345850f1cc6395c00786ec8a1f1e2c10f8e6c888f0414223416582ca458473141658a2e10fc0b286510a2e158c0828e5506360fcc72d8109020e00bc6398c710cc613fc2858e670a1e1c4e0d1825f01ea00c418188950ceb059c217867189564a6c73446638afa145a24ac4950ab9059628b8563020a39540d183f31cb6018c0418109020e097c6398c7102ca39ac21584291cce39a424a850b1749145e28b856381d239aa287c50f1cb9145e73781051caa068c18d83f31cb6018c041810704be03d4018802f0a1e39740df83030a2e085c29f8e6901c205943288167095643f228bc08304be03d433a91910ca2482c0b38433086212ac73390911cd1143e18a8222896b143c28b85c8890f0c0411143a598e231cc1d28e6f086613fc0418e6d07a220542b1425f84be09541f9c02f227d0e962868ac884bf09540118029005e000472d826704b2097c7378e5f1cba0e9410e8b1d0af10e9672d826706af10fc73741cd885a39a433081cd0a7e0d5c1f9435592b6287a130c19d1cad023e7328e6706aa10ac032808f078a03a40008437074a39bc72b83e500ce03c44ad907b239e09bc72d8e5d1cc6141c0cf8e1104c10e9621b800104e2256c1f241ff919a39b20e6c0e91cd219840d7c4290885069e21e800104e2213c4ad404984b206ec0fd86690cc610f424484b510560eec7348e6506a601220ccc00104aa09744ad8e5e800307fc6dd8001078a121a000c00103fe36ea000ce6b000210a473481af1cce0f8425a4001874a069c6dd81cd1cd603a40d78e670002396c0cc80bd07c2083c2f78e591dee397a0e6c083035639520d3ce57039a020c72a81a71501073673580e9074a000472d8199039a4a3a074c0e91cad0e9627f80011cb603440678e6d0a060e92323c1c3046e08721d2c57d1cdd09961e383a4835f09940d78e5284cb39ac21580011cb6018c0cc8e5701d206c40d58e631caa0994041917b22e605246dd84870adb0f141f18e6d0e263992243c0bd00f5073613281cd1cc5073e0e7822283ff06bc0e441cd835a07265408e56800300040e48dba800307340678c7318e20004737820701ee144c24341cd819e44fc05e801d20f2395c5408dba839302f40678d4c800339b40708557019e000472d89e91ca644fc10380f7039a124484640e1885a39aa000c2670332395c070800107b239aa012c1c91cba00ac01282631cde07fc3c8455d887a084a0ffc25714be397a09cc1ad027903de509913e80930124736400b89fe002c735400f8b0639b2005c2731cba02141368e5f04f639bc030825501a6033c075842d0b1247349058671225e15b429f8e69099612ac25c8e5501ee0c0c0b34009834a018416d800922f6191c8e1800f03fd0026004800b02710ec623d84ff078a0ec473380650ab92a060a48e52940b04f40838a0494ff443402f4a5f81e2287e6dd89e98292395a3fec33b0ff9276e0a4813b1ca5274614089cf87c203ca4adc06701e2035212dc19f04b61ad2130c08504c245ea488c35f18d9222e1e38e6500a2222a47cc5051cd9072e6388c73003a) (ReplayFast.packedGroup 6 0x16c76e839a851702443f08f41045a3d52143c8b5077509de00e802f025509ce0178033200e0e441cd426381fe064a130ccbb043e0dc44b7425f8242046c78f425580b61d0a115c2cb18f1087e25b8cba842f1e0c08a81131491084e18e8323167908462a18ccd0609080e2a68ad684032c7c0f280e082f303fc0bc40a980a602a20ffd123059d07f645a83be83f7315416841f98ba217d416285c883ef1bf454741db83b61494296896e83b725c429989ac839b14a44d841cb8b5616d483641c9806608820ddc02f003607ba0dacb1f09f105960908164834f153414a859a834b252416841a189f21714168419b86ee139a0ccc38f08f105d626a91a482cf0d7494d416583c6008a012c0251d623a841138ea8821323b40898a6c81eb06ac86440e98b9a3602072c295069103862a884fa811f0834612407d854e3f92027c1e3024e0b42024c12d151900fe07f8b62804b0094802822b1fa9009611682291f9d008e15682d0802700fc1ea80e4801f00fc1ea8296801b2f0c4af8250801706ec01e80e503b619943154009807a29fa000c001001e36ea000c04f09fe0024000807d1cbd00067358009009e13fc0248e67001639bc736802100ce000421583cd0b1a004c13d80d50872008c73486d306b23842004c04f001639bc0478e5b0a26143473680f11cbe39ac0248e67079a10ac27f800118e631c40048e53119a1b4c8b983a908f62812004c08f1cb639b40788e5f1cd616340248e67079a10ac06b804f09fe019472b80670012067446686d30daa1b3c8b9868b074e0184376800d06b2399473186b51cd20144012836c811f012473380e11cd9013e0248e671cda013c72d808f01c303c472f81051cd5023e736804f001639bc01080670002023c00990811cbd004e72d80491cda0084033800101c203540098e6a81c339b40248e670a0a002c7378e5704ee09f472e8e630d0a422c376408f8092399c736804f1cb6141403e808f1cbd01f60248e67001639bc7368021000203d47358e6901d210ac1e68359074e45cc369844317b2321a027c00b171239ba024c00b1cde01240278e5b03962082027ce6d001639bc0d38e5f00fa39ac2c68e57009e1b5434586ed1cc61e2c12c87fd0515013e0248e6d001639bc0d38e5f1cd616343c5843d01c20f841de40499cda002c73781a71cbe39ac2c6878b0042019c00484ff0a2a396c12c80490d0e1a348e1866b03f606e40dd8e59009e00d4070c35b06c6399473483d30f9101260708e5d001639bc0d38e5f1cda145472d82590a2213fc03e8e6b0b1a1e2c0108e57001231cc638828b050e0d0c11289d11cc204240248e588213019c02781c3241a00d416288b481c3002c73781a71cbe39b428a8e5b04b213fc735858d0f161a148e1868711663964027810880fb002c73781a71cbe10f473680211cae019c00080d504aa09ec13b827d1cb6397473181bf00fa13fc0fd91c30d0e1bb4047c58d1cd501f672b800b1cde09f4731819f04ee397404281a71cbe39b413d8e5b00c609543c58e6b0b1a1bb4343868323861ad4325842905b639a472983630929002e736802100ce002400584ff0a06140472d8e670412397473580e9085a16040478e59009e07046588035017e0d4c1ad836300fa399473483c50f9d023e736800b0a02399c2818e5b09fe023c05f81cb0405023e736800b09fe14047338e6b0b0210b407485031cb6082472e82630042000403e83c507be399422481cd0daa10d4345907b1166397a03ec07718d21eda005ce6b0016399c73686bd1cbe17bc0058e671cda1af472f83cd0b0203a41f18e6500c245cc369808f0f9239a2005c43b1cda0084000800b1cb601f472f80f120f501f60058e5b0396395c8a08e63033e0cf4735842d1cda160c14085571cd616643ce879917d1002e72b800b03361c8c72a400b9cda00840cc8e570016397c3c5858300fa1bb473180e1043d01f60318e6d0042019c00486870d06470c57581fb1a9239a40dc8e5906c6013c01a400b9cda00840cc8067000203c48e7895b1cba09bc731807d05b6002c729407d8d0a19b49138669220a03c4004800102ca059c0fc807d0651059e3428669232206fc72b831f042e15ac0da889482cb002400081f7064a01f672a8301219212ac25c8e69086201f41fb410584b210ac1e68505119a1b4c8b991c30e8103d621c827112b501a602790d680c310ac1e38710804710ac44581fe8027399c3c48356801f002400089db1cad002e0048001027500260828e67105a395c00480131cde059c2b1800b1cb60414733800f1ca6018412f801b033a05248bd8dbb22e605d2009c1051cce002c72d85070ac6004c0078e5304be09840b240098026002c72d81051cce003c729825f0ac6008c73785070012398c13780688047004c0058e5b001e394c12f80f504fa09dc7318e5d034a0b6c1f740138ac6003c72982610016396c0828e670342398c009826f04ea09f472f8e5d1cde02140df85071a95004e23d80230016396c0d08e63020a399c47c800b1cb6004c72a800f1ca6018412f802f112a15a472e81bb061e18fc4288e59194e089419d90f31cbd06860828e67001e394c23d800b1cb60b6c0d081c91cde059c47c825f00161bdc72d41c98342002c72d81051cce097c28386f70047004c72a8023005200040438e69086e)) (q (ReplayFast.packedGroup 6 0x244254ec197152b015c4204a9385524722205c261060205345498a95081a102c75a4a95a046104475b43018602392420584111b912a4e75c9031081e4092547c27106992a3617d835085c30b844964a7f94fe28f2540c0ef054129fe0eb89ec94db34dc0cb4a5f83520642527c27705a11e0e07780ac800b00143c14461800a11822b4c0050ad11d060028740836b00140da41a5800a0692100c005040109ce00282729497001478f4a49800a48b212fc00504bd287e00290a8922300144884a13800a3742507c005163d28260028c0c93d3001459f49e5800a2a724eac00513a90db6002836c8fcf00143f340bb800a02ea4a4c00512912076002881c8f9b00143e649db800a48ba1c8c005072127460028d0c8f2300143c849a5800a429a4b8c0052105258e002907081ab001406a4035800a00d24a1c00520c923e6002906691a7366400848cd85ce24b245cc553199122de267801091670ddc45c48b189a20fba431c5570a81218688e8860907f154c39246898d124482183c15d051230fc18348358aa6029412846598a4e25c215acb7f0cb22e52094c2b5055a04a240fcd6b16fd204e1bb8b30901f076c4b947ef8a9e10923efc00502422692180c3011b8d132626984c88fa737e40aa8f3c8f4705340a58e0e8f3707942a889e48f0b153c664419b8a96339a064c8b105a101f609288b1162d01b62a58cc880cf04540cd402782560b42002c005094e01f2002c79b0192458c3c2800505be01b403380271ace10cc5a84219812608d2002c00500fb1f7c30287a2800b127425384a3101e0014409844f00fa1f4c09b85e31ace0444677407d894600143f782f3093a129c409880f0fa601f410c47df903e01b403388630936128441f883507ca113c1b790990db21b942ee847f026e1f7a458c5c708f12256055818e8fdf1e8c30487ee912702942a9825291171544392484f824a20b623c85c7059d1e363c68e26900f1e346f8814b1c11200e2a68cc88fdf201c40184a70fdd200e30288029043115431e43118b920c4406d481592ea26cc29489ba8ce319c47268edb20b909d62e285bb0b82171c28f91bd0c5904e613a81388fff069c26346719ee619c472247fd8b6e13e23fcc0c101551f8682590450a7e402a3e7ce4b1f8e05247c247b78f6e061c0c28ef88f6f00040c18e9c8f3b17f42c944c78f3a131c7a989b08f3b27147a889748f330e6c1cb854f1b9d1e5604080871d191e2e5e186808bab17642ea4789810a02040438ea68f07419423c44638c0a182c5e444618bee172423184610069098666982611cfa10447c147818aa6109235fc9c512120a0c4b1403980be00e401d8000861b06a418687768b0b161435f88ac8ef7431c2f84773a446249a3a7c8f10c0e23b23a4cc0f0c0e304a3a1c7a100011d06198916f108d121e0d6834b13f9117e243845e8e47166c21080ef0d85066e1bb8efd03351c4e0d58437219600c494f47118b76171428d46c38842365c20e43dba1321b0c1ed46f78e7e47b2376c76515f9058e00c8162866b0cd413790748dab1dec469811314a11b3e01481288b0b161435fc6bf116e0c8c44946c79a861b0608a8113149d1afe18f831d113d1af677d8b4b1e791ade7868fad02863d82346c46f19ae1062344ccd705811a0e3fc87fe827316ec2d985c10b8e073a083c1070271042e085817c8bab176c2ea8ac08ceb0de42f18ae2839b14b40e6429b85e60a6a338c3cd0e9d07662fc81d88c8b10b4322442f8bf21d22008c4e100210fc621783f084cb10ac1324239847245f203fd12d00fd19b604492a48ccb152c20e4663852a2e3201cc039183919462f48b6e8c9710e43e842f98bda0be20efc54d03bd18fe0408bea887b16d42de85730a3e10f42fb90910d12000a2c7c5f7087e163c848800300e609c46d58021074218ec0d8895a8c47432c07f80cb0192022c0188195032e09bc95345a98a9a283a066c5dd019916462fc8a4a83eb17e40fa42f98baa0be2178c2f10d6d15b629a90728ad70d6c1b284788ad30164862456380ae0d7420b8398840f09e4103456185320e7a292c1c318350d562a6829506aa077a28bc5e519d2353c6e7827b0f51144e04e80f28a1f13546a7851904f60eaa286c2a50e51141e1558cf889d3154c67344e7822247e2267c5531a5d12de8578480896b1a6c36c44958b2610fc5824493823211ba243c4871862159c61b44878ab61584616445f986a30f42ac8c3a88931e0471244439f6e3db40a48e2e852f11dc14b4435810a2822219c05b1c410a2e14587e11ce510a602d8477212e04ba20cc2a905810fde7d48f4d0292386a192c62306490fce17989f287df0aac39443b1885611121b1c1d70dfe1a446eb84e886ab07b40f8854d24290d4e21f81b10326022c363819701fe0d8c1a983550ba2173c5e090a7175603ca1d5c43f0af10d561b1835304fa06c40c9819701fe468c045843f067205cc18684cb06ae34bc2f48355090617221d4c9c5074f18144e343a58c160e3e30389c886c7064c0d8827d087e0d8c19c849d02e6132a1b1c1b104fa10fc20c849b06b3132c0b9833886af10fc4a143559e3e269c026859101e50d4e66887908687123460343298226045c4584325899e17842d44305870a2d820b3c43702cd0c0671f840d1c7909866698f76843f087c130897e852f) (q (ReplayFast.packedGroup 6 0x17821c8c7950721207640e8775816e1dd20b8c03102e11e5626b8b1e8617020c3ca4139861604e2139c0bb1411096e00e827281cf039c12d427f81ce09fa2f0c3d91b71080668282008993178426447e78fce29ba3b8c05b0ee12dae5c5813f05620b3a40ec0b71039028e051805b08492d9e8208e37079640ea5acc5c7058e2d6232cc9d30cb210021cec05b07392d8e2e8804f238d11d62e4835f08ea2c8a4fbc9f715692d6e165800496b346140ccc2af0bbe06644a44b518646141a5a6c137179d098e13181969693428c2e44b3f83c228820b6c0bd02d92cf61558308964309bc8bc49f797da2fd44fb808f160d1dd6092807d08f207a43ba4b0f82e6211a57ac2e9127923e658e82a384860a8a1b2c03306ca23e254ccb8506952a5e0f48174875b0eb44a449fd9822114c61149518c0a23ba394c729074d0e0e1c184249003171c2dd873d0e211fce2e88d2e8e5319ec0d3830c892b1fcc40042758b6609d21bfc9a50b310c361bf830d0a921252293c5c5055e0ac4256c9d11b110d5e1ab859888ff1144256430d86fe149a013c0330062007c0f7802682670c340d48133059d0dfe1bf84a108fd138e0d8834a88ff11fc2e68549232a0e7c2c9895f0b1e17fa178c5ed05e22a6223fc9fd08fe00444b7447f86fe126c30285d51326267c4a8844f128204dc155847f0dce1b6c394909909c626d2537c2cd05a604844a44a4f8fbe0b42516c7df12920b3a50fc0bf017a030419c8a1e925320a4494480d859a0b3c0dd880c93fb27f4302887e93fb0dfc25089fc93db033c10e89ec94430abc52749fd86fe18144c98b3d09361c7c4cf47af826e1eba4fad1a111f127b619686809397007c05345a38b4613aa4a1c11919b10dfe4fe837f13c52046069913e8eeb07844a147238c0a2b8234ec0ef0fb50dfe1bf83a68a6b24844e58a2d011e29ba1bfc5ed06fe14d463e82fb1b0619ea29ac37f0a6a069c40845758aea1dd471d83d31c85105e4fa8e2b07a240aa1dcc0ff108d0dfe1bf869d077215248ca8ec703c2332420b85b5092e2c6a1dcd19506fe173c2a48d2f1d8e17b403884d5161e125c2c9856f22be1c8c1dc474780fe0d321dccb3d0c0a249c43f8951138626144d5890b0772267a391c5cf1a5e11545108c0a8d57153c5b6465195ea0ce21bfc3a70cf60dfc34e85ed18fa165617d8d8287730a9c3554043819e0cb4021437f86fe1a748ca8ec70a920ee40f08417163616d4664441792be165489f43b98d3a15242f680711d8e465426a90d10e8e1c8c3d389ed082e15bc2608a9686ff069c34e84d50bd20ee48ca8ec700ba17b401080710b9a2cfc0f08b2108c20dfc4538397188a4374328437f8a920dfc94d8722967f152486887470e4612f494d4b3d8c0a250259cca4b0a352c862e8802104ea0edc4a44a398b9a13c451c4b1f86fe3a5a58ec05500b2065a58dc4d51a9e0d6c8ac4b0f871a3a5a57ec5ed17e52bee4e884f88a1f143c8cb43a78c160e9a577c02109f20684576c4d709b2177a53fc0cf0a6f02f414f452f8a5e17b4199452f8a6e14bc4dc450f9056143a51ec40b12cd167e5f783d1079a368c6ef43358a9217343d3870f066a421414a859f0ecd0cd638782950f4e173476391950ade0dfc3b383350329218e431800287bf0f7c5dd8d4e8abb15742c947478a9236243a384f6947311c42e449fd8c0a28e44bb43358a9217e494f8335073e108412189fc91a717e446948118c1a20424dec033003e07ba293c52712df18144da4659886e274a293c6050a4e26f20b6c16d1a3515b62b686590ada25ba4f6c0210f4e1c3c2b789a493a7115465743b98ade0ee428c469d8c0a1a72460c7910b31218e74c807e8f4300043d08eea903f17f42cd45df824e177a380cf69029238aa376c51d0a3610ec59c46cb849a218c127469d8d3a25da354c28f13f91a7629a89b48d1311742988b6a8bbf047c01a45b18c1618345ac445d8c16480215dc44f02321a22119c45d149108c607f812a84230c744f18aa513a61a744608afb05562ea419185df172a08441188b8f0406125c4f68b87026e08cc51e82e30e0243da119cafb042223041188b8f040627b422a85f719922dcc5d0820d184a1aa419386af0dda08ca118c2ab0646057424b8b8708a642e2108c8c105560c8c5bf8211147a207c11889ed14fe0b0434791b30e6208345d04231842228f417186cb171e17dc2a685ff0b62084451e82ab06462df434791b323761cc40ac820b0976198c1f381d505762e82108c6cb171e17dc15583231992200c5b989ed174208342688c2504221aa42ab832721aa08c2365c2ab0bbe057422891bb0d4e1b2c2688ba08d3b274c18e89e315f62ea45ca8aa705f60b7c552832315da2dfc092849703222e1c0ac85070d3a1a948dd4aed9742134416f82ab0646177c57686a70d3e1b2c2838451170e12f45c74aed974246ec6128159041608340c889ed0596198a4e9c9e313a52bae2a58b6c954f0d44888834a93c718144bb4765814a064a376c1d515f234441f38c0a863b32844f14213863a2a2c18e821315c90c76376831d0eca2a9a573c2ab0d570834355486380aa07c215dc2bb0d2a1abc4318afe95a70a642cb46ab87d6114c0ae86ab0965286e174892c85c30b841738a1a95930b14488445988f2032422c845703c6077401a4ac1940e) (ReplayFast.packedGroup 6 0x26f48b186110c3201cc1e3863a86672bd45ad8e9916be15d45b983be84fb458c1c083450042258a10dc0e50a6e09f402e8477059e228c2e089490332086c664427d8a6e20b423984a301ca2dfc16485d116b6155413e840b06660d1466484ef0d91102e429857484fb03942aa87ef16d613542058577147a33ac138827d069115de51d8a3c88171744072855509aa13d42fd87ef16d615d4318850b0aee1ca420589828aef26041d385768aab131c1a28cc90aaa107c3188a9a8a7b15cc2ba81cb0a7a0ccc82f90571d823944215804508221ec229ece4f20c63afc3948f670a792e262fd84f4970f09bc14f4b7fa3260d425b8c40b125d251e5bf8b708af315d451e43f380ba11dc4a340e58a6e2e1c166863705a6170407280e907e6084423b88550ae903965c382cd055e03941a885c50b760a34035857922b12e1e29b8b8703ca1744251856d068a17fc122835095eb18c42ba46718c162bd20e5c67103952e1e1a881e50ba20a541228ccf098e3a52280c5010a06141481745019fda14047fa4b7196e238742808e1e96ff1e8c0aa814d1e6e14147954b7b874e0e3e1c789c496f33fb41e78ff08e2f1c5c4c14b058aea084229bc53707e612a2504c291068e0874189490580d645041a64027858e016c013839a90b3016c1cd413992022414433885911f9039633180e502720b3229bc0690a6e0bcc25445378a6e2dac32445378a6e0b2c1648d830696203450485490952333c1c48b0496e714742c98549087607bc01983ba96e3140c6de456980b207142e4856909ae07ba3e9c9770c0a25d216bcbdf05ae340429f8f4a8f471e8c3e9479b8e52270229bc4a905e627cc25482f30f3617d42dd853710191e6e0f184a905e617442fa85b50b761e6c1674981881626025b1c4251b1d2d6e4af90dd06912d26018801f02552bbe3058605142d2aa615680232292016c11847118ba204441638b488af31c4474f83b50af12a6e2ba831c951f08dc8cc479b825603fc2ff83511eb20914240465184fa1942338cf710f3515d62ba867085b331bc0a582d91c0127d602d805d05a50b7662882dc8cff170c2dc89f48267267449f8133026e3dfa099c99d074626ea07bc99d127e187c4d440178266128c5548b6f0ba2005c07b86710ac63444064813f058e214c338834508e6142c2bbc9c5133a24fc4e481370ab63e222b1c2cb08f215ac2dc85c3077e0eec8ac80d30f5103de01084c715de07840f48b5a802f2dbc00b85bf0b6a16f42e080cb068a186433f8477098e0f3416883810c2a258c1df83bb22b2043c06980f6802f26fc6648477002e0e041c984f30f99005e5b784771992131c54782d1004609d416e8b590aaa005c54d8241017e03042bb899d13760e8c2b18b70802f005c22f857320be0f3c8314a8f96de33245b18a8f11720924122816301e60d343c890dd0a392a3e02e80750a3a0eae5e08a8f07552d8e1628b73117217ac5b14b7380ba11c42e881ef0bd6071200bce0f002e37325b8d05f20b214fc8084b6f9a5601a451980c896db186430883c70c292d363038bca95b33aec00b8fb4955323bc20b89bf0ee31dc455483d907a6389a554ce2d07aa409a4dfc35b0e65066623b837d03311f363e6802305b923be695806905a504064af806b059a04041694417882e38b481983cf205904ce09984a891cb04dc4ce485d93060fac4d444338a5a26ea099c2f3026610cc66785f50ae63dc42dd9035059a0b3c02c812b00620efc8178fbf15523fd2219c13305e62dac66785f50ae616d42dd82cd059e01a402c812b00620efc42e83970f0a10ca42ecd0710ba15642ad8c09026e2b6242ecf6b1ec60f247b24859822a2162099c133133521661ba8efd1a4d04ce1798b6b0266226c09b8ccf11de15cc47285671ed904ce1798b6b026634ac66785731af6110a3cdcb9b174d1c262278c108713034c8d541338e1204cc1a84015802a129c421400587122a5c8cb82cb000904ce51882d30266464c3b7401590b200544214771a06638ac1eb9024888335540f283db8ee20b4a0e5c85d174500564df82f3093a128c5b58b6d002a072c5d68ab316f62d342208f6883970bcc24e8b6d002a128c0e583db0f3614de504848186a20d2c881826f0a6d0f6e6138bbd18022e4c240852d08820dc41ed41cb89c22dc41ca81db204d005625182f30396153c664857302f600546bf41cb85e617d42dd81cb10192db61798cce968317dc07447178c0a26122a0c6ff0e2e348c8da8540800b078400249e5871a1dd20fdd0c11b2604441b781fa8a1b17c439b84d10a1a478a409c37310251d064f28741006929a653480c907261f3259fc1e51a0a3554166837b0716252258fcd0503ca013c6248a69072625221c8c79512c60e420ccc199059d2bb60f28389009d0afe42780b707021f9a0b8c171057d09461288ff704a52b4e69b8d2b032d282659f82ad0c6e28c48a481e9046127561c089488e8305bc52f87408f1743743c548958bee200a40acce70b7e180423c84a11a5513de02982308903309c1d18b9282af055c240446b9a0a154427b85c51029055e0ab846a902b46bc4ea442382822d3c5c580bd112905a609f8169028108065a0842315da3a22027cd11040203842e2804e8333171c0cc46758a962b4a2b6c56d1029096e2ec8674805700ac12d45e1878a)))) (q (q (ReplayFast.packedGroup 6 0xce42068716867300045a58e80837b005c24b82f3072a0ce40d384c7063a15d424881bc867304e400b8497069a0b7417981bb21b6436419c84c703790ce61a6859901e61e420dec39503790cce09980c916960f546f0428b83c209f626a823283532fbc6d683cb182e00040d481851dbd08ce531823300690806330871b1e3106a677983cb1de904e62e8813903521e142a782010d5634bc2de8a2109f6059c0018a0b03b106a609c80170ba20ccc24b82d10046068451085c1056236046848221092e0d3418d90d9097a06a46e0827d05150cce00b849716761224186c2f305b315d43e942d785e61e6c297885d183226ea13ec14502921e820d4c8ff11fa219c47a830711ed04e617980170352131c1a282d7199222e424b8a2104fa008c1088221092e04e4012841b020109f600b849714420bcc0d484c7068a0b5c45c834d063a04e413e8221004a014c87590df014d0b5e17981a9098e005c24b82d705a20ac41ca834d21b206f216bc017092e0bcc0d484c7072a0d348ff81bd843e03220d4c70f035228841798017056e0b5c01181bc85af06a451082f3002e0adc16b81bd8b5208841ca833b069a0c6c10f81bd061a21f449f894f13220c1c4f042d78bf2200c13ec4bd070106f67208fdf203206f480741a9892e005a0ccc031073504ce7268d591f910406244857481933f047628e40808718dc19c4017802e2b4c00a4017802a032417983510696005c518921f0321005e00a801719a2046c1c880150086032400b82f302660d2c1a8826f0202090c8bc4101802a010c064801705e604cc1a8895f16d60d2c13786470592064c0d491a311720d4c667833910aa455400884cb086e06640e581010885066620b81018f46251c6138101159d04ce179834b06a209bc6688a6f0c6e00cc5058835243e428414f4017802a0324179801706a20b4c47c8196802f005409080c905e60d2c1a8826f0086174409982a3032606a451a8245067205cc00b413385e60d2c1a88637059a17043928841243e064a064c0150ba203246688351069612a4092884f032e06444fa92210bfe066442040c9802a12a406489e5002a12a416e80c916b22c5c092882f0322065c02185d1098e0d142ff841b08f2158c2ba810d194200445ca40c9802a12a4092819705ba03243ba8b1f14d207a405584f3017a030456b84ca8193005425481250322065c16e80430ba2131c1a2827d00ae313c39580c90e0644ca064c4a9024a15ac1b784c70d620b7c58b831d019204cc2ea82d70be109f6092807d189a116458e872f015506d627985fe821f13e40d084d909ae1f7a072c121059606d205bc2e9125d010e02180e505e602dc2a480f78bea16d439240b78086005407282f313ea02dc1ca839b06a2477c1ae8e98816f0bcc05b81250f96066416791330b823a4a072c015095204940cb807100ae03dc1cc835b01c903de0928191016e066c1be8199105e001c0f787cc81cb04940c880710ba2281c07291331b32444c58040e580e204940cb805707320d843958905162e17042dd8ce710820d3428f83568087010c07282f3199e214a072c631002a12a405b812500fa15ac3328459032e2c743fc83ba8087174400a804305e633441a58d8316d606c44ed911f086e0e243b382ad0c6e28c436b818d0af1010e00a84a900e202dc092807d08f2065c22c85b90b7e170c22b8b1d0336332403a884122b20d5c1a640158a6e2dbc0728537002a010c07b82cb058a11c416c8549071a09f48b18ad7229a032c0018b85021d0b6629b804301ee017400a81a7226601d40cd870f0b1e1e9a07bc04301ca0b7417985371a2211dc168802314d20abc5ac821101921bac2b6813f05be03da064c27506b60b62021c01501ca0b74179853701920b2c162847908b216fc22b804322c6047c108417f969637e207bc13305f205fa064c0e505e61f4c00a80c9034e03da064c5f70a6e032423980e5058e005416e85d10aea102c08f84c10a160ed41bf411f8e6615d207bc0e5002a174429b8af50666102c68880c90992049c16382dd023e0bcc16f8a4b1686174c2bb830d01ed15de0bf80f68aab4534001912d21c64272021c6d70086208207bc0f713050e06156914913da05e208fc381023d13262c88347000503de07b89c087e7239449f43818a92136427d43338ece19943188b6c823f152427d85c509ae047a00ac333074e0052199c0e505e60c7216cc5c50b7609d48ac881115890b5e39d86ad0e6e1bfc16b8d871a4626da16bc9ad1362265c26489ae85ab3e1c1ea8f7a82ff17c439b86ff0c0a26d44e186731309047e2ef82d0802f1cbc14f401581ca0b7c00b801481cb23bc08f82d30a6e11dc072410185b205340aa8f391e5a14fc79f40e586a2040429b811f059a128c2e082d3024e0394157863704422dac2e883330ece458c1488b5f015e084440087710aea15b431883c113022dc41c487e102fe0b5416b433381ca047c10dc6370901040608f82cd0b8e17042dd85d10202324c1a4416196f2386a08fc0e5043614dc08f847707e60b3c2e09162823f086c0728537105a2dfc164811f024e2d6c4518b6b0ba2128c239833302c20e041a841618a92458c40a816114362a921c0cf9316b607bc10881c70bf215a45af85770bd50cce5bf8333069201fc8b189bd0aea455c2cc43338666) (ReplayFast.packedGroup 6 0x178c90d447394962d0a1fed0bd19f50b5e5a4827707f90ad616b82b488e3196469c89d288b327e45d8809311a1115e60b8bfb000111266ac8d62888730dc5e38adf181e28544768c2115ce2ca2220c2c708e910ce5aa8eed1c0605147974417828637c2206c7431dfd0ff626f8c64876f176c430437d960e0df423443b588a239fa10ec0cf043a1e1a1d9c6b1108e06b418a439996322b442838c0287272834180439189820352180c3130f0e0cda100c20106020514130435788ee0d5a1c0ce3720760f54823437f9e2e38c40a78fb886fb22a408a8b0686bb304c09b8ae282a70d745b3415182a237640aa8ef082a3054c0a88e0686c322ec45988bc86bb0d7471883d1206d0d761eb83c91c650d5e5a488588673466c65743338d6e0ccc0a8814b1d990cce77881471e650cae1c989d4863f0f5c1ec9038863b034c827430da096410c1e88e38859f0c3466e8be685930b3c164903707a640fa167d041059e411a0fbc75b03ee0c8c37e8ae8861b2fd45418bf085b338dc82383cf20810b5e16b82d917c50b763b08677063e0c8453c42d986e20dd45df42d786e60dd45d842cf878e40ea164c3cd079240e2148c60f0c122e9a145c449051605540a58dee85173ccc0a68e0684371ac48ff8314842b024c75941e388be34720cdc16b0335073e3d18e2d1f6a05247b5419b865a3e3a00bc01700d234ac03d8023017e02f407887da81cb01a469582d08087073c12540279ef60f1c7bf4017804e005c1a58043098a447a021c19b002e125c013834b06a2127466885d10bfe06c402188b903c603a412289e90c6e0ecc07240438ba233441a88139069609bc14f80ef032e098c241848b00860b242b441e394de07740f18a2c8337009c0cd834b09c6447a0cdc02706a2066c8b1819b052a085400b8027092e0d2c40682ad0592440c2438648842b009c0cd834b0522138c021419b804e0d4410d819b0ba209142ff419b804e0d440cd8027059e0ac4145826f053e02f409d86488337086c8c988a3004e005c164805922ca125c40687850336138459d849d092e14f410a812a8437086c45c8027002e127424b8441004e131c1ca821f204e3f040aa8e408437009c10d428b804e0d2a11bc5f70bf6000c6228b628337174414540e5872a2c12036c3b704e9009e00b847b05e60b74013806d0bf617dc072819b04220d1c00183c307ce18ec30c815b068613142618aa30e2610ac1fe866d07d21ba42134211880603cc2fc834d0b0e1944309419b8bf201c450f8211091213142618b6d134a31140b3c79123b9039603685f70bf2009c1798017236e000c1a384030b0e125c07286510c2603ce0ce834307f903962fc807104220e542448b6c80db009c17980170ba20394036849719921e140798489091615d420d8197058e0952079c211194222dc5ca40e5802e0b7401380e501e617442ff8483091613140cd81970322210458e81668337174408d8121058e283c2e4410183ca11aa079c0e5004e174407983950bfe049454e40f385e6174400b82dd01ca04e42ff8347106208ec340810081cb009c00b85d101e603941a685ff036213cc0cd81670321066e2e88017092e0484163848b114d03960798027002e1744072834d0bfe064452f8167058a13bc241848b0b91059e01182d1097a31d2072c02701e60b7408d80e482672bbc86740f3802e08dc179801709122a6c1798017069a1744241848b098612246cc8b05004e0b7400b85d1055a0cac05d8cb501e605bc04d8a491149009e1798133068e009c2fb80030336059c2de8b888337000c2fb90910bf208440b38b6c82ff18441e48344804f05fc3c2817f117217440bf819b05e6005c3b38497098e009c1a1817c833705fc3c2817f117205fc09980170336464c4de841f097a43f2080c1010421066e00b8133068e05fc17984890aea0844340819b144232aa0cdc19b063906f662481e5036b171462f417f837a05fc2e881b5037a09f40bf82dd002e458c53482d1144216ec482850f0ae612f41a1848917320b5c0be427d88ee2cea0dec17f037a07946a841bd82fe04cc16e80170ba20b6416281e903c209f4186848f090a22d427783bd1a7606f216cc17f02660bcc27c918f232e135c8b283bd05b105fe00b817f046f125c1ca417f82660d1c179801706660b2c19c82370ffe1a041088575092205f60bf817c86730ccc00b810102660d1c1798211063a1a041488a0c866704cc19982f3052a0c74080801686670bcc00b833302020c72199c017020204cc00b82f304220ab424b8a21141106f62c991648273131426189a482670bcc09c82cb02660fd41a2872901960fa4201818310f904ce099878503790b567e483cf1f8905fe0bf86bc837b04cc09c82c505ba0bcc00b85d10ece22e418e81bb0912122c4f389110ae905fe0a789ee82fb05fc6f041338272005c24b82c505ba0bcc2e8834d037a07a40f081e5015e1d1c13e81330d6243648a48031212e1f4c1c483bd0ae904ce09c81bd03ca174400b82f3058a0b2c0f480af0e8e0b740f0827d073e125c3e98133091e229c19c833305aa37e2099c5d1002e04e416281bd03ca07a4057874705ba078413e82f305960d341cf87d301e6125c2ba84f309e2425c29c84c3097a02ec0be813286731ca421989c482671f4c099852f0b3e21f2099c7cf0266)) (q (ReplayFast.packedGroup 6 0x1a443dd8005124605c489a845502da11e40d2819682e344d46b040a9809e1eec39485db0be21cdc37886db02e2182c2f68afd0c0a210c23180a9184505c639480050f76176c2f8804f02e21cdc30586a50a6a1a9434887e5022206440ac82b323762bdc61c820d142d069665e80bf0d39046e2ff85bd18bd02a680a84e72181013e08d804f015237aa0cdc11903f5013e0d2819b009e465439481b506de463a0fdccdb19e217c20dac1b50e6e17c42d085d7128622620dac6db092621aa0d2c19b000a1814515419b833606940028868834b00140cd85db009e1ca42f887370db6069448a891306e2344a0d2d18f06de126c84c89188337013c39485db0be21cdc3488b7d0db6463c1b78d932132181443b84bd11b5013e05480050e52182c0cd8ab5144e226c08c84b10be21cdc34886db009d066e0548afd000a182c70a860b12a21ca42ed873f16f9040e3058102815302a4095c551140603a2054c0a9023700140e94103a0d2248a054c0a90f0619ec1d380050e5217b417d8ad9231d02a633d80050bda2a32027c7e5057a33b455a402583ee084c1d18494800b00142358025036a0012012c005004a0b4433d801703be158418280a8804b18140028025009e038426a8339230215446aa82df0e5217342f887370db607ec631861a804b0dbc0028d05192e005c1c5837b034a044459f82df18fa460439485f10e6e1b6c576860508de0ce2002c005020631440ba84f90206001408d836f18a205d408e8023022218dc16f881d0e5204ac67a82ed0336126c2878b990baa16e42f883170e6e132c39786db22ca32f468d834d15e21814012846f13f504ae2f68005020631440ba811d002e2da208dc005020631440ba811d000a040c1b78023022218dc16f82ad103a1ca48c082ed043617c400b87370db611bc2b982cf1f12181424d8ab9026e2f52081c11b232e040c08d9195000a2074394867b002e0dec1d687e705a20b7c088836f093617b42ea85f10e6e1b6c2378bf28237046c8c78005020604ac0bac5c509ae1364527412b800a1ca409582a50cf617b48c0848105be0b1c2f881910e6e0564352860b0c0a2bbc4218309165504ae08d84fb000a460440e8729059a0b4416f85f10e6e1a9436d812b0bf619ec00b85ed0e22126c2f5411b800a040c33d801707160dec4a482d10236283c08e8005020619ec00b838b06f6252416881110fce0b7c8c0836f103a1ca42f887370d4a1b6c237812b8c1627da002c6050bda04ac00282ed0656005c8c782ad004628848a4823102ea4604088863705be1ca43058bf3005e1c2420243398c162fd2195ca2115510bb631b85ed05f90016095863700460ab42fc81030bda48946888127002e283c00284990bd62d0a095c1030bda005433d8305002d040e451867a80cf227c55c80670b3a2182058c6050885005633d8015005f126c00b4015802a0a941588103025600bc058813f05da0b7c16983db195a26cc43e8983132224241f98377012639ea176c94f05da0cac4c8893f133a0ce436c8cfb211e232219cc69b19f10cae5f18c0311be0e6425a8cfa85db0de419184ad157e2ab455b844f06ee216c2688ada816312cc081838e805f040c058801505620abc2e2802f07da149c25440b1820600542e2832b09f6152405883ec82572724081c10302560b5c302833905d9110e3058bf510c2118a19cc5d513262614394886085db18145f28c0511c2113c08a847085af1814144c2e9128104ae259867a8207005433d80b18b8a0ac4157802f95f6005a00ac015025602c416884750f76006c05780fd005e0884144810301fe2e743038442851323c45e58a1906ba0bb40498e72816304ac00a82d1022203fc0818995002e0b3414480b1089a327437d91e9017e1f6a144c2df022217543948289232a2e7420286050c1627f2144c72905be04442ea8289231e0dbc2f887370db611bc6f5428985be0ce4144412b9a22005616b82d109e212140958475232a05d400a83ec890b13c416881110256013402d8995002e11361f283a10c0a264c4a087af133d0fb619882fd053a1afc11e86c520250e3e1f689c885f314c44e342d78ba217ac16b85f705a2044417c838f059a28845a482df09be1724226847108eb11d44a744718c0a1ca42ea85f10e6e1b6c2348b0b17ca2fc44588ab8871f17ac16b82d105f2265400b82cd14420b7c4e8918f071e0ce65a481110baa1ca419c844d080b2fcc31085f085f317dc2e8847085af0b4465685eb0ba20be4278812b1692013416b840510c50be64ca801709e228844e8918f090a0be2278c4b31329023604684f08a0f0a444a944f1804202240128b5689c7452410e863c899329cc2ba4475927e260c4d9899d13222704155837708e90a8e02a82a28967128400b42bf903a0afc3ba82c51471104e1f58412876b0aac1da445188a214321cec39d0fd20b421d6ca97075a09d2256cbe311be2b4438f8c02891f08147df8c8289172e14580428985be0a22243c9ff01262ed21bec1e106f91216338828889073e9c7a481491c310be617c890886fb283c25642f99352270443e899d127e253c573898285131ca417c85f10e6e1b6c378860b06fa120c242828911ce0fac463448597da0fac5d7437d89060df45e8828911ad0df6229837d0966057443d448397fa2f7467d88dc88eb) (q (ReplayFast.packedGroup 6 0x17cc2e884a3044e07a416282b9114d089e00b85730dd628cc011802b0662088410a810f061a161424a82dd03ee045442b421586620a742b981cb042623ec7ee900d044e405a0f0c5d1057209f2087c3631af5038600b82fd0ba203843ba85f308a2043c39281e903c20b1427781fd08c215d422640e1842a005c17e85d10be611440d082c50f6a17440fe857501c108062c2815281c3072c2b9801701c20a742e881fd03423efc10083310426412c8248ff9202e0414821420181c206842e882b921b607840f4801707660e4c069846709ae100410044678ba207e423084e2842b0b2c08782cb1a560b1c00b82fd0ba217cc27e8b61231e07f42a8829d0ae632b42ba81cb11f621c44b9821512cd038662481e50b8a0382231c92b026e255a228cd2b00d228cc0d0444d92d225b44968aa112d508061008966828b3be470681451e75110e43c886d10ee219c4398ce510d5101e2e88ac8880b0f041df80c1182903e607c874e87f3087c0aa43ed969e064a1edc45717de0f1c3db8f970f6e331477242cf859e1b1a1dbca2313650ed616f85f503e50eb65a68bc6873342bc860438f800e47020d2c1a5080d0e2e4708a6702322f921c3c9c70c1225821b1c6070c1e259219bc6071325053648381d71245052e0a58dff029a3ca218bc0010e8608b4785415585be201a0a5c14b02aa379a175cb2d0c0e2ca2159ca3705d62cba152cbcb06ee2fda0b6c0fb0cf5056e5298336814302841c340fb85ae1ca407d80170ba20adc00a8181074e3344259849b0baa17c446987370e6a2a9c50f86ff0db61b940ad816d03aa2c7416587c1032e0acc05588950549056e00b857f078a174419d84090a962bac3b38aa301661864201815b01e606dc32f844a85df17442fb8c630e0609144138196854b0bbc1528aab176603345dc42ef95662f3c0668bda85672fc41528bc4851302942a988b9085e109207dc72903a603ea0fad10f069506960fa858681f7005407d81a5014a154c55180a50326154c25c842084070bec6be41a5834a0e2c41981a5802a03ec0d280a516020d4c57f41a5802a17b400882fb154d03ee07d83a683371c0c558415da3fe36d40c840fb8bda165427080b783da02c200ac60505120052033c2810e1d005633d872900ce005c0d2801501f6154c03380170ba2181445c815d0c16128426885530ba234bc63180b7034e2cac5fa83b518450576475836320ed03ee0338015074e005c2e8876701f63e4c1f1834481f7461c1a240b7957211445664067802a019c2e782030c0a17b407d85530bfe133c631819b02ba0a9c1d385db18b207542e785530bfe134414a80b723ba198c34a86530aae082c755836f205105762e785530bfe032c63184cf1512227c0ae8acc8337032c2f6888f145e29940aec15d05f6338a07dc19b00ce080c30280150c160acc89e8ae101f6285a159c2ef13b22a4c544419b8c0a249a033cdeb00ce18140cd887e80cf005430282030f8a17b403387dd016e0aca033c5ed0fba152c18b85f114ca1cdc03385570a810bbe15391c91215080e30280150bda080c2a982ef11d60e3c89e8842871f173c59383638bfe318c0bd815d183d080e25782ef002a248489e8605092e175410185f10e6e0d8c4ef838f14010e2e57783630c161cdc25885f0862f29442f887370db61b5486042ef8c0a24844678add0bb61cfc3f242039106223c45685d503ae1dea05bc553052a0c5a033c4c10fb2152c33a85970d860fe44d2401589c21ca403380b700ce00540ea8605155e176c3798bc480cf19ec39486050512080c00b84a1002a181403385db03aa0edc3798bf085671cec2f8406785ae080c00b86050942019a101c72904060e2c1598203002a075417782a70c0a31645e242ef8c0a2aba159c2030c0a2912101c7290cf6181417786050732005415983a703da0a54101854d19ce16fc2aa86e108f10ace00a81d50566264a1ccc01503aa24843e0867d0e761f142f8439186ee11b21c7c1130bb21bda00ac0150cf50e2e48a82e5125d00560588671002a02c416f8d82802b02c416f81d30bda228c31b801484b711ec12d437b8bee4244001843b036231ea19cc3e314d90c468e983108657378c2ff42cf8c0a1b520dac193032e03fc51240b18e5218140da80b1074e270c4c2854d052a077c673820301660b3c4d542b3856e0ddc27687070d320aca0f5ccd1097e0e420b6c605036a00140f5816c85f32bc40c941eb834e0be44da416d83d60caa058c1b502da069c05843098d020d1c18440b18c1612c4058416d8c0a00140b681a703690cae0da85ed0b2a1f7218bcaff0aae2d1a176c0bf05d90c2612584f706310bb6390834c859f1a841f5861685671b5416142a586ee119c43041039a1232b40568c4d020506d639481b483f724042988906836b06d40f5c017094200143028993136a26141db8940836b00142f682fb0c0a26d449392231fb1069624d85d482e30ddc1b98b8082db182c6154123a32a143a08dc123032d040e24b872e815307ac001404f8c0e249a002c005009e1eec081404f809e1eec3058722809f173402785510235013e305816d009e02a439485db0be21cdc3dd800502e2181437886911872308c5e487e50222125c0c889fd22b505c65308a411242187c24b8a5682db02a439485db0be21cdc305804f0cf6) (ReplayFast.packedGroup 6 0x450c0df853f21a203cc112843482e3187421385f70b7a16d4848852302e20d1203cc06b003e07842fb803100664504001909106da2db2035c01f03c200cc03c89730b7a16d41a2806b087a187428d8f7080d701ac89f858704f6160c30e407993c616d403c85f512e901e62fc8945003e078401981ef03f2109c2fb85bd0b6a17e48b590f900f23a6403983c30abe424431d82130606147c282829502f608344f541f98bf601ac579913e83df007c1a281e18bf234dc03b80c121c208da036c02d00da08ca0eec507002e244c171892c83b706c40fa41cd89aa17948ac87a901a609ec1dd8ce8838f179401085f483670b5470741a985fa005c17d41a185e21b120b8c5830a0626e20b2c197032603fc5d5413b80ea127c03d90d7017a006c09d41538b820b4208dc55d07c9043e1c28070821711dc0cb41018942125c01082fa818b015438181ee811b18244a9407d878e0ec203ac13f0282006c3f540578ba20d7c1ce402b819e00aa01acb0f099500ae05e82a08043005c17e80210bca00ac2fc85bd0662000c3188cdf0a3e10e413d8c89253d00ae00b82fd0042179404680c5006a0afc26a8101005500d6046801705fa03148b48021021600d48b485e5058a015c02e81cd03de01d40e381e080af11e42e18100806b2c5c03e8d11055e09d41ad803500ae046a085c08d002e0bf406291690042042c162810f0bca1e2c0f084dd09b6170c00b85d10e82059410e839301a60a1c22d86430a39043e00b83310ba20bf401085e502160b146478069011a03140808169021e170c2f285d102e222e40a94171802e084c198821482a72c74393410b811a005c17e80210bca174416885c70b8a09d40a9835b22b2042c1dd415383b6031400b808d00462b4c198810f925203961c0831f1c6a0f4c71840c5802e0bf401080c50202135425180e482030b142f285d103f2078433f87a901a60a1a072c0c5058a005c17e80210bca174464780c5058a005c17e80210bca17440708021002e0bf42f2808d018a0b14072810100d215d2072c5d10cfe172426d801701ca1e2c28e857110060e4a072c5d10ece17240ea801701ca043c631836b112a06ec605817701a23672072c069002e039426481a90d62054a087c213044218245cb8ba3170205c44c38b90818b043c062410b81a61cf2072c331040103160468021018a355c13a82d0818b008406282751056023401180c50562171c010801705fa09d43188c0b027e00ac07285e5021606cc00b8023034218c420f843b0e5e272c1dd41b3802e0bf445c80210bca023401580e5018a042c1588023027e0686198821f02fa0dfc34188290a66271a085c0230562171c13a86311816042c09f82af0b8a1f8c40185d10ece008c00b83310c6210ec265872f019e02b489f8443043e115a0a9c33102a606cc2c2402b8bca068458d802b227e09ec0698ac519d103960468021018a09d441580170046084c15885c704ea18c460582210522005c01182130562171c13a86311816042c19885d10ece077465f8803015e351405640c585a2023600b82fd00420b1c16580e51a56048409285d10bca023406285c906ca1e640ed857501c310ec14340c58ba2170c12f80c50e79023600b81e104be038404641e18ba217241b29158824f2f0c18082790d010396165801705fa089c16582c7002e0bf401085e501ca0784688812708e507861ab81e103b506ce19881530d060b74414837512ca03240d98fbb07a238220f0cb491a56047a072c2cb03c2465a012c0d324f5008600b80210b8203942fc833100060f9c1e180250c75038606280b9147e2114150402181c200a409f801921ae00840be801705fa03841658227853602320eec36106fd06f61ec83cd1c65038600b82fd094606f40ee81db037a03842e88767072a102a110ca8b15ca2cc4457830716690856496896b043e04dc7b741dd8bde295403d4171972e05c45ba41db802e254c3048976839b0b142e881dd0be641b456041bd837a03840e6801705fa076c2e885ff094608161ca841b032d076e2e882c7024a17cc12a41cd837a038400b82fd0ba2073403482c5044206f407081cd0596076c00b82fd0e4a09240cb41db81c206f40e682cb00d208120e6c01715a6076c10a802305a20ac409f8853039908862f981fd0ae908560ed801705fa174416385f303fa2b4c2ba41db80fa005c10a81db0046084c19888b90ae6072c10f903c83b708545c58ad300fa22e44b9821f03b6032210ac017053a088416882b1027e0852110c017053a2e2c10ac8fb12e624b44a9896b03b60a0c7af41bd81c204040ba81bd14660d5c08782150333006c0cc4205837604fc10241bd81c2005c17e85d10be606f403482c503fa15d432d8c0700d20816407817c837b005c0de8023044202cc03d8d5721ae02fc05e801b065e05dc10282c907b61612102c21304090886070822102010736198815302fa073424a4221837a05d416882b1042b04fc0be4205997e21c20dec01705fa17cc2e882c71a5607f42ba810082eb07340ed89b8821f005c23e4101802e141a070c01705fa457407086eb1466005c17e81bd0be6040474582bf200e425c102813f080e05d42b9822700460cc41108215021e0c3424a81f710520e8c4a08ffd05b63e02113c5d1088106f607081e1037a038400b82fd03c2))))) (q (q (q (ReplayFast.packedGroup 6 0x9c06780350341033e01382df06960d44668826f036203544ed895b01de065c0c982630096126c017848903ba05c42ba404b83620d62013c0c10096129c03d802700960b7c2fa85e5019e0d2c253849d0816039a013c04b05be17d4067834b01a616ec01383010b6a1c941fd82cd13ea08fc2798f4e804f012c16f85f50bca033c1a580d1093a050425380c1004e24a4073811b0dd60392073c8cd12a5009e16f85f50bca16dc2da834b0946129c24e840516660ce447780e705be0d2c2ba820f166613e40134107a3be45741ca40e783ba477c8ae839501cd012e16f81a106960d4488881a1098610ec16f8351087e0d2c06085f9020e128402585d119920ab41668cc71d0a091428e83e5129a17ac27980568097068416f8351087e041c0e989c900962bfc30389c4809710ec21f80c122ca012c3ce913a8097128468d816f00960f9465e8171032d012e0258164820f17e406082df002e10ec26184a90b9e339c08381dd06a201f403d8247021615d2083c5f911a6458c1db40cf85be172c24e84a709460c741c48b850bea079c69780170bf2214c07680cf23be45741ca83f881db34dc0b240cf83ba005c16f83510aea06fc2a89164806b0b7c076803503b60cc201ac0ed05be17d42dd849d14b600d419683510176132c0778173032500d60ad80cf006903b616f85f50b76127407691e1062a05ac26540ed893a301c16f849d094e128c2fa81e7078203b4083411b85b206f481f83d11c69041e16f834b0c920a2c08881f7092a0b74109844f1b0a2ddc2ba40ed894e34ac07640e785c20acc109874b166e204c7b74027804e0b240a384950d0614a407340ed894e29b2073cf271e420f1c19c8f1c81bf135427a8ac50a2d035e1cf81350a9236248e2836702350146763919509aa16d443183df00a1025e68b8dcf0a2e01743964095812a182c04a85b105fe07cc04b814d03da3f6204bc689012b0a7435f81ed159607cc53a407d86a22e1c1a54073817e09c46fa4065861e282a031cd99009501461cf86290239003e0078fa8808b03f40b8400f801e011470d80511e9a050c37d8f0880a3011470d800f11223262022c06f00c501068fd893a801f05e40228fa9001e02f40768ea3008206140c48f991e121ddc0268128808301047f58ff101da025c751404580823fac00780451f52041c0b08ff101ae06040bc80f101da3f9c751841101be18d431c865d0cd619147fa80731fd20cf40db4041801e01147d4810702c23fc406b81af1c3603c407680511fce3a8c040882b07c63fb4032842b026206740cf8f09031e010403e80950c5e039c35a8fe904ba0d4c7fa419f87c634aa0cecfa9035e386c02880ed1d4604c41f1882b001e17142dd81611fe6147c45f83ff0a0104c600780bd030206140c48f991e12252c23b8130820f067c0ce8fe9020e3d320d7c06f02f3011400785c50b7602f46988d33140a0fda03ec00f0b8a16ec2e380bf1a62089411481ae808b088402284891fd901160bc8feb01da3a8c0228ff1082211ec13286bb220a467c03e4221891a0fda0d7c3111fc105e67d481af1a7e386a04bc41101e23f9c0b080d701be18e4335824f089501f60768ea31f521b3478480d7017a025c1138181030a12ac0bc8f98801f3fc406b800f1fda0884751806301e23f9c7d482331fd610440228ff30b1a01f436986d122e644148cf8265044e11ec22342339a7e018a113c0d7017a1b3404b83f1046508860768062835f12340a48f4c81cf0c6c19e80e7069e1fc2031cfa9044e386a007c1611fe220ac2448feb1fe6018c75180ed01de386c7f38a770b1a18ac00786671fde2e9427f87290a75018e0608ff310563fac24481611fe2035c20882551fce03c470d822100c63fd40d78ba51fde1f242bf857a80c710b403141af9fd63fc4208816101ae34c4699850b06d206bc7f742219f521b448cf8249044109567f880911a6634c40608ff309120584140858d139e214c14389730a221662127c58d1fe5092603780bd07ee12443ab42339e1208cc7f741619fe205847f983d310563faa0b0c3c51fe205847f683c714663faa119c181030a3e6407f8eee844f0fdc0a7848d17163c22110c6cd1e11087665c8cb70bfd085619f91d881ef0bcc07b420599ea01c2100c8930a4a343a0f3c5e50bd212a20e5c8750226245a0afc5bd03ce07e42a8879518be13d41c2815f232634dc1cf85870c320d142c68973079a20ac30a415f839601dc38680bf02be093a0e5c5f70b7a16d41a2886307ce424494d863b0c3210e41e685930a32072c30e41f98aa21734052906d0b7a10bc27a41ef8bf234d486541e185f63462047c2ab011e0c8c353869f19f1077e0ef8b1d06a9066e7e98b1d03360e3c0f8419b833607b20dfc297040906ce444816d0d8d05fe171891882f72674172891882e311dc54f402782e205ec0138f8682f70f241e68f7882e33dfc7be83d31ee9059e18b840c80f306cc03c83d1079a383203ccfc307b2382a039c73906a501ae3c8808906a5018e2c08444806707b45658d24805b007c01681e100d6018c01980031d32438c0b34033803e00c401983e702e1018e03c843d00d6007c0f080310066018c74c807302e30db40bf863a80c7007c0f08079084e187413380630bf200cc2c381710006185c1988a0b0862005c2af81d90806) (ReplayFast.packedGroup 6 0x11a0aac0691a56054a054c55102be02a207dc0fb08b9051e5478680826b181c4d541318c1226aa092c52913450466153909a81432e0c34b864d0dce1acc0ab406180c217bc1a840618232360c059806106a20a4c09a812517b241e402682d310320b4c0508f031e1e000478984e508221e044bf40a182260284058819710f902862a9838301420532030c13109fe08947da806105260d42030c0b31d762f6483c9027009a3c5438e863307c245cc8198061205904c60988fb506a20a4c83c801b009a3c540a18c991ed504c608c8d830a560d44092c293026a2f646a841199b0617d466785b702320d441498125094e083c62f8131011904962fa85b50bce2a6425184a7107e222c0aa41198bea179c54c8f6b06a23ed4149811920f201340a18f14823317d42f38a99039d041e0e9893e81ff05ec49940af91da23a42ad88f0810f064c0d58a46810b014c05740839486223404989cc8103106c0c9819701fe05c2032c0650c1a021403280830101021602880650c0a182c42f408381f61814426408180ca18144044065810a021c08c806509461fd2032c087023201940418081022a062c32a86dd010a33ec24e87f6810f18243d24065823201943ac86090ed9021608c808480cb04640328085900a182443240658b9604640418087010a041c0328725024a1c0c12081471f3e063403284a7093a05fc01082d2828f01942e5906d236e172c032906d21121c94120888b0106021425c8b991f3a02140418f9b094e020c0428fa1078e1df440541258b96019483681250c7e1e2425c91b70f1104960408087024a0c2c032872504763ab4112818110a23af413f8e9a824b064c03285cb20da04940b991b6824b12e469a8f23219101960438081010a17e42fb854500ca31fc0a38c8a80cb151400385f70bf2029409280650446000c0698d8e824b151404380850249041e0438085020e15148e981258e26354a083c119094e041a090c2af05a1041e083817f093a00840ff4107894e05e40bf812502421c942e58087010202140838185072a0e6c20a841b02ea3a9c45b81c8830b13cc24e802113e505e60bf84a715a605e424e8575038e21520bcc7f10c12208a0bac087010202143d687fb109621344248b15188e310a08cc79f094e128c00b811901da021c042817f0bf217dc2a2855f0c2e051e791814682331e7c253801702ea1de40c48119094e005c24e8179107e061c0c24179810602043a881790f5506260658544830f172c2528c630106020408b8b5d00da1d8c37186571621061604180810eba20940bcc3fd162105d63cf84a3094e005c041808102f21efa08cc4a7002e128c041808102321efc0ba81798ebe42ac3ea4175894e005c251822502f1046625380170ef212742538017023208942518081010a009c08b91d702ea1b8c34c92030eaa05e6076817902ff12943924175822e2d74253849d0b9601b467b817482f302142a291d30abd05d641c883d104a153c631411982ea195434986dd02f2046423485a7004e0af20bcccfb0f8505d60418081022a062a093c2ad024d05be00c86ce828b11240a2416b86f2096c609413f827e122c00d842281cb039444b8117110905a617c824a82cb3f4c115402d805a06520b0c44907b20f4c20b8dda82ab0e5410f80eb82aa1e3206eca9101d603746e5415b891e003a0a6c1cb022a045c43440d981b2333a0a3c5f703dd04c61e28174825307a41be410f870e271c08786051389043e25184a7131e005c491810f05c624f2087c93d054e3f944cd849d0751037e253801681b3129c06bc49d004102364bb808d0fa6005c48980d712d212744b592191259035e25187d2812f07343ca90d10aa22b5404b404783ae1344154820d23b22d143f686950d1e011c19386af2366205c11785430a8e1cc406e8187081e09a421881a32315033e69b8a330849031e153877f0fc902e624388d88073036463b803880ef0ca444340518b9a1524631805080e3050c6f9406d99ee35dc1b8896a80a301c40288077236e152403681b10006458a036c72f12e1014603891b700ee0144261866e80a33b1c8ca84c500e215244b8859b01de014424d849700ba13542e68397200e01b203bc071236e15242e68019011202e4063849b00ee218c2ff40c7818e030c26540718a9201c424e912721de10fc06f857c80e3033c038810f040a126c06b8304819f04a418291950a92051c4658335014e033c8a5801f086e3a24098929a828f04a41828f93071a15245518131897a12a2094c5490b9a318c55191930b35014e02980550045047648688f503ae24da08dc7731369042e5658d1881cf17fc2d98312819f152c21088cb0d8500d65c58168804f009c24e803503a620ec4924035804e127401781a0804f033c01a802705ae039c49f810b1339033e06782d7006a046c171892482370b5c01a893e819f12cc067410b8e3e2642073c86b05d221f201ac027006a21ac16f84a3094e00d4667892d126624e44988cfb0db21b946c240e5822a044c50e4035819e129c00b82e31226009c16f84a3019e129c00b85f50ba6333c1718869123e05fc01a8916819f009c16f81a1094e128c2fa85e50ba6033c173886f12ae25744aa846301ce33ec1d1844f096d033e496893310d624e44988cfb074630ba01ac44f19f604dc1d184b6804f)) (q (ReplayFast.packedGroup 6 0x3a2c0fc821109020d1c8b2802c8053002401b8017004e003c028800b23be2b4c3008345007247dc01690f90052066c0d2403980a200dc0468125134100de253800e806714b4046402b801222da009c373002500a614a820115fd0096004913a803b0dd404640158012133a006c3770b460e42005c00b001a26a2009c4a101190036006891b026a127425184a7011a004c55d88d5179a2ff4153802700a2250c1ba8bf88027004c90c89348027128c4c4400d801e129c006400f801626a2006c01708ca26aa005c605135500260bd8027001217342e78d79001602346be83d3079a35cc3858d74801735f40068d5b1af2002c00485cd0b9616341f083e31aea35cc082800f17763464272872918510026004800b801a207a004c025001a17342e5803309fe0024087800b18a6351c69680e30d0a44c431280131ea235a2009c00d0b9a173c2e888e300be345401b803b1fa604bc652400b8b96043c004803309fe009400685cd0bfa174401481ed1fa60894365801d0372002c07180151a7a09646b891c322621a1c31282850676004c7a88dae802b003407185d10bfa17340f686cb037200741128fd3021e13fc2e7858d0bc2005419d802b00be00ec097821c8057189431591310d1635c414282571a5100562f085cb0ba217f400685cd03da1b2c0dc801d1fa613fc0f980130c4a44c46b882ff001d004e2e785d100be00ec0978520801700ac08740098ba2002490781c314fa017402c80370b9a07b41128025001a043c00580dd005617f421285cd0b96173c2e880131a7a32346c88cb304b2087c1e2805f007218ac0c086c10d16005414286090715004e2c68d950026189c8cf893b1921002e0068d6518a632046af8041002500260198025001a17342d785ab0b96043c0148d6518a63454696851f001235a411284c71ea2002c27283dd1abd00a608780290057319c2c68c6a8053009408780291a7a16346a040298066172c0878029007a13fc2e68da10cd244c48cf862516a60f147a88e051b5e019400987931b2900a6690858d1a49002601984ff004a00342e685af0b56172c28d851f021e00a47a8802b0b1a319c69e8d2101c600246d0402b8b96173426385d1012a00342fe8d151596074c05b864b07ba1072012c00d0b9a172c2fe85d1004a14ac104802b1a4a09341d38aca805700342e685fd0ba20704015402580c201cc03c85cd0ba207b4012407380e6018428a8daf1b6e02662c4810e80f3018463580611b3e01cc03084ff001a17f46d78e05011a0f9403c82531a4a1f1c01e8b531b521594930407380c200346b44061821e0034030858b1ac9018627f8061021e160c2c68db30a2a366c1e8808d07ca01cc03cc05d0f7101ce00680e30b9a172c2fe85d11a4200f45428da50f8e3234129822d03f62b2a030cc670b1a043a019c03300c10196692800d1ad217342e585fd0ba2094c6488095159601e4204809880c301842fe8c6b1a16053c0a4821d23fe3352030c00d0b5617440308d7d06920ed2030c00d0b96174490e40338b9a172c295402b8d9607b200cc9b313220ddc4c1400d803200342e585cf095100a62e685d1004b34940328032803300940618029003200342e785d11a3e424c09e812f193631040a48c94804b0094013817b0e5235f2012c027004a0a3c0bd809e804b009401580e7004e042c0bd8061069606b405a40258b96039c2e685d1004a2b2c147807301aa05d42958186804b03ec0128073851e16bc2d580d3051a01cc0bf402581f60a3c2e580e7001a17342d685cf0bfa174406a817906563f4c37c8c79156204f40c686c7004905e62e685cb1a4a14ac0bac3af087e445207dc0e70ba217340f6810b0fae269421f879c81cf172c2e88027001a173405e80c101e205d414980fb02f2027c5658cf31896039c0a78757193d05e62e885cd00ca05e208ec7e5023905e62e585d1004e07820bac0f1017a009c00685cb0ba20bfc67e87bd029e02d43ab852082cb2cb4594855b1649042e2e685af0b56172c53f9165053e00cc039852a801b009c00640fb8b9a174446189e903d9039e2e685cf0ba2053c0a48c9502ca330205ac1851995027e2e685cb0ba207b408540259882052464d400d813e05e42d78025001a02d48c6400d801a0a4c1468df701ce034450940e7801a0a4c1468df70b96174417d8c57069633f445081491995009601285cd0b9617442638202813f003401285cd0b9617440f6809f1596078204fc5cd01f500962e585d105f617342e8828f03da172c0ba400d804a063c14785fd0ba2172c0f981790b5e09bc540800d231a0622012c18f051e00940bc85d10b9607cc17b8d6f0b5e16b42fe867b047a039c5e187d1013d063e01585d10b960bdc0f985cd03da34643a9811d0a12046c1908d6e80571aa4015418d8b9a172c2e785d1036632520c4c5cb0b9a17442638dd482ff16cc2e5826f04d609c4189823d08be362a0bcc1790b9a172c295817f02f2061a019c5cd0b96174401941878b9615cc22f8db6830b1e5c62b417f82f21ca42b98db7194617340bf85670ab205b4615417f8b96210a0bdc5d10b960bea0bcc28f0b96174401385cd03da0bec0bacd1902bf0194565412185f6048489f415783320e5454f882e80f3074c05b4071811a05140be807907b20f340388ddc80cb181408d404780ca) (q (ReplayFast.packedGroup 6 0x6440d58cd1134a10fc8fa8191035633444d281df02720a640288003032e02540048cbd0156006c0f080a301b600fa023c4a3022204040238197094234dc24b8191169e0514028803f0146043423c89bf0225011e02381008213057c0f684c71fb1040608884a3020212840c484b3021101f61a8802d01de091c03e4189892e065c69b8191169e1922095c1950ab605c2080c4a30201044e0be81f303f63b62084c12b0211011e25981890226011a0c4c4a301e5011e25984a321a6128c0d38189036a014401f80b1004e075c0238121227a063400987ed054e039a095c6070256044c08542099ed2050c7d942058c2a07ec30c420383c6043a100c60912ad00ce019810e83ff07dc81941e78952079c2fa41c1a1f6014401f8013038107f609b8e78811b0f1c04641fb879a02320fcc3cb011907de1e7808c83eb0f5404641f387b202320f8c3d1011907be1e9808c83d70f2404641e987ae02320f2c3a30119078e299808c83c312ac864400b8976002a0efc4bf00150776260800a82e705cc00541db8bee002a0a5c14b0d7105860018d1a8093009c02440a58b820292097c161030a0c8c097413185520a9c09840dd9e8e385c0a48fa480cf075c87a80dd06de1a547c983270122019c11a41d3a12a2b1c27586e30b4a42da0e6c56f0b2500fe01f89b2808300fc0204165807e0592041c03f0105072e01f8458815f00fc057416b807e05aa05cc03f0171072601f89ba838f00fc1d641c5807e0a920e1c03f05d5070601f8dfa837f00fc1ae41bd807e0fca084c03f021106e601f845e836f00fc8a241b5807e1da20d9c03f0ed506be01f8836835b00fc5e941a5807e303a0d1c03f157d068601f8b0c833f00fc52c419d807e2ec20cdc03f1559066601f8bb4832b00fc5e3418f807e21f20c6c03f1191062601f8880830f00fc5144185807e2ada0bfc03f139105ee01f8a1482f300fc50c4175807e30f20b8c03f179505b601f8c1282d300fc5714161807e2fda0aec03f1605055e01f89dc826b00fc5944131807e2a1a097c03f161104ae01f8a70825300fc4eb4125807e2b7a090c03f1155047e01f894e821700fc4784105807e27fa07dc03f133903d601f89cc81e700fc49240ed807e24fa075c03f11b1039e01f889c81c300fc4c840d5807e2342062c03f002226ca058c03f138102a601f801122a626ca04ec03f15b62b7c2ad8ae2810f00fc50a8a110ab6286203fc03f0e9101ae22a800a80af00c409489bc809b12f4005403f82da25bc02883a6807744a40f84019989a002a003c08d0bf6128c00780ed01c100161b8808c8007000c2a8805101d22d0401c8005010e34dc00382430421001e0958002800b000c5a081f901d201442a884a7000e373c00281e30151001e00184a101d2079455880b3048601aa001c0c5000602cc0cb8193009a126c8499079069a02fc060804a8007000c1a681b1018a129c03580a117820d4416f800700ae126c01d84a1007e132c17d82ef0031015e06284a7000601ac05080570e520d345e0852b007e06c4668849b0a26128406a899102d609e428e83a11866267202bc003069a06c4062806b01422f040ae8cd10a2600ec01f80d504f2147441580c8807f0d340d884a706a2034c25f83af0c5a147486e8bc302d2048401f86408077031424d8003094e01ac1a8834d000e128401d843b07ca0bec1c485eb055a015a01dc003018a126c1a681b10996000c1a680c5094e01ac050835102ba0b7c00382fb05de02c401d406b869a100c079807f0b0e027403586128007001c07385f70bf246dc888800281cf0314149828d005a091c0f58245094e001c24d84a107da03d40cb8263069606d431b802702e21ae407380ea81eb00b412380c505260a340c981eb04c608ec25382fb068e1a0407a403b8a5600ea062c0c515a6023400384a301f503165698017004e031417d83510c02091c01640c595a6005c131819303be06ac0628497027a128c26381a9039d031600380c515a6023407dc39501c103160038017004e0314058839503be064c56984c7056a1ac406440e783aa0066058801880c301845b440078512001a071c4a7011a12740718371176e486455740e381c60a9c4a040e381c6128c4c940e3804e46e449340e1893a128c1e280e3004e1dc42ba80210e663b7407040e3878a3264018811e81c305f40a2816107b20f4c70440dd83ae0b0a06dc4a7011a007c08f4063894e0082004c00900c50316004819a8187002407040b78012031205ac00903f9010e0048042814b002440040a38012234a050c0091b31027e0048286812b00243b340798012036a039c00919250196004906c80c300245b2405f801222d202ec0090389010644e85e311b100f617d81f4807715cc1f9845f1f1100e60048d2e806f388c7d581491eb500b600485fe80531dc4046400f801202042ff40078012154c00a882f20da02943b280a3000e07c4128400b8262256400784a3131200dc013800b011a0dc40148037002e246a014d1b9054e24d2005c97d0012003c251800b227600a2005c009001e128c005849d006e005c04689ab005a22dc8a98a5d15862f5c5fc8abd054e41f408b8027026e02843f2402d805a127401e803b007100f625180170aa602940ab842480770e240d884ca80730d3453f9165099500b6251801701da) (ReplayFast.packedGroup 6 0x414026800d092e00bc0cf800900a200fc0eb8057034244f40cc80ff0162017600990f480af003424b802f033e014401f81d70012106434a86af004e02c40338ce103310136006849700fd00e6006849702da069c02b403789420032017c4b3001b0e9401782fb021e014453d810f034e00bc0af803f006e003408f80e101e60024026868c806f00bc0798a7b021e069c07080fb00a200240af803900a2069c8728351006e009c140811f042a02c201cc44f01e6063c23482bb0dc60a9c34c8107058500be087802f007200bc5538a7a8073014453d81a7055a00e4406402f81c2043c0178a7b05be069c004805d016203b40308071000201cc0b8819913e2023c0ae407380a200fc1bb920501f501c653d805d016203b40308051007e00240388ac70db21bbc0bf805b08fe0662038c1c506ee016c0cc406194f6005c2a580950e1e07341a38237188a02cc1bd83e480bb29ec076817f039203ec028803f00120b7c0d3844f00b6000408f82ab064a2d4202dc3990199013624d801c805b00540254025804a07c40fd8e2a804b07fc7164015802a389c0fb9020802b02340fa8e2880170774030800b151a01840ef89e8801700542a8800a802b018425982ad00460444030821b005a2d2400a82ad059a0c240114015816200fc03082ad034e082c5f98015009a002c012839d048201840d3871915f2476c02d8607025606fc669405b824a065467f81a4804b1b7467b80fa801b00e45bd802514f62dec02d80010e2e01448728009007e125c0eb800d054e06141bb81d2801b00fc0eb8009056e125c00682c101aa1a54193821905022a32006c3770582425434b86b30019016e02d802f805e29ea02dc5f9092e03d4869881b0f661f740048095000243ec0e08ac70dbe1a8c86183eb0161015601b81a9154d012e8128e2b03f240aa01cc037007215245bd4037807e0044016c00300c100ae34784188017076c016400183ba0004013800900160bec01b803f03da057c78183411e8a012c015817306a2052c07881608097039c09b804d01d500de005800100a203e40b980370325002e1568001007201340b584b30096014405880f902e60c540c983190dae0c6c33c820b001616e409181c90372134c2a186af0e9a180c0bf404b809a00040ed804b018a025407c404b807e000406280e701d6035400481371a060ddc0c680a3038d00060c081db004e002400080951d16012c17d81ed02be3c0c09684a10211012e0268001002e12840ed809517e601fc38f804a8003060402a8001010601c425981cb009a1c7c05c400180aa0604004805b030e0ab404284b30002061413b914902b2062c32a86dd19ee01340d1405b80aa0604004804d180e01741568085000212cc5a4827723364524118805b01f61c7c09b8261033901760c0802705f6067c38f81371036040c73b40558302009c00482b705f603b43f282a70d1e1a6c0ef81dd009a0d2c02a831b13b60172038c1290126066a02ec02700ba33e40b6405d804e181c3ee80c70349015e30381a480ab009c0458089036605bc3b7404b824a181c0b4404180823c52023cfb102923d92020c0411e1e1bac78881fb1e2501060f78f1280130154023804b094e00241678111035e01740d88071008243843c8859917e5010602584a7008e01540888009059e06140d780410046126c1a181ad026e2fcc02881a7012a015c0ce80850fd2466c1304071a2060d1c518405d869a015402584a7008e0024020805d025e06140d78bf3034e025409c8299015a072c1a181fd0359017602584a7008e00241678111028e008a02ac04b094e002408a818e8083002402380410079014e2f782ed00f50106253804100aa002406585f9008e044416781532306014c090810b01ce02bc37c8323134e3632020c0550012011c088804b094e02c4028803f09a2032c0ed85f92306126c090810b01ce06dc02080eb07de1b9c06640558012011c02e803d0012011c08884a7034e0b3c0a980552326029c871834c80bb012c05980538012032c1f484a70806060c05783ab0c39012e0048047007b005c0a6403785f60d2c88f807c801304440c88197001202fc06080ef069a00dc24e804a806f04440cb800901de0d441a680c1017e064417d802f009500260888191007a2bc408881910012065c01e805d0d6202cc324803700060bec1c48053015202aa01bc111032200240cb803d00ba1ac40598649068e10cc001814519a21e4405d8099006d01760cb84a715a6009c02e860100f901762538ad303221ac424e8cd10f220d1c2f9821100ba081c0398279014a170c0618cde807b044400481910006065c1a5834d0d620a7c1368271016600f42f984a7093a0176376885500e100f60048003069a0a7c088819103564594311802d04e209b40cb834b0d623344139805d0b7606440d5834d04720a040ac8091007a0b440ea8037016202740438165167a2c4c11a405d822206440d5834d22ca04343118239007a026c2e282d109de017405b409b8a3606e401bc0b1006e070c1068132801304440cb8009069a334406d809b1181036e088819700060644004834d01b6025405580c102260444004834d032e000c0c880db012a0402089c1ab00a2028c0b9803f093a2312080d0e10155036e0d580510bf6432c8e987130376076439c85968013)))) (q (q (ReplayFast.packedGroup 5 0x249c008808f121d001600085f3001a005c2bf8005003a00cc04b8122803b0034012803515a6005c007817d1dba2c8c399802e800b00340128035006e2b4c00b800f072a0012007c00d002e007401f804315a600dc01a8e8b001e001601c80050191001e00080170056001c3924043806e00048ef810e807700042a580370e49007600e8017007600f600b803c8077014448e401d807e00742a58017019e00ec04a403f894e000200ec001094e080c0128017007e010c00e81d08087009400480171242348c38286b308de074201fc00d004a002400b8a57149a113c00e90ff124100f6027810e800b009400b8917003a001448e8e8b122900e60f1891c806700cc48f40378002129c00085fb01ee17e4029803b007200da01dc025025a009401e83f4807320ac5698038804b128c0004023804a1bac011402f805e00ec01f9054807700ec0f481eb1c8500be01781f303de07ec71d402f805e39040468e44807f41740fc8e4c80773a1c71f4039868a18440f78618806f08141a2402f83ea07dc828402b804e2b4c3004029804a008e7148025205a07cc8154021832e020454a40198dd6406c0fa901e8027333c000400b8002129c0098017001624a2009c013002f037c00040138002004c19884a70015004e000849d00260ccc03a81510de9004e5c584a7051623bc0008d37002e002c198802100d22b4c69590d700f605542f784970bce006c05f80bd02ee0b442e3804300f2004c65f878f10cd004e16e8585099a04540b3400d893a0002005c001093a000400582ad002e0ecc0068021039e0364013815b002637b47148505133204dc49c401383e2011a006c00101ae000424e8001055a0b345188059002e049c628800d0bca0f040698301141a08fc3f9400d8bf2017c05a809f22ae03441dc8b38801734ac0348022800329ec015800d0026076c017800109d203a401380370016006417d8d2b0051002e006806b02c61cac01d800a800300ac009800080570034009802f004e02c41d2802b092e0bec0ee8141007201440f6815f037a3d1201cc00d092e05ec0ba81a5026a023c0924013802600ae0d38b7a802700e4229801302f21774099802f01ea01340ab8051007e002401780b109a2057c327802a809b014401f802f01ea0034004913d13e202c40af802700b9004e0068009005e0134028803f00aa015c89e80b109a2057c01380130382020c20990fa80af013401780510072114c00480b102be03cc028803f09a2003424b816b02621c52009c051007e003403390f500261c5a02ac051001a128402a404d801a00bc24b82fb06960d440d89165118900e600684970072) (ReplayFast.packedGroup 4 0x400280030012045c204800f021e014416f8017004a12742538395043e01b43718699034e07b4008813f15a6047406e40118006005c012812d001e043c02882df000a07b408e8f04801300944c68001004a003c0878051131624c42048037000a0024253821f0232028447e400f804a0cdc0008037000a005c3038009094e038c0328011023607b400781e3136900460008037002e181c0028e8b01c5003e00084a7093a3c1c5c58d2b0905001e519807b21ae3c3c78980c1003e02341de8f10800700042538001199e00042fa85e70006005c0128009004e04b4020400380060d4400382a3002e0094558400380060d2c1a8826f001e433401f8025000e00441ca8351001e45941a58b21002e009c016800d07763b740cb4011801e0d2c1a88007007e2c8400b80110852065a008c0010ffa17d2003c001094e001a007c001007e003c01591de801f00040138051004a00fc1ca8ccf06a217bc42a802c800b00042538025001e00141ca80510079001600b8025000a04b400680091232245c4938011121a016c09b8ecf03ba0502008c00f002e009453540058002005c013800d001e2b4c0028351069600ac39281b1002200b421480208023005c012843b0e661d1476e8648800b0014087800d0006005c01380511242247448c88f3121a)) (q (ReplayFast.packedGroup 3 0x3c00386d5001a00fc0048f6502863ec2004c21703ca0022003c00b004a003c096803f000e002c012800f0091000e0058025001e04b4006803f0006009c02040038daa03941908003022a005a007c03f15a6009c0078025001a00fc0f38022801f003c0138025001a00fc00a81e710a9000e0018076800304ec000401b80060c7200bc00312a9004600182f4801f009c008800f1c5500460008027093a129c69590d700f63c4c00d80bd027a0822007cfb3000201bc005814f0e023c4c02280fd1716240c24f804a8013000c10040058002018c00540038002000c007810f000a009424e803b12f224bc90c897a8007) (q (ReplayFast.packedGroup 1 0x4c0008491000d000600180010051001e1df83c10062034409e4003807e003401281e7004e000c006803f000e10141e0801b00323892003c0250016) (ReplayFast.packedGroup 0 0xd000a004401f80270006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33234 : (runProg 6 (evenMask 217) (s33234,get4 s33234 0) p33234).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h64 h76 h80 h84 h91 h94 h104 h110 h112 h116 h117 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u111 := (R (R u112 (R (R (R Z2504 u80 80) u104 104) u110 110) 112) u128 128)
  have u108 := (R (R u112 (R (R (R Z2506 u80 80) u104 104) u110 110) 112) u128 128)
  have u44 := (R u108 Z2242 108)
  have u47 := (R u111 Z2401 111)
  have good : Claims4 f s33234 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4460,Z7622,(R u1 Z4 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5284 u127 127),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R Z1920 u117 117),(R Z5803 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u64 Z3220 64),(R Z6780 u80 80),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4935,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1182,(R Z5426 u91 91),Z1182,Z1182⟩,⟨(R Z2213 u44 44),Z6058,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3534,(R Z6915 u116 116),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5067 u20 20) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1447,(R Z5538 u117 117),Z1447,Z1447⟩,⟨Z2619,(R Z6316 u80 80),Z2619,Z2619⟩,⟨Z3778,Z7084,Z3778,Z3778⟩⟩,⟨⟨Z652,(R (R (R Z5144 u20 20) u84 84) u117 117),Z652,Z652⟩,⟨Z1746,(R Z5671 u127 127),Z1746,Z1746⟩,⟨Z2884,Z6572,Z2884,Z2884⟩,⟨(R (R Z4136 u20 20) u84 84),Z7277,(R (R Z4136 u20 20) u84 84),(R (R Z4136 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4510 u127 127),Z7741,(R u65 Z24 65)⟩,⟨(R Z1074 u117 117),(R Z5319 u91 91),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R (R Z1974 u104 104) u110 110),Z5835,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z3337,Z6818,Z3337,Z3337⟩⟩,⟨⟨Z291,Z4966,Z291,Z291⟩,⟨(R Z1233 u84 84),(R (R Z5450 u91 91) u117 117),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u112 (R u108 Z2279 108) 112),Z6120,(R u112 (R u108 Z2279 108) 112),(R u112 (R u108 Z2279 108) 112)⟩,⟨Z3579,(R Z6957 u116 116),Z3579,Z3579⟩⟩,⟨⟨Z483,(R (R (R Z5084 u20 20) u84 84) u117 117),Z483,Z483⟩,⟨Z1560,(R Z5580 u127 127),Z1560,Z1560⟩,⟨(R Z2664 u116 116),(R Z6382 u104 104),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3823,(R Z7156 u116 116),Z3823,Z3823⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5166 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1765,(R Z5703 u117 117),Z1765,Z1765⟩,⟨(R u57 Z2941 57),(R Z6648 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R Z4184 u20 20) u84 84),(R Z7338 u104 104),(R (R Z4184 u20 20) u84 84),(R (R Z4184 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4631,(R Z7780 u116 116),(R u1 Z40 1)⟩,⟨Z1112,Z5370,Z1112,Z1112⟩,⟨Z2042,Z5958,Z2042,Z2042⟩,⟨Z3386,(R Z6861 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z322 71),Z5000,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5480 u91 91) u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u112 (R u111 Z2431 111) 112),Z6178,(R u112 (R u111 Z2431 111) 112),(R u112 (R u111 Z2431 111) 112)⟩,⟨Z3651,(R Z7036 u116 116),Z3651,Z3651⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R (R (R (R Z5101 u20 20) u84 84) u91 91) u127 127),(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨(R u64 Z1616 64),(R Z5607 u127 127),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6442 u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3866,Z7203,Z3866,Z3866⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1816,(R Z5742 u127 127),Z1816,Z1816⟩,⟨(R u121 Z2960 121),Z6717,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z4276,(R (R Z7466 u80 80) u116 116),Z4276,Z4276⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4728 u127 127),(R Z7842 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1143 7),Z5394,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2126 121),Z6002,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3488,Z6891,Z3488,Z3488⟩⟩,⟨⟨(R u7 Z339 7),(R Z5046 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1395,(R (R Z5507 u91 91) u127 127),Z1395,Z1395⟩,⟨Z2560,Z6252,Z2560,Z2560⟩,⟨Z3713,Z7061,Z3713,Z3713⟩⟩,⟨⟨Z620,(R (R Z5124 u20 20) u84 84),Z620,Z620⟩,⟨(R u65 Z1695 65),(R Z5646 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2830,Z6508,Z2830,Z2830⟩,⟨Z4084,Z7248,Z4084,Z4084⟩⟩,⟨⟨Z899,Z5235,Z899,Z899⟩,⟨(R u108 Z1853 108),(R Z5767 u127 127),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u57 Z3032 57),(R Z6746 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨Z4372,Z7568,Z4372,Z4372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4467 u127 127),Z7654,(R u1 Z12 1)⟩,⟨(R Z969 u91 91),(R Z5303 u117 117),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1924,(R Z5810 u127 127),Z1924,Z1924⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z6785 u80 80),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4946,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1206,(R (R Z5430 u91 91) u127 127),Z1206,Z1206⟩,⟨(R u111 (R u108 Z2220 108) 111),Z6076,(R u111 (R u108 Z2220 108) 111),(R u111 (R u108 Z2220 108) 111)⟩,⟨Z3548,Z6924,Z3548,Z3548⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5071 u20 20) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5549,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2634,(R (R Z6332 u80 80) u104 104),Z2634,Z2634⟩,⟨Z3786,Z7097,Z3786,Z3786⟩⟩,⟨⟨Z663,(R (R Z5149 u20 20) u84 84),Z663,Z663⟩,⟨Z1752,(R Z5679 u127 127),Z1752,Z1752⟩,⟨Z2888,(R Z6596 u116 116),Z2888,Z2888⟩,⟨(R (R Z4147 u20 20) u84 84),(R Z7292 u116 116),(R (R Z4147 u20 20) u84 84),(R (R Z4147 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4539 u117 117),Z7747,(R u65 Z28 65)⟩,⟨Z1079,(R Z5325 u91 91),Z1079,Z1079⟩,⟨(R u7 Z1981 7),Z5860,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3353,Z6841,Z3353,Z3353⟩⟩,⟨⟨Z295,Z4976,Z295,Z295⟩,⟨(R u57 Z1242 57),(R Z5454 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 (R Z2292 u76 76) 108),Z6130,(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,⟨Z3594,(R Z6980 u116 116),Z3594,Z3594⟩⟩,⟨⟨(R Z487 u76 76),(R (R (R Z5088 u20 20) u84 84) u91 91),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1579,Z5584,Z1579,Z1579⟩,⟨Z2669,Z6402,Z2669,Z2669⟩,⟨Z3835,(R Z7188 u80 80),Z3835,Z3835⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5170 u20 20) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1790,(R Z5707 u127 127),Z1790,Z1790⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6666 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨Z4211,(R Z7413 u80 80),Z4211,Z4211⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4679 u117 117),(R Z7790 u104 104),(R u1 Z45 1)⟩,⟨Z1121,Z5377,Z1121,Z1121⟩,⟨(R Z2055 u48 48),(R Z5972 u80 80),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z3427,(R Z6869 u104 104),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z327 71),Z5010,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1322,(R Z5485 u91 91),Z1322,Z1322⟩,⟨(R u111 Z2440 111),Z6192,(R u111 Z2440 111),(R u111 Z2440 111)⟩,⟨Z3675,Z7042,Z3675,Z3675⟩⟩,⟨⟨(R u12 Z551 12),(R (R Z5110 u20 20) u84 84),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5616 u127 127),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u126 Z2809 126),Z6452,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3882,(R Z7213 u116 116),Z3882,Z3882⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5192 u20 20) u84 84) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1821,(R Z5751 u127 127),Z1821,Z1821⟩,⟨(R u121 Z2964 121),Z6725,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4300 u117 117),(R (R (R Z7481 u80 80) u104 104) u116 116),(R Z4300 u117 117),(R Z4300 u117 117)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4905 u20 20) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5413 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6012 u104 104),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3500,Z6895,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z343 7),(R Z5052 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u12 Z1404 12),Z5512,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6268,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3719,(R Z7069 u80 80),Z3719,Z3719⟩⟩,⟨⟨Z626,(R (R Z5128 u20 20) u84 84),Z626,Z626⟩,⟨(R u65 Z1703 65),Z5650,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2837,(R Z6526 u116 116),Z2837,Z2837⟩,⟨Z4113,(R Z7252 u104 104),Z4113,Z4113⟩⟩,⟨⟨Z910,(R Z5246 u127 127),Z910,Z910⟩,⟨Z1876,Z5780,Z1876,Z1876⟩,⟨(R u121 Z3058 121),Z6752,(R u121 Z3058 121),(R u121 Z3058 121)⟩,⟨Z4392,Z7588,Z4392,Z4392⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4475,(R Z7671 u116 116),(R u1 Z16 1)⟩,⟨Z1044,(R Z5308 u117 117),Z1044,Z1044⟩,⟨Z1937,(R Z5815 u127 127),Z1937,Z1937⟩,⟨Z3317,Z6794,Z3317,Z3317⟩⟩,⟨⟨Z247,(R Z4952 u91 91),Z247,Z247⟩,⟨Z1217,(R Z5435 u91 91),Z1217,Z1217⟩,⟨(R u108 Z2224 108),(R Z6094 u116 116),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3564,(R Z6934 u80 80),Z3564,Z3564⟩⟩,⟨⟨Z440,(R (R Z5075 u20 20) u84 84),Z440,Z440⟩,⟨Z1490,Z5561,Z1490,Z1490⟩,⟨Z2656,Z6352,Z2656,Z2656⟩,⟨Z3799,Z7130,Z3799,Z3799⟩⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R (R Z5155 u20 20) u84 84),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨Z1757,(R Z5686 u127 127),Z1757,Z1757⟩,⟨Z2908,(R Z6610 u104 104),Z2908,Z2908⟩,⟨(R (R Z4171 u20 20) u84 84),(R Z7299 u80 80),(R (R Z4171 u20 20) u84 84),(R (R Z4171 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4575 u117 117),(R Z7754 u104 104),(R u65 Z32 65)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5340,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),Z5866,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3373,Z6848,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z304 7),Z4981,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1271 121),(R Z5465 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z6148,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3611,(R Z6990 u116 116),Z3611,Z3611⟩⟩,⟨⟨Z491,(R (R (R Z5092 u20 20) u84 84) u91 91),Z491,Z491⟩,⟨(R (R Z1601 u91 91) u127 127),Z5588,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2677,Z6410,Z2677,Z2677⟩,⟨Z3841,(R Z7192 u80 80),Z3841,Z3841⟩⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R (R Z5180 u20 20) u84 84),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1799,Z5715,Z1799,Z1799⟩,⟨(R u121 Z2952 121),(R (R Z6684 u104 104) u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4239 u117 117),(R Z7446 u80 80),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4699,(R Z7801 u116 116),(R u65 Z65 65)⟩,⟨(R Z1127 u94 94),(R Z5381 u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2089 57),Z5984,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3446,(R Z6883 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z331 71),Z5019,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1339 u94 94),(R Z5497 u91 91),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u57 Z2512 57),Z6212,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3690,Z7046,Z3690,Z3690⟩⟩,⟨⟨(R u12 Z558 12),(R (R (R Z5114 u20 20) u84 84) u127 127),(R u12 Z558 12),(R u12 Z558 12)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z5628 u117 117),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R u126 Z2816 126),Z6468,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4055,Z7221,Z4055,Z4055⟩⟩,⟨⟨(R u65 Z856 65),(R Z5209 u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1828,Z5758,Z1828,Z1828⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6732,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,⟨(R Z4316 u91 91),Z7512,(R Z4316 u91 91),(R Z4316 u91 91)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4909 u20 20) u84 84),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u71 Z1165 71),(R Z5417 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 Z2164 108),Z6030,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3519,Z6903,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z366 71),(R Z5056 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u12 Z1413 12),(R Z5517 u117 117),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨Z2596,Z6292,Z2596,Z2596⟩,⟨Z3735,(R Z7073 u80 80),Z3735,Z3735⟩⟩,⟨⟨Z632,(R (R Z5133 u20 20) u84 84),Z632,Z632⟩,⟨Z1723,(R Z5659 u117 117),Z1723,Z1723⟩,⟨Z2858,Z6536,Z2858,Z2858⟩,⟨(R (R Z4121 u20 20) u84 84),Z7259,(R (R Z4121 u20 20) u84 84),(R (R Z4121 u20 20) u84 84)⟩⟩,⟨⟨(R Z914 u84 84),Z5266,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1893,(R (R Z5785 u117 117) u127 127),Z1893,Z1893⟩,⟨(R (R Z3095 u44 44) u58 58),Z6756,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩,⟨Z4423,(R Z7592 u104 104),Z4423,Z4423⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4495,(R Z7710 u116 116),(R u65 Z20 65)⟩,⟨Z1060,(R Z5312 u127 127),Z1060,Z1060⟩,⟨Z1960,(R Z5831 u127 127),Z1960,Z1960⟩,⟨Z3322,(R Z6804 u116 116),Z3322,Z3322⟩⟩,⟨⟨Z270,(R Z4961 u91 91),Z270,Z270⟩,⟨Z1228,(R Z5441 u91 91),Z1228,Z1228⟩,⟨(R u108 Z2270 108),Z6108,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3570,(R Z6939 u80 80),Z3570,Z3570⟩⟩,⟨⟨Z459,(R (R Z5079 u20 20) u84 84),Z459,Z459⟩,⟨(R Z1498 u94 94),Z5575,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2660 u116 116),Z6362,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3805,Z7146,Z3805,Z3805⟩⟩,⟨⟨Z705,(R (R Z5160 u20 20) u84 84),Z705,Z705⟩,⟨Z1761,(R Z5698 u117 117),Z1761,Z1761⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z6632,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,⟨(R (R Z4177 u20 20) u84 84),Z7322,(R (R Z4177 u20 20) u84 84),(R (R Z4177 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4591,(R Z7771 u104 104),(R u1 Z36 1)⟩,⟨Z1105,Z5355,Z1105,Z1105⟩,⟨(R u71 Z2019 71),(R (R Z5870 u117 117) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3380,Z6855,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z318 71),Z4991,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1302,(R (R Z5472 u91 91) u127 127),Z1302,Z1302⟩,⟨(R u111 Z2336 111),(R Z6164 u116 116),(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3642,(R Z6996 u104 104),Z3642,Z3642⟩⟩,⟨⟨Z519,(R (R (R Z5097 u20 20) u84 84) u91 91),Z519,Z519⟩,⟨(R (R Z1605 u91 91) u127 127),Z5595,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R Z2689 u20 20),Z6424,(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z3861,(R Z7196 u80 80),Z3861,Z3861⟩⟩,⟨⟨Z811,(R (R Z5184 u20 20) u84 84),Z811,Z811⟩,⟨Z1808,(R Z5728 u117 117),Z1808,Z1808⟩,⟨(R u121 Z2956 121),(R Z6712 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4260,(R Z7453 u80 80),Z4260,Z4260⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4715 u117 117),(R Z7821 u116 116),(R u65 Z69 65)⟩,⟨(R u7 Z1135 7),Z5388,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2119 121),Z5992,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3469,Z6887,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z335 7),Z5027,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1349,(R (R Z5502 u91 91) u127 127),Z1349,Z1349⟩,⟨(R u121 Z2542 121),(R Z6236 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3707,Z7056,Z3707,Z3707⟩⟩,⟨⟨Z599,(R (R Z5119 u20 20) u84 84),Z599,Z599⟩,⟨(R u1 Z1672 1),Z5640,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2826,Z6492,Z2826,Z2826⟩,⟨Z4071,Z7232,Z4071,Z4071⟩⟩,⟨⟨(R Z885 u20 20),(R (R Z5221 u91 91) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1837,Z5763,Z1837,Z1837⟩,⟨(R u57 Z3021 57),Z6739,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4336 u91 91),(R Z7529 u116 116),(R Z4336 u91 91),(R Z4336 u91 91)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R Z4917 u20 20) u84 84) u117 117),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u71 Z1172 71),(R Z5421 u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2187 u110 110),(R Z6044 u80 80),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3527,Z6908,Z3527,Z3527⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5060 u20 20) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1443 u76 76) u91 91),(R Z5528 u117 117),(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨(R Z2610 u116 116),(R Z6304 u80 80),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3756,(R (R Z7077 u80 80) u104 104),Z3756,Z3756⟩⟩,⟨⟨Z647,(R (R Z5138 u20 20) u84 84),Z647,Z647⟩,⟨Z1735,Z5664,Z1735,Z1735⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6550 u104 104),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,⟨(R (R Z4127 u20 20) u84 84),(R Z7267 u104 104),(R (R Z4127 u20 20) u84 84),(R (R Z4127 u20 20) u84 84)⟩⟩,⟨⟨(R Z938 u20 20),Z5275,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1899,Z5790,Z1899,Z1899⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6762 u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,⟨Z4440,Z7604,Z4440,Z4440⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4462,Z7634,(R u1 Z5 1)⟩,⟨(R Z966 u84 84),Z5290,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1921 u117 117),Z5805,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R Z3237 u47 47) u61 61),(R Z6782 u80 80),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4936 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1197,(R (R Z5427 u91 91) u117 117),Z1197,Z1197⟩,⟨(R u111 (R u108 Z2216 108) 111),Z6060,(R u111 (R u108 Z2216 108) 111),(R u111 (R u108 Z2216 108) 111)⟩,⟨Z3545,Z6920,Z3545,Z3545⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5068 u20 20) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1461,Z5540,Z1461,Z1461⟩,⟨Z2620,(R Z6320 u80 80),Z2620,Z2620⟩,⟨Z3780,Z7085,Z3780,Z3780⟩⟩,⟨⟨Z653,(R (R Z5146 u20 20) u84 84),Z653,Z653⟩,⟨Z1749,(R Z5676 u117 117),Z1749,Z1749⟩,⟨Z2885,Z6576,Z2885,Z2885⟩,⟨(R (R Z4140 u20 20) u84 84),(R Z7278 u104 104),(R (R Z4140 u20 20) u84 84),(R (R Z4140 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4511 u127 127),Z7742,(R u65 Z25 65)⟩,⟨(R Z1075 u117 117),(R Z5321 u91 91),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z1975 u110 110),(R Z5836 u127 127),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3339,Z6828,Z3339,Z3339⟩⟩,⟨⟨Z292,Z4968,Z292,Z292⟩,⟨(R Z1234 u84 84),(R Z5451 u91 91),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u112 (R u108 Z2280 108) 112),Z6124,(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,⟨Z3589,Z6961,Z3589,Z3589⟩⟩,⟨⟨Z484,(R (R Z5085 u20 20) u84 84),Z484,Z484⟩,⟨Z1566,(R Z5581 u117 117),Z1566,Z1566⟩,⟨Z2665,(R Z6384 u104 104),Z2665,Z2665⟩,⟨Z3825,Z7157,Z3825,Z3825⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5167 u20 20) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1773,(R (R Z5704 u117 117) u127 127),Z1773,Z1773⟩,⟨(R u57 Z2945 57),Z6652,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R (R (R Z4186 u20 20) u84 84) u127 127),(R Z7401 u80 80),(R (R (R Z4186 u20 20) u84 84) u127 127),(R (R (R Z4186 u20 20) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4635 u117 117),Z7781,(R u1 Z41 1)⟩,⟨Z1114,Z5371,Z1114,Z1114⟩,⟨(R Z2052 u48 48),Z5960,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3388,(R Z6864 u104 104),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z324 71),(R Z5001 u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5482 u91 91),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u112 (R u111 Z2432 111) 112),Z6180,(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩,⟨Z3653,Z7037,Z3653,Z3653⟩⟩,⟨⟨(R u12 Z547 12),(R (R Z5102 u20 20) u84 84),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1623,Z5608,Z1623,Z1623⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6444 u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3868,Z7204,Z3868,Z3868⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R (R Z5189 u20 20) u84 84) u117 117) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1817,(R Z5748 u117 117),Z1817,Z1817⟩,⟨(R u121 Z2961 121),Z6719,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4279,(R (R Z7469 u80 80) u104 104),Z4279,Z4279⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4730 u127 127),(R (R Z7848 u104 104) u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1145 7),Z5395,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2128 121),Z6004,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3489,Z6892,Z3489,Z3489⟩⟩,⟨⟨(R u7 Z340 7),(R Z5047 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u12 Z1397 12),(R (R Z5508 u91 91) u127 127),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2563,Z6256,Z2563,Z2563⟩,⟨Z3715,Z7062,Z3715,Z3715⟩⟩,⟨⟨Z621,(R (R Z5125 u20 20) u84 84),Z621,Z621⟩,⟨(R u65 Z1698 65),(R Z5647 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2833,Z6512,Z2833,Z2833⟩,⟨Z4091,Z7249,Z4091,Z4091⟩⟩,⟨⟨Z907,Z5239,Z907,Z907⟩,⟨(R u108 Z1859 108),Z5777,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u57 Z3034 57),Z6748,(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨Z4384,Z7569,Z4384,Z4384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4471,(R Z7658 u116 116),(R u1 Z13 1)⟩,⟨Z1023,Z5304,Z1023,Z1023⟩,⟨Z1925,(R Z5812 u117 117),Z1925,Z1925⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z6786 u80 80),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4947,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1207 u20 20),(R Z5431 u91 91),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u111 (R u108 Z2221 108) 111),Z6080,(R u111 (R u108 Z2221 108) 111),(R u111 (R u108 Z2221 108) 111)⟩,⟨Z3550,Z6925,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5072 u20 20) u84 84) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1484,(R Z5550 u127 127),Z1484,Z1484⟩,⟨Z2651,(R (R Z6342 u80 80) u116 116),Z2651,Z2651⟩,⟨Z3789,Z7107,Z3789,Z3789⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5151 u20 20) u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1754,(R Z5683 u117 117),Z1754,Z1754⟩,⟨(R u64 Z2895 64),Z6598,(R u64 Z2895 64),(R u64 Z2895 64)⟩,⟨(R (R Z4148 u20 20) u84 84),(R Z7295 u80 80),(R (R Z4148 u20 20) u84 84),(R (R Z4148 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4543,(R Z7749 u104 104),(R u65 Z29 65)⟩,⟨Z1082,(R (R Z5326 u91 91) u127 127),Z1082,Z1082⟩,⟨(R u7 Z1984 7),(R Z5861 u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3357,(R Z6843 u104 104),Z3357,Z3357⟩⟩,⟨⟨Z296,Z4977,Z296,Z296⟩,⟨(R u57 Z1248 57),(R (R Z5460 u91 91) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2295,Z6132,Z2295,Z2295⟩,⟨Z3595,Z6983,Z3595,Z3595⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z5089 u20 20) u84 84) u91 91),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1581,(R Z5585 u127 127),Z1581,Z1581⟩,⟨Z2671,Z6404,Z2671,Z2671⟩,⟨Z3837,(R Z7189 u80 80),Z3837,Z3837⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R (R (R Z5171 u20 20) u84 84) u127 127),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1791,Z5708,Z1791,Z1791⟩,⟨(R u121 Z2949 121),(R Z6668 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4219,(R Z7433 u80 80),Z4219,Z4219⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4683,(R Z7796 u116 116),(R u65 Z62 65)⟩,⟨(R Z1123 u94 94),(R Z5378 u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2056 u48 48),Z5974,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z3428,(R Z6872 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z328 71),Z5015,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1328,(R Z5486 u91 91),Z1328,Z1328⟩,⟨(R (R u111 Z2453 111) u127 127),Z6194,(R (R u111 Z2453 111) u127 127),(R (R u111 Z2453 111) u127 127)⟩,⟨Z3677,Z7043,Z3677,Z3677⟩⟩,⟨⟨(R u12 Z552 12),(R (R (R Z5111 u20 20) u84 84) u117 117),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5621 u117 117),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R u126 Z2812 126),Z6456,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3883,Z7215,Z3883,Z3883⟩⟩,⟨⟨(R u65 Z851 65),Z5205,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1822,(R Z5752 u127 127),Z1822,Z1822⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6726 u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨Z4306,Z7502,Z4306,Z4306⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4906 u20 20) u84 84) u91 91),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1158 71),(R (R Z5414 u117 117) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z6022 u116 116),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3501,(R Z6896 u104 104),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z5053 u117 117) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u12 Z1406 12),Z5513,(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6272,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3721,(R Z7070 u80 80),Z3721,Z3721⟩⟩,⟨⟨Z628,(R (R Z5129 u20 20) u84 84),Z628,Z628⟩,⟨(R u65 Z1704 65),(R Z5651 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2839,(R Z6528 u116 116),Z2839,Z2839⟩,⟨Z4116,(R Z7255 u116 116),Z4116,Z4116⟩⟩,⟨⟨(R Z911 u84 84),Z5253,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1879,(R Z5782 u127 127),Z1879,Z1879⟩,⟨(R (R Z3069 u91 91) u127 127),Z6753,(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩,⟨(R Z4408 u117 117),Z7589,(R Z4408 u117 117),(R Z4408 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4478,Z7688,(R u1 Z17 1)⟩,⟨Z1046,(R (R Z5309 u117 117) u127 127),Z1046,Z1046⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5816 u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3318,Z6795,Z3318,Z3318⟩⟩,⟨⟨Z267,(R Z4953 u91 91),Z267,Z267⟩,⟨Z1222,(R Z5437 u91 91),Z1222,Z1222⟩,⟨(R u111 Z2226 111),Z6100,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3566,(R Z6936 u80 80),Z3566,Z3566⟩⟩,⟨⟨(R u12 Z452 12),(R (R Z5076 u20 20) u84 84),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R Z1495 u94 94),(R Z5562 u117 117),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2657,Z6356,Z2657,Z2657⟩,⟨Z3800,(R Z7132 u104 104),Z3800,Z3800⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z5156 u20 20) u84 84) u127 127),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1758,(R Z5694 u117 117),Z1758,Z1758⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R Z6612 u104 104),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩,⟨(R (R Z4172 u20 20) u84 84),(R Z7300 u80 80),(R (R Z4172 u20 20) u84 84),(R (R Z4172 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4579,(R (R Z7761 u104 104) u116 116),(R u65 Z33 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5350,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1996 7),(R Z5867 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3375,Z6849,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z314 7),Z4983,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1279 121),(R (R Z5469 u91 91) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6150 u104 104),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3613,Z6991,Z3613,Z3613⟩⟩,⟨⟨(R Z492 u76 76),(R (R (R Z5093 u20 20) u84 84) u91 91),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R Z1602 u91 91) u127 127),Z5589,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2678,Z6412,Z2678,Z2678⟩,⟨Z3854,(R Z7193 u80 80),Z3854,Z3854⟩⟩,⟨⟨(R u12 Z770 12),(R (R Z5181 u20 20) u84 84),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1802,(R Z5721 u117 117),Z1802,Z1802⟩,⟨(R u121 Z2953 121),(R Z6686 u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z4243,(R (R Z7448 u80 80) u104 104),Z4243,Z4243⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4703,(R Z7803 u104 104),(R u65 Z66 65)⟩,⟨(R Z1128 u94 94),Z5382,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2095 57),Z5986,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3447,Z6884,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z332 71),(R Z5020 u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1340 u94 94),(R (R Z5498 u91 91) u127 127),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u57 Z2518 57),(R Z6216 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3691,(R Z7048 u104 104),Z3691,Z3691⟩⟩,⟨⟨(R u12 Z560 12),(R (R Z5115 u20 20) u84 84),(R u12 Z560 12),(R u12 Z560 12)⟩,⟨Z1659,Z5629,Z1659,Z1659⟩,⟨(R u126 Z2818 126),Z6472,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4060,Z7226,Z4060,Z4060⟩⟩,⟨⟨Z859,(R Z5212 u91 91),Z859,Z859⟩,⟨Z1830,Z5759,Z1830,Z1830⟩,⟨Z3018,(R Z6733 u80 80),Z3018,Z3018⟩,⟨(R Z4322 u91 91),Z7513,(R Z4322 u91 91),(R Z4322 u91 91)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4910 u20 20) u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1167 71),(R Z5418 u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 Z2166 108),Z6032,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3521,Z6905,Z3521,Z3521⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R Z5057 u20 20) u84 84),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1433,Z5518,Z1433,Z1433⟩,⟨Z2605,(R Z6294 u80 80),Z2605,Z2605⟩,⟨Z3737,(R Z7074 u80 80),Z3737,Z3737⟩⟩,⟨⟨Z635,(R (R Z5135 u20 20) u84 84),Z635,Z635⟩,⟨Z1724,Z5661,Z1724,Z1724⟩,⟨(R (R Z2872 u117 117) u127 127),Z6538,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨(R (R Z4122 u20 20) u84 84),Z7264,(R (R Z4122 u20 20) u84 84),(R (R Z4122 u20 20) u84 84)⟩⟩,⟨⟨Z915,(R Z5267 u127 127),Z915,Z915⟩,⟨Z1894,Z5786,Z1894,Z1894⟩,⟨(R u108 Z3107 108),Z6757,(R u108 Z3107 108),(R u108 Z3107 108)⟩,⟨Z4428,(R Z7595 u116 116),Z4428,Z4428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4499 u117 117),Z7733,(R u65 Z21 65)⟩,⟨Z1070,(R Z5315 u91 91),Z1070,Z1070⟩,⟨Z1969,(R Z5832 u117 117),Z1969,Z1969⟩,⟨Z3326,Z6808,Z3326,Z3326⟩⟩,⟨⟨Z284,(R Z4963 u91 91),Z284,Z284⟩,⟨(R Z1229 u84 84),(R (R Z5442 u91 91) u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u112 (R u108 Z2273 108) 112),(R Z6110 u80 80),(R u112 (R u108 Z2273 108) 112),(R u112 (R u108 Z2273 108) 112)⟩,⟨Z3572,(R Z6940 u80 80),Z3572,Z3572⟩⟩,⟨⟨Z472,(R (R Z5080 u20 20) u84 84),Z472,Z472⟩,⟨Z1553,(R Z5576 u127 127),Z1553,Z1553⟩,⟨(R Z2661 u116 116),Z6368,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3806,(R Z7147 u104 104),Z3806,Z3806⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5162 u20 20) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1762,Z5699,Z1762,Z1762⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z6634 u104 104),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩,⟨(R (R Z4178 u20 20) u84 84),Z7335,(R (R Z4178 u20 20) u84 84),(R (R Z4178 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4592,(R Z7774 u116 116),(R u1 Z37 1)⟩,⟨Z1106,Z5360,Z1106,Z1106⟩,⟨(R u111 (R u71 Z2021 71) 111),(R (R Z5871 u117 117) u127 127),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨Z3382,Z6856,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z319 71),Z4992,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5473 u91 91),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R Z2346 u110 110),Z6168,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3644,(R Z6999 u116 116),Z3644,Z3644⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R (R (R Z5098 u20 20) u84 84) u91 91) u117 117),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1606,Z5596,Z1606,Z1606⟩,⟨(R Z2691 u20 20),Z6428,(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z3862,(R (R Z7197 u80 80) u104 104),Z3862,Z3862⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5185 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1813,Z5730,Z1813,Z1813⟩,⟨(R u121 Z2957 121),Z6713,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4266,(R Z7461 u80 80),Z4266,Z4266⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4720 u117 117) u127 127),Z7822,(R u65 Z70 65)⟩,⟨(R u7 Z1137 7),(R Z5389 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2121 121),Z5996,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3470,Z6888,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z336 7),(R Z5028 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1358,(R (R Z5504 u91 91) u117 117),Z1358,Z1358⟩,⟨(R u121 Z2547 121),Z6240,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3708,Z7058,Z3708,Z3708⟩⟩,⟨⟨Z606,(R (R Z5121 u20 20) u84 84),Z606,Z606⟩,⟨(R u65 Z1689 65),(R Z5642 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2827,Z6494,Z2827,Z2827⟩,⟨Z4072,Z7237,Z4072,Z4072⟩⟩,⟨⟨(R Z887 u20 20),Z5222,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1839 u44 44),(R Z5764 u117 117),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u57 Z3022 57),Z6740,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R Z4340 u91 91),Z7530,(R Z4340 u91 91),(R Z4340 u91 91)⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4918 u20 20) u84 84),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u71 Z1174 71),(R Z5422 u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2189,Z6048,Z2189,Z2189⟩,⟨Z3530,Z6909,Z3530,Z3530⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5061 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u91 91),Z5530,(R (R (R Z1444 u76 76) u84 84) u91 91),(R (R (R Z1444 u76 76) u84 84) u91 91)⟩,⟨Z2611,(R Z6308 u80 80),Z2611,Z2611⟩,⟨Z3763,(R (R Z7080 u80 80) u116 116),Z3763,Z3763⟩⟩,⟨⟨Z649,(R (R Z5139 u20 20) u84 84),Z649,Z649⟩,⟨Z1741,(R Z5668 u117 117),Z1741,Z1741⟩,⟨(R Z2876 u127 127),(R Z6552 u104 104),(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨(R (R Z4128 u20 20) u84 84),(R Z7270 u116 116),(R (R Z4128 u20 20) u84 84),(R (R Z4128 u20 20) u84 84)⟩⟩,⟨⟨(R Z940 u20 20),(R Z5276 u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1902,(R Z5792 u117 117),Z1902,Z1902⟩,⟨(R u126 Z3197 126),Z6763,(R u126 Z3197 126),(R u126 Z3197 126)⟩,⟨Z4447,Z7612,Z4447,Z4447⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4463,(R Z7641 u116 116),(R u1 Z6 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5291 u127 127),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R Z1922 u117 117),(R Z5806 u127 127),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z6783 u80 80),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4937 u91 91),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1203 u20 20),(R Z5428 u91 91),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u108 Z2217 108),Z6062,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3546,Z6922,Z3546,Z3546⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5541 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2623,(R Z6324 u80 80),Z2623,Z2623⟩,⟨Z3782,Z7087,Z3782,Z3782⟩⟩,⟨⟨Z654,(R (R (R Z5147 u20 20) u84 84) u127 127),Z654,Z654⟩,⟨Z1750,Z5677,Z1750,Z1750⟩,⟨(R u64 Z2886 64),Z6580,(R u64 Z2886 64),(R u64 Z2886 64)⟩,⟨(R (R Z4142 u20 20) u84 84),(R Z7281 u116 116),(R (R Z4142 u20 20) u84 84),(R (R Z4142 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4519,(R Z7743 u104 104),(R u65 Z26 65)⟩,⟨Z1076,(R (R Z5323 u91 91) u117 117),Z1076,Z1076⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z5837 u127 127),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z3351,Z6839,Z3351,Z3351⟩⟩,⟨⟨Z293,Z4971,Z293,Z293⟩,⟨Z1235,(R Z5452 u91 91),Z1235,Z1235⟩,⟨(R u108 Z2282 108),Z6126,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3591,Z6973,Z3591,Z3591⟩⟩,⟨⟨Z485,(R (R Z5086 u20 20) u84 84),Z485,Z485⟩,⟨Z1574,(R Z5582 u117 117),Z1574,Z1574⟩,⟨Z2667,(R Z6394 u116 116),Z2667,Z2667⟩,⟨Z3830,(R Z7158 u104 104),Z3830,Z3830⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5168 u20 20) u84 84) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1787,Z5705,Z1787,Z1787⟩,⟨(R u57 Z2946 57),(R Z6654 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R (R Z4187 u20 20) u84 84) u127 127),(R Z7403 u80 80),(R (R (R Z4187 u20 20) u84 84) u127 127),(R (R (R Z4187 u20 20) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4640,(R Z7785 u116 116),(R u1 Z42 1)⟩,⟨Z1115,(R Z5372 u127 127),Z1115,Z1115⟩,⟨Z2053,Z5964,Z2053,Z2053⟩,⟨Z3390,(R Z6867 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z325 71),(R Z5008 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1316,(R Z5483 u91 91),Z1316,Z1316⟩,⟨(R u112 (R u111 Z2434 111) 112),Z6184,(R u112 (R u111 Z2434 111) 112),(R u112 (R u111 Z2434 111) 112)⟩,⟨Z3663,(R Z7038 u80 80),Z3663,Z3663⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z5103 u20 20) u84 84),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u64 Z1626 64),Z5614,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6448,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3875,Z7205,Z3875,Z3875⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5190 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1818,(R (R Z5749 u117 117) u127 127),Z1818,Z1818⟩,⟨(R u121 Z2962 121),Z6720,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4280,(R (R Z7472 u80 80) u116 116),Z4280,Z4280⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4731 u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5396 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2131,Z6008,Z2131,Z2131⟩,⟨Z3495,Z6893,Z3495,Z3495⟩⟩,⟨⟨(R u7 Z341 7),Z5048,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1398,Z5509,Z1398,Z1398⟩,⟨Z2576,Z6260,Z2576,Z2576⟩,⟨Z3716,(R Z7063 u104 104),Z3716,Z3716⟩⟩,⟨⟨Z623,(R (R (R Z5126 u20 20) u84 84) u127 127),Z623,Z623⟩,⟨(R u65 Z1700 65),(R Z5648 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2834,(R Z6514 u104 104),Z2834,Z2834⟩,⟨Z4104,Z7250,Z4104,Z4104⟩⟩,⟨⟨Z908,Z5244,Z908,Z908⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5778 u127 127),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u121 Z3046 121),(R Z6749 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨Z4388,Z7572,Z4388,Z4388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4472,Z7659,(R u1 Z14 1)⟩,⟨Z1032,(R Z5306 u127 127),Z1032,Z1032⟩,⟨Z1928,(R (R Z5813 u117 117) u127 127),Z1928,Z1928⟩,⟨(R u64 (R u62 Z3277 62) 64),(R (R Z6788 u80 80) u104 104),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4950,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1210,(R Z5433 u91 91),Z1210,Z1210⟩,⟨(R u111 (R u108 Z2222 108) 111),(R Z6082 u104 104),(R u111 (R u108 Z2222 108) 111),(R u111 (R u108 Z2222 108) 111)⟩,⟨Z3551,Z6926,Z3551,Z3551⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5073 u20 20) u84 84) u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1485,Z5557,Z1485,Z1485⟩,⟨Z2652,(R (R Z6344 u80 80) u116 116),Z2652,Z2652⟩,⟨Z3793,Z7128,Z3793,Z3793⟩⟩,⟨⟨Z683,(R (R (R Z5153 u20 20) u84 84) u117 117),Z683,Z683⟩,⟨Z1755,Z5684,Z1755,Z1755⟩,⟨Z2897,Z6600,Z2897,Z2897⟩,⟨(R (R Z4152 u20 20) u84 84),(R Z7297 u80 80),(R (R Z4152 u20 20) u84 84),(R (R Z4152 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4556,(R Z7752 u116 116),(R u65 Z30 65)⟩,⟨Z1088,Z5337,Z1088,Z1088⟩,⟨(R u7 Z1987 7),(R Z5864 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3359,(R Z6846 u116 116),Z3359,Z3359⟩⟩,⟨⟨Z297,(R Z4978 u127 127),Z297,Z297⟩,⟨(R u121 Z1268 121),(R Z5462 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z6136,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3609,Z6986,Z3609,Z3609⟩⟩,⟨⟨(R Z489 u76 76),(R (R (R Z5090 u20 20) u84 84) u91 91),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1582,(R Z5586 u127 127),Z1582,Z1582⟩,⟨Z2672,Z6406,Z2672,Z2672⟩,⟨Z3839,(R Z7190 u80 80),Z3839,Z3839⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5178 u20 20) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1794,(R Z5713 u117 117),Z1794,Z1794⟩,⟨(R u121 Z2950 121),Z6672,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z4231,(R Z7444 u80 80),Z4231,Z4231⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4691 u127 127),Z7797,(R u65 Z63 65)⟩,⟨(R Z1124 u94 94),Z5379,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2083,Z5976,Z2083,Z2083⟩,⟨Z3433,(R (R Z6876 u104 104) u116 116),Z3433,Z3433⟩⟩,⟨⟨(R u71 Z329 71),Z5016,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1336 u94 94),(R (R Z5487 u91 91) u127 127),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2507,Z6200,Z2507,Z2507⟩,⟨Z3679,Z7044,Z3679,Z3679⟩⟩,⟨⟨(R u12 Z554 12),(R (R Z5112 u20 20) u84 84),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5624 u127 127),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u126 Z2813 126),Z6460,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3884,Z7217,Z3884,Z3884⟩⟩,⟨⟨(R u65 Z853 65),Z5206,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1824,Z5753,Z1824,Z1824⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6729 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4310 u127 127),Z7503,(R Z4310 u127 127),(R Z4310 u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4907 u20 20) u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1161 71),Z5415,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6024 u116 116),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3503,(R Z6899 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z361 71),Z5054,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1407,Z5515,Z1407,Z1407⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6276 u104 104),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3722,(R Z7071 u80 80),Z3722,Z3722⟩⟩,⟨⟨Z629,(R (R Z5130 u20 20) u84 84),Z629,Z629⟩,⟨Z1706,(R Z5652 u127 127),Z1706,Z1706⟩,⟨Z2848,Z6532,Z2848,Z2848⟩,⟨(R Z4119 u127 127),Z7256,(R Z4119 u127 127),(R Z4119 u127 127)⟩⟩,⟨⟨(R Z912 u84 84),Z5256,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1885,(R Z5783 u117 117),Z1885,Z1885⟩,⟨Z3071,Z6754,Z3071,Z3071⟩,⟨(R Z4420 u127 127),Z7590,(R Z4420 u127 127),(R Z4420 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4484,Z7691,(R u1 Z18 1)⟩,⟨Z1047,Z5310,Z1047,Z1047⟩,⟨Z1956,(R Z5828 u117 117),Z1956,Z1956⟩,⟨Z3319,Z6796,Z3319,Z3319⟩⟩,⟨⟨Z268,(R Z4955 u91 91),Z268,Z268⟩,⟨Z1223,(R Z5438 u91 91),Z1223,Z1223⟩,⟨(R u111 Z2233 111),Z6102,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3568,(R Z6937 u80 80),Z3568,Z3568⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z5077 u20 20) u84 84),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R Z1496 u94 94),Z5563,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2658,Z6358,Z2658,Z2658⟩,⟨Z3801,(R Z7135 u116 116),Z3801,Z3801⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5157 u20 20) u84 84),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1759,Z5696,Z1759,Z1759⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z6622 u116 116),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,⟨(R (R (R Z4174 u20 20) u84 84) u117 117),(R Z7301 u80 80),(R (R (R Z4174 u20 20) u84 84) u117 117),(R (R (R Z4174 u20 20) u84 84) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4582,(R Z7768 u116 116),(R u65 Z34 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5351 u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2016 71),(R Z5868 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3376,(R Z6851 u104 104),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z315 7),(R Z4987 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1280 121),(R Z5470 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u111 Z2332 111),(R Z6152 u104 104),(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3620,Z6993,Z3620,Z3620⟩⟩,⟨⟨Z493,(R (R (R Z5094 u20 20) u84 84) u91 91),Z493,Z493⟩,⟨(R Z1603 u127 127),Z5590,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2680,Z6416,Z2680,Z2680⟩,⟨Z3858,(R Z7194 u80 80),Z3858,Z3858⟩⟩,⟨⟨(R u12 Z775 12),(R (R (R Z5182 u20 20) u84 84) u127 127),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1803,Z5723,Z1803,Z1803⟩,⟨(R u121 Z2954 121),(R Z6688 u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4252 u127 127),(R (R Z7451 u80 80) u116 116),(R Z4252 u127 127),(R Z4252 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4707 u127 127),(R (R Z7810 u104 104) u116 116),(R u65 Z67 65)⟩,⟨Z1129,(R Z5386 u117 117),Z1129,Z1129⟩,⟨(R u121 Z2115 121),Z5988,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3454,Z6885,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z333 71),Z5021,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1346,(R (R Z5499 u91 91) u117 117),Z1346,Z1346⟩,⟨(R u121 Z2535 121),(R Z6226 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3694,(R Z7051 u116 116),Z3694,Z3694⟩⟩,⟨⟨(R u12 Z563 12),(R (R Z5117 u20 20) u84 84),(R u12 Z563 12),(R u12 Z563 12)⟩,⟨(R u1 Z1663 1),Z5630,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2821 u117 117),(R Z6476 u104 104),(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨(R Z4063 u91 91),Z7227,(R Z4063 u91 91),(R Z4063 u91 91)⟩⟩,⟨⟨Z864,(R Z5219 u91 91),Z864,Z864⟩,⟨Z1831,(R Z5760 u127 127),Z1831,Z1831⟩,⟨(R u57 Z3019 57),Z6737,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R Z4331 u91 91),(R Z7520 u116 116),(R Z4331 u91 91),(R Z4331 u91 91)⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4911 u20 20) u84 84),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u71 Z1169 71),(R Z5419 u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2171,Z6036,Z2171,Z2171⟩,⟨Z3522,Z6906,Z3522,Z3522⟩⟩,⟨⟨Z387,(R (R (R Z5058 u20 20) u84 84) u91 91),Z387,Z387⟩,⟨(R (R (R Z1441 u76 76) u84 84) u91 91),Z5519,(R (R (R Z1441 u76 76) u84 84) u91 91),(R (R (R Z1441 u76 76) u84 84) u91 91)⟩,⟨(R Z2607 u116 116),(R Z6296 u80 80),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3738,(R Z7075 u80 80),Z3738,Z3738⟩⟩,⟨⟨Z644,(R (R Z5136 u20 20) u84 84),Z644,Z644⟩,⟨Z1726,(R Z5662 u127 127),Z1726,Z1726⟩,⟨(R (R Z2873 u117 117) u127 127),Z6542,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨(R (R Z4123 u20 20) u84 84),Z7265,(R (R Z4123 u20 20) u84 84),(R (R Z4123 u20 20) u84 84)⟩⟩,⟨⟨(R Z916 u84 84),(R Z5273 u117 117),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1895,(R Z5787 u127 127),Z1895,Z1895⟩,⟨(R (R Z3119 u116 116) u128 128),Z6758,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,⟨Z4431,Z7596,Z4431,Z4431⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4503,Z7735,(R u65 Z22 65)⟩,⟨(R Z1072 u117 117),(R Z5317 u91 91),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z5833 u117 117),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z3328,Z6811,Z3328,Z3328⟩⟩,⟨⟨Z287,(R Z4964 u91 91),Z287,Z287⟩,⟨(R Z1230 u84 84),(R Z5443 u91 91),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u112 (R u108 Z2274 108) 112),(R Z6112 u80 80),(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨Z3574,(R (R Z6941 u80 80) u104 104),Z3574,Z3574⟩⟩,⟨⟨Z473,(R (R Z5082 u20 20) u84 84),Z473,Z473⟩,⟨Z1554,(R Z5577 u117 117),Z1554,Z1554⟩,⟨(R Z2662 u116 116),Z6376,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3808,(R Z7150 u116 116),Z3808,Z3808⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5163 u20 20) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1763,(R Z5701 u127 127),Z1763,Z1763⟩,⟨(R u57 Z2939 57),(R Z6636 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R Z4179 u20 20) u84 84),Z7336,(R (R Z4179 u20 20) u84 84),(R (R Z4179 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4599,Z7775,(R u1 Z38 1)⟩,⟨Z1108,Z5361,Z1108,Z1108⟩,⟨(R u71 Z2022 71),(R Z5872 u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3384,Z6857,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z320 71),Z4996,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5475 u91 91),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u112 (R u111 Z2428 111) 112),Z6172,(R u112 (R u111 Z2428 111) 112),(R u112 (R u111 Z2428 111) 112)⟩,⟨Z3645,Z7003,Z3645,Z3645⟩⟩,⟨⟨(R Z541 u76 76),(R (R (R Z5099 u20 20) u84 84) u91 91),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1614,(R Z5597 u127 127),Z1614,Z1614⟩,⟨(R Z2692 u20 20),(R Z6430 u104 104),(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨Z3863,(R (R Z7200 u80 80) u116 116),Z3863,Z3863⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5186 u20 20) u84 84) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1814,(R Z5739 u117 117),Z1814,Z1814⟩,⟨(R u121 Z2958 121),Z6715,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z4272,(R Z7462 u80 80),Z4272,Z4272⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4723,(R (R Z7825 u104 104) u116 116),(R u65 Z71 65)⟩,⟨(R u7 Z1139 7),Z5391,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2123 121),Z5998,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3472,Z6889,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z337 7),Z5033,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1364,(R (R (R Z5505 u91 91) u117 117) u127 127),Z1364,Z1364⟩,⟨(R u121 Z2548 121),Z6244,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3710,Z7059,Z3710,Z3710⟩⟩,⟨⟨Z609,(R (R Z5122 u20 20) u84 84),Z609,Z609⟩,⟨(R u65 Z1692 65),(R Z5643 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2828,Z6500,Z2828,Z2828⟩,⟨Z4079,Z7240,Z4079,Z4079⟩⟩,⟨⟨Z895,Z5233,Z895,Z895⟩,⟨(R u108 Z1846 108),Z5765,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u57 Z3030 57),Z6741,(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R (R Z4356 u91 91) u117 117),Z7538,(R (R Z4356 u91 91) u117 117),(R (R Z4356 u91 91) u117 117)⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4919 u20 20) u84 84),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u71 Z1175 71),(R Z5423 u91 91),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2210 u44 44) u47 47),Z6052,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨Z3531,Z6911,Z3531,Z3531⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5063 u20 20) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R Z5531 u127 127),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R Z2612 u116 116),(R Z6310 u80 80),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3775,(R Z7081 u80 80),Z3775,Z3775⟩⟩,⟨⟨Z650,(R (R Z5140 u20 20) u84 84),Z650,Z650⟩,⟨Z1743,Z5669,Z1743,Z1743⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6562 u116 116),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R (R (R Z4131 u20 20) u84 84) u91 91),(R Z7273 u104 104),(R (R (R Z4131 u20 20) u84 84) u91 91),(R (R (R Z4131 u20 20) u84 84) u91 91)⟩⟩,⟨⟨(R Z942 u20 20),Z5282,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1918 u117 117),Z5793,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u126 Z3204 126),(R Z6764 u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩,⟨Z4451,Z7617,Z4451,Z4451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4466 u127 127),Z7646,(R u1 Z7 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5302 u127 127),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R Z1923 u117 117),Z5808,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z6784 u80 80),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4939,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1205 u20 20),(R Z5429 u91 91),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u108 Z2219 108),Z6068,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3547,Z6923,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5070 u20 20) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5548,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2632,(R Z6328 u80 80),Z2632,Z2632⟩,⟨Z3783,(R Z7093 u116 116),Z3783,Z3783⟩⟩,⟨⟨Z657,(R (R Z5148 u20 20) u84 84),Z657,Z657⟩,⟨Z1751,Z5678,Z1751,Z1751⟩,⟨(R u64 Z2887 64),(R Z6584 u104 104),(R u64 Z2887 64),(R u64 Z2887 64)⟩,⟨(R (R Z4144 u20 20) u84 84),(R (R Z7285 u104 104) u116 116),(R (R Z4144 u20 20) u84 84),(R (R Z4144 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4535,(R Z7746 u116 116),(R u65 Z27 65)⟩,⟨Z1077,(R Z5324 u91 91),Z1077,Z1077⟩,⟨Z1977,(R Z5853 u117 117),Z1977,Z1977⟩,⟨Z3352,Z6840,Z3352,Z3352⟩⟩,⟨⟨Z294,(R Z4975 u117 117),Z294,Z294⟩,⟨(R u57 Z1239 57),(R (R Z5453 u91 91) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u112 (R u108 Z2285 108) 112),Z6128,(R u112 (R u108 Z2285 108) 112),(R u112 (R u108 Z2285 108) 112)⟩,⟨Z3593,Z6976,Z3593,Z3593⟩⟩,⟨⟨Z486,(R (R (R Z5087 u20 20) u84 84) u127 127),Z486,Z486⟩,⟨Z1577,(R (R Z5583 u117 117) u127 127),Z1577,Z1577⟩,⟨Z2668,Z6400,Z2668,Z2668⟩,⟨Z3833,(R (R Z7165 u104 104) u116 116),Z3833,Z3833⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5169 u20 20) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1788,(R Z5706 u127 127),Z1788,Z1788⟩,⟨(R u57 Z2947 57),(R Z6656 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R (R Z4188 u20 20) u84 84) u127 127),(R (R Z7409 u80 80) u116 116),(R (R (R Z4188 u20 20) u84 84) u127 127),(R (R (R Z4188 u20 20) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4675,(R (R Z7789 u104 104) u116 116),(R u1 Z44 1)⟩,⟨Z1118,Z5376,Z1118,Z1118⟩,⟨(R Z2054 u48 48),Z5968,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨Z3425,Z6868,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z326 71),Z5009,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1317,(R (R Z5484 u91 91) u117 117),Z1317,Z1317⟩,⟨(R u111 Z2438 111),Z6188,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨Z3671,Z7041,Z3671,Z3671⟩⟩,⟨⟨(R u12 Z549 12),(R (R Z5107 u20 20) u84 84),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨Z1637,Z5615,Z1637,Z1637⟩,⟨(R (R Z2744 u54 54) u61 61),Z6450,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3881,Z7207,Z3881,Z3881⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5191 u20 20) u84 84) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1819,Z5750,Z1819,Z1819⟩,⟨(R u121 Z2963 121),Z6723,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4284,(R (R Z7477 u80 80) u116 116),Z4284,Z4284⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4904 u20 20) u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5407 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6010 u104 104),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3498,Z6894,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z342 7),(R Z5051 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u12 Z1400 12),Z5511,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6264,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3718,Z7067,Z3718,Z3718⟩⟩,⟨⟨Z625,(R (R Z5127 u20 20) u84 84),Z625,Z625⟩,⟨(R u65 Z1701 65),(R (R Z5649 u117 117) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2836,(R Z6516 u104 104),Z2836,Z2836⟩,⟨(R Z4105 u117 117),Z7251,(R Z4105 u117 117),(R Z4105 u117 117)⟩⟩,⟨⟨Z909,Z5245,Z909,Z909⟩,⟨Z1871,(R Z5779 u117 117),Z1871,Z1871⟩,⟨(R u121 Z3047 121),Z6750,(R u121 Z3047 121),(R u121 Z3047 121)⟩,⟨Z4390,Z7578,Z4390,Z4390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4474,(R Z7665 u116 116),(R u1 Z15 1)⟩,⟨Z1038,(R Z5307 u117 117),Z1038,Z1038⟩,⟨Z1931,Z5814,Z1931,Z1931⟩,⟨(R u64 (R u62 Z3279 62) 64),(R (R Z6791 u80 80) u116 116),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4951 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1212,(R Z5434 u91 91),Z1212,Z1212⟩,⟨(R u108 Z2223 108),(R Z6084 u104 104),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3563,(R Z6927 u104 104),Z3563,Z3563⟩⟩,⟨⟨Z436,(R (R Z5074 u20 20) u84 84),Z436,Z436⟩,⟨Z1487,(R Z5558 u127 127),Z1487,Z1487⟩,⟨Z2655,(R Z6348 u80 80),Z2655,Z2655⟩,⟨Z3795,Z7129,Z3795,Z3795⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z5154 u20 20) u84 84),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1756,Z5685,Z1756,Z1756⟩,⟨(R u64 Z2898 64),Z6604,(R u64 Z2898 64),(R u64 Z2898 64)⟩,⟨(R (R Z4167 u20 20) u84 84),(R Z7298 u80 80),(R (R Z4167 u20 20) u84 84),(R (R Z4167 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4571,Z7753,(R u65 Z31 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5339 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),(R (R Z5865 u117 117) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3372,Z6847,Z3372,Z3372⟩⟩,⟨⟨Z298,Z4979,Z298,Z298⟩,⟨(R u121 Z1270 121),(R (R Z5463 u91 91) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6144,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3610,(R Z6987 u104 104),Z3610,Z3610⟩⟩,⟨⟨(R Z490 u76 76),(R (R (R Z5091 u20 20) u84 84) u91 91),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R Z1600 u91 91),Z5587,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2674,Z6408,Z2674,Z2674⟩,⟨Z3840,(R Z7191 u80 80),Z3840,Z3840⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R (R (R Z5179 u20 20) u84 84) u117 117),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1797,Z5714,Z1797,Z1797⟩,⟨(R u121 Z2951 121),(R (R Z6682 u104 104) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z4235,(R Z7445 u80 80),Z4235,Z4235⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4695 u117 117),(R Z7798 u104 104),(R u65 Z64 65)⟩,⟨(R Z1126 u94 94),Z5380,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2086 57),Z5980,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3443,(R Z6877 u104 104),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z330 71),(R Z5017 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1337 u94 94),(R Z5494 u91 91),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u57 Z2509 57),Z6208,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3689,Z7045,Z3689,Z3689⟩⟩,⟨⟨(R u12 Z557 12),(R (R Z5113 u20 20) u84 84),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5627,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u126 Z2815 126),Z6464,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R (R Z4052 u20 20) u84 84),Z7220,(R (R Z4052 u20 20) u84 84),(R (R Z4052 u20 20) u84 84)⟩⟩,⟨⟨(R u65 Z854 65),(R Z5208 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1825,(R Z5757 u117 117),Z1825,Z1825⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6731,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R Z4312 u127 127),(R Z7510 u116 116),(R Z4312 u127 127),(R Z4312 u127 127)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4908 u20 20) u84 84),Z141,Z141⟩,⟨(R u71 Z1163 71),(R Z5416 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6028,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3505,Z6900,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z363 71),(R Z5055 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u12 Z1410 12),Z5516,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2593,(R Z6288 u116 116),Z2593,Z2593⟩,⟨Z3733,(R Z7072 u80 80),Z3733,Z3733⟩⟩,⟨⟨Z631,(R (R Z5132 u20 20) u84 84),Z631,Z631⟩,⟨Z1712,Z5655,Z1712,Z1712⟩,⟨Z2857,Z6534,Z2857,Z2857⟩,⟨(R Z4120 u127 127),Z7257,(R Z4120 u127 127),(R Z4120 u127 127)⟩⟩,⟨⟨(R Z913 u84 84),(R Z5257 u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1888,(R Z5784 u117 117),Z1888,Z1888⟩,⟨(R u64 Z3089 64),Z6755,(R u64 Z3089 64),(R u64 Z3089 64)⟩,⟨Z4422,Z7591,Z4422,Z4422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4491,Z7704,(R u65 Z19 65)⟩,⟨Z1049,(R Z5311 u127 127),Z1049,Z1049⟩,⟨Z1957,Z5829,Z1957,Z1957⟩,⟨Z3321,Z6798,Z3321,Z3321⟩⟩,⟨⟨Z269,(R Z4956 u91 91),Z269,Z269⟩,⟨Z1224,(R (R Z5439 u91 91) u117 117),Z1224,Z1224⟩,⟨(R u112 (R u108 Z2269 108) 112),Z6104,(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,⟨Z3569,(R Z6938 u80 80),Z3569,Z3569⟩⟩,⟨⟨(R u12 Z456 12),(R (R Z5078 u20 20) u84 84),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R Z1497 u94 94),(R Z5565 u127 127),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2659,Z6360,Z2659,Z2659⟩,⟨Z3803,Z7137,Z3803,Z3803⟩⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R (R Z5159 u20 20) u84 84),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨Z1760,(R Z5697 u127 127),Z1760,Z1760⟩,⟨(R (R Z2928 u104 104) u128 128),Z6628,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,⟨(R (R (R Z4176 u20 20) u84 84) u117 117),(R (R Z7302 u80 80) u104 104),(R (R (R Z4176 u20 20) u84 84) u117 117),(R (R (R Z4176 u20 20) u84 84) u117 117)⟩⟩⟩,⟨⟨⟨Z35,Z4584,Z7769,Z35⟩,⟨Z1103,Z5352,Z1103,Z1103⟩,⟨(R u111 (R u71 Z2018 71) 111),(R Z5869 u117 117),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨Z3378,(R Z6854 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z317 7),(R Z4990 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1288,(R Z5471 u91 91),Z1288,Z1288⟩,⟨(R u111 Z2334 111),(R Z6162 u116 116),(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3633,Z6995,Z3633,Z3633⟩⟩,⟨⟨(R u12 Z503 12),(R (R (R Z5096 u20 20) u84 84) u91 91),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R Z1604 u91 91) u127 127),Z5592,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2683,Z6420,Z2683,Z2683⟩,⟨Z3859,(R Z7195 u80 80),Z3859,Z3859⟩⟩,⟨⟨(R Z782 u48 48),(R (R (R Z5183 u20 20) u84 84) u117 117),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1805,(R Z5724 u127 127),Z1805,Z1805⟩,⟨(R u121 Z2955 121),(R Z6710 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4256 u91 91),(R Z7452 u80 80),(R Z4256 u91 91),(R Z4256 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4711 u117 117),(R Z7817 u116 116),(R u65 Z68 65)⟩,⟨(R u7 Z1132 7),Z5387,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2117 121),Z5990,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3458,(R Z6886 u80 80),Z3458,Z3458⟩⟩,⟨⟨Z334,Z5026,Z334,Z334⟩,⟨Z1347,(R Z5500 u91 91),Z1347,Z1347⟩,⟨(R u121 Z2541 121),Z6232,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3696,Z7055,Z3696,Z3696⟩⟩,⟨⟨(R (R u12 Z570 12) u44 44),(R (R Z5118 u20 20) u84 84),(R (R u12 Z570 12) u44 44),(R (R u12 Z570 12) u44 44)⟩,⟨(R u1 Z1666 1),(R Z5631 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2825,(R Z6488 u116 116),Z2825,Z2825⟩,⟨Z4069,Z7230,Z4069,Z4069⟩⟩,⟨⟨Z882,(R Z5220 u91 91),Z882,Z882⟩,⟨Z1834,Z5762,Z1834,Z1834⟩,⟨(R u57 Z3020 57),Z6738,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4332 u91 91),Z7525,(R Z4332 u91 91),(R Z4332 u91 91)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4913 u20 20) u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1171 71),(R Z5420 u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 Z2177 108),Z6040,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3524,Z6907,Z3524,Z3524⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5059 u20 20) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1442 u84 84) u91 91),(R Z5520 u127 127),(R (R Z1442 u84 84) u91 91),(R (R Z1442 u84 84) u91 91)⟩,⟨(R Z2608 u116 116),(R Z6300 u80 80),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3739,(R Z7076 u80 80),Z3739,Z3739⟩⟩,⟨⟨Z646,(R (R (R Z5137 u20 20) u84 84) u127 127),Z646,Z646⟩,⟨Z1729,Z5663,Z1729,Z1729⟩,⟨(R Z2874 u117 117),Z6544,(R Z2874 u117 117),(R Z2874 u117 117)⟩,⟨(R (R Z4124 u20 20) u84 84),Z7266,(R (R Z4124 u20 20) u84 84),(R (R Z4124 u20 20) u84 84)⟩⟩,⟨⟨Z917,Z5274,Z917,Z917⟩,⟨Z1897,(R Z5788 u127 127),Z1897,Z1897⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6759 u104 104),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,⟨Z4435,Z7599,Z4435,Z4435⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4506,(R Z7736 u104 104),(R u65 Z23 65)⟩,⟨(R Z1073 u117 117),(R Z5318 u91 91),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R (R Z1972 u104 104) u110 110),(R (R Z5834 u117 117) u127 127),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z3333,Z6817,Z3333,Z3333⟩⟩,⟨⟨Z288,(R (R Z4965 u91 91) u127 127),Z288,Z288⟩,⟨(R Z1231 u84 84),(R Z5444 u91 91),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u108 Z2276 108),Z6114,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3575,Z6950,Z3575,Z3575⟩⟩,⟨⟨Z476,(R (R Z5083 u20 20) u84 84),Z476,Z476⟩,⟨Z1557,Z5578,Z1557,Z1557⟩,⟨(R Z2663 u116 116),Z6380,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3809,(R Z7153 u104 104),Z3809,Z3809⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5164 u20 20) u84 84) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1764,(R Z5702 u117 117),Z1764,Z1764⟩,⟨(R u57 Z2940 57),(R Z6646 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R (R Z4183 u20 20) u84 84),Z7337,(R (R Z4183 u20 20) u84 84),(R (R Z4183 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4614,(R Z7777 u104 104),(R u1 Z39 1)⟩,⟨Z1109,(R Z5362 u127 127),Z1109,Z1109⟩,⟨(R u111 (R u71 Z2023 71) 111),Z5956,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨Z3385,(R Z6858 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z321 71),Z4997,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1312 u58 58),(R Z5479 u91 91),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u112 (R u111 Z2429 111) 112),(R Z6176 u80 80),(R u112 (R u111 Z2429 111) 112),(R u112 (R u111 Z2429 111) 112)⟩,⟨Z3649,(R Z7030 u104 104),Z3649,Z3649⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R (R (R Z5100 u20 20) u84 84) u91 91),(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨(R u64 Z1615 64),Z5599,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2735,(R Z6432 u104 104),Z2735,Z2735⟩,⟨Z3864,(R Z7201 u80 80),Z3864,Z3864⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5187 u20 20) u84 84) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1815,Z5741,Z1815,Z1815⟩,⟨(R u121 Z2959 121),(R Z6716 u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z4275,(R (R Z7463 u80 80) u104 104),Z4275,Z4275⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4727 u127 127),(R Z7832 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5393 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2125 121),Z6000,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3475,Z6890,Z3475,Z3475⟩⟩,⟨⟨(R u7 Z338 7),Z5045,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1394,(R Z5506 u91 91),Z1394,Z1394⟩,⟨(R Z2556 u117 117),Z6248,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3712,Z7060,Z3712,Z3712⟩⟩,⟨⟨Z615,(R (R (R Z5123 u20 20) u84 84) u117 117),Z615,Z615⟩,⟨(R u65 Z1694 65),Z5644,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2829,Z6502,Z2829,Z2829⟩,⟨Z4083,(R Z7246 u116 116),Z4083,Z4083⟩⟩,⟨⟨Z897,(R Z5234 u127 127),Z897,Z897⟩,⟨Z1848,Z5766,Z1848,Z1848⟩,⟨(R u57 Z3031 57),(R Z6743 u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R Z4362 u91 91),(R Z7544 u116 116),(R Z4362 u91 91),(R Z4362 u91 91)⟩⟩⟩,⟨⟨⟨Z194,(R (R (R Z4920 u20 20) u84 84) u127 127),Z194,Z194⟩,⟨Z1177,(R Z5425 u91 91),Z1177,Z1177⟩,⟨(R (R Z2212 u44 44) u47 47),Z6056,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3533,(R Z6912 u104 104),Z3533,Z3533⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5065 u20 20) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1446 u76 76) u84 84),Z5537,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2613,(R Z6312 u80 80),Z2613,Z2613⟩,⟨Z3776,Z7083,Z3776,Z3776⟩⟩,⟨⟨Z651,(R (R Z5142 u20 20) u84 84),Z651,Z651⟩,⟨Z1744,Z5670,Z1744,Z1744⟩,⟨Z2878,Z6568,Z2878,Z2878⟩,⟨(R (R (R Z4132 u20 20) u84 84) u91 91),(R Z7276 u116 116),(R (R (R Z4132 u20 20) u84 84) u91 91),(R (R (R Z4132 u20 20) u84 84) u91 91)⟩⟩,⟨⟨Z943,Z5283,Z943,Z943⟩,⟨Z1919,(R Z5795 u127 127),Z1919,Z1919⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R Z6779 u80 80),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩,⟨(R Z4456 u117 117),(R Z7621 u116 116),(R Z4456 u117 117),(R Z4456 u117 117)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33234 ok33234)
