import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s43806 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424567) (lf 6494001593950499291158) (lf 90117)) (node (lf 8486322024707295297670) (lf 128655746220096) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117111478853765) (lf 918836586081779770) (lf 117111478853765) (lf 117111478853765)) (node (lf 7181459523) (lf 1130534362850115672) (lf 7181459523) (lf 7181459523))) (node (node (lf 42334217805837) (lf 3162479) (lf 7305658340891777351716) (lf 42334217805837)) (node (lf 12819243183) (lf 918820090991149084) (lf 12819243183) (lf 12819243183)) (node (lf 129206375243971) (lf 9150593983432754987092) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407546245347) (lf 828753594659684360) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 10182981046450943836164) (lf 112159246352424) (lf 7674674293757002055728) (lf 10182981046450943836164)) (node (lf 65424633159703) (lf 954873077803057192) (lf 65424633159703) (lf 65424633159703)) (node (lf 6107603027) (lf 1130491476795719692) (lf 6107603027) (lf 6107603027)) (node (lf 2040053) (lf 6272568601973985820684) (lf 2040053) (lf 2040053))) (node (node (lf 10625756967207516209168) (lf 12482723880) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 69823350956087) (lf 837768494254080052) (lf 69823350956087) (lf 69823350956087)) (node (lf 119311441764553) (lf 1103490771363348516) (lf 119311441764553) (lf 119311441764553)) (node (lf 3260685) (lf 891797393312530452) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1204359) (lf 3195205) (lf 7674737329858134196246) (lf 1204359)) (node (lf 90068884478223274941366282) (lf 123158993305676) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 98530627489893313900199942) (lf 900825487046672448) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 195719848296484) (lf 84664140333064) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 385041) (lf 3187075) (lf 7674737337554715590692) (lf 385041)) (node (lf 62126769446953) (lf 7379562406379015110684) (lf 62126769446953) (lf 62126769446953)) (node (lf 114912724082829) (lf 1026938370301657174) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906676909) (lf 882802288551657480) (lf 15906676909) (lf 15906676909))) (node (node (lf 1269787) (lf 954863185621057590) (lf 7674737348549831868472) (lf 1269787)) (node (lf 135802505322663) (lf 1053962166686400552) (lf 135802505322663) (lf 135802505322663)) (node (lf 48933972254741) (lf 138000520839188) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781975) (lf 6789122472035066576908) (lf 16577781975) (lf 16577781975))) (node (node (lf 11476967587) (lf 116559775957036) (lf 11476967587) (lf 11476967587)) (node (lf 35738356228145) (lf 1026919679543509044) (lf 35738356228145) (lf 35738356228145)) (node (lf 190221619183642) (lf 1130500274902138922) (lf 190221619183642) (lf 190221619183642)) (node (lf 3227927) (lf 792723697592205332) (lf 3227927) (lf 3227927)))) (node (node (node (lf 2483134469) (lf 3178833) (lf 7969741122048971030554) (lf 2483134469)) (node (lf 26941055131661) (lf 125358687682646) (lf 26941055131661) (lf 26941055131661)) (node (lf 40136939708425) (lf 963880278936961096) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911075) (lf 738672804676943880) (lf 16040911075) (lf 16040911075))) (node (node (lf 2214731789) (lf 12214951990) (lf 7305739406784581795878) (lf 2214731789)) (node (lf 3959873587) (lf 864785690750451752) (lf 3959873587) (lf 3959873587)) (node (lf 8707854109071898132620) (lf 1117015861346893920) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 110621361578709332299202606) (lf 972881979022753800) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 981870491076804746) (lf 1053962168901124186) (lf 8781623065464292442182) (lf 981870491076804746)) (node (lf 66524816023605) (lf 810742498443296812) (lf 66524816023605) (lf 66524816023605)) (node (lf 12618104419557713788950) (lf 1130514567211335702) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8523735103) (lf 7231889365801174908940) (lf 8523735103) (lf 8523735103))) (node (node (lf 88255274378863047984037892) (lf 128654940913716) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4765294659) (lf 864791192469504054) (lf 4765294659) (lf 4765294659)) (node (lf 15101304989) (lf 1130534360165761072) (lf 15101304989) (lf 15101304989)) (node (lf 3195173) (lf 972868784883023892) (lf 3195173) (lf 3195173)))) (node (node (node (lf 40134926016521) (lf 3490139) (lf 7305676353091263610912) (lf 40134926016521)) (node (lf 1062946280693907596) (lf 126459138850916) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14027399365) (lf 8634031101774372962380) (lf 14027399365) (lf 14027399365)) (node (lf 9076870067985174806694) (lf 828750296124751880) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1204243) (lf 1138800) (lf 8781587019075087368230) (lf 1204243)) (node (lf 11363446580124630417428) (lf 864791188308672552) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 62128917192777) (lf 137999849668616) (lf 62128917192777) (lf 62128917192777)) (node (lf 1666396739890462770) (lf 675616911396077580) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 990879889489084556) (lf 94568469331996) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1414164371814629402) (lf 8486484153190006341676) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1777753) (lf 1130522264061280282) (lf 1777753) (lf 1777753)) (node (lf 3252619) (lf 7969885229540465754124) (lf 3252619) (lf 3252619))) (node (node (lf 30239724216359) (lf 109963645616186) (lf 30239724216359) (lf 30239724216359)) (node (lf 1613893) (lf 1035927978309894198) (lf 1613893) (lf 1613893)) (node (lf 15101305041) (lf 1130512371275055172) (lf 15101305041) (lf 15101305041)) (node (lf 3440941) (lf 891820483057057812) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 155659) (lf 3277113) (lf 7010528442413815775254) (lf 155659)) (node (lf 31339370061863) (lf 112163608428616) (lf 31339370061863) (lf 31339370061863)) (node (lf 125908377182341) (lf 981886980865081402) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789603) (lf 720652908340805640) (lf 15369789603) (lf 15369789603))) (node (node (lf 86321394720901) (lf 3342703) (lf 7969759141945038684196) (lf 86321394720901)) (node (lf 16040452267) (lf 85770363011100) (lf 16040452267) (lf 16040452267)) (node (lf 1053962173263995018) (lf 1035944470044786772) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 131407411962027) (lf 936839987327189000) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 47830836371475) (lf 126452897726504) (lf 7305793455477668479024) (lf 47830836371475)) (node (lf 93696104730989123407757334) (lf 109958679560232) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5839151171) (lf 1130500272888872972) (lf 5839151171) (lf 5839151171)) (node (lf 8523817079) (lf 6051225687487578062860) (lf 8523817079) (lf 8523817079))) (node (node (lf 123708011454609) (lf 14362001448) (lf 123708011454609) (lf 123708011454609)) (node (lf 69823216705567) (lf 864790092957876276) (lf 69823216705567) (lf 69823216705567)) (node (lf 136903762043081) (lf 1130496976098770982) (lf 136903762043081) (lf 136903762043081)) (node (lf 3211535) (lf 738678302235164692) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335435) (lf 3211591) (lf 6125039693076896153626) (lf 1335435)) (node (lf 129204361732267) (lf 136353133035596) (lf 129204361732267) (lf 129204361732267)) (node (lf 98531217821735768159698950) (lf 981890279399964736) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130307497681061) (lf 93461307097096) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 385055) (lf 1105931) (lf 6789167522324991524902) (lf 385055)) (node (lf 91882494649641645491191824) (lf 8043681221830785957916) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 121509793849485) (lf 1035947769519194202) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129856929895) (lf 972874282441244680) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 50029725442067) (lf 1053944576715079738) (lf 7969930289725995352120) (lf 50029725442067)) (node (lf 9076653869361651925158) (lf 1026943867054456872) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1531272257522401300) (lf 138002668584980) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1693419988264353848) (lf 7453205258689818394636) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 12013854883) (lf 126455380754476) (lf 12013854883) (lf 12013854883)) (node (lf 35737953509409) (lf 98964503134260) (lf 35737953509409) (lf 35737953509409)) (node (lf 121510733373595) (lf 1130512369530224682) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162395) (lf 909817289648668692) (lf 3162395) (lf 3162395)))) (node (node (node (lf 11074117765) (lf 3375445) (lf 7674728324857902694426) (lf 11074117765)) (node (lf 97318390292645) (lf 136353804124246) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933703852101) (lf 981894678385999944) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911047) (lf 828744798566531080) (lf 16040911047) (lf 16040911047))) (node (node (lf 3288473609) (lf 13422911560) (lf 8781478932684030279718) (lf 3288473609)) (node (lf 12148170915) (lf 1008900880973791272) (lf 12148170915) (lf 12148170915)) (node (lf 5436465223) (lf 126452293828710) (lf 5436465223) (lf 5436465223)) (node (lf 131407344877742) (lf 972885277557686280) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1286173) (lf 1035951068658057312) (lf 1286173) (lf 1286173)) (node (lf 11511308769138242404392) (lf 7379535393577343860780) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 14564384967) (lf 1130491477735243802) (lf 14564384967) (lf 14564384967)) (node (lf 1040449) (lf 7305703363693911605260) (lf 1040449) (lf 1040449))) (node (node (lf 99517413499013) (lf 109963377180726) (lf 99517413499013) (lf 99517413499013)) (node (lf 6644359235) (lf 8412634131997808754742) (lf 6644359235) (lf 6644359235)) (node (lf 8265136760400524181660) (lf 1130512370469748792) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3260711) (lf 972870983906312212) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9740205152082650513412) (lf 3391845) (lf 7969822190140798730272) (lf 9740205152082650513412)) (node (lf 3288719403) (lf 128658296356966) (lf 3288719403) (lf 3288719403)) (node (lf 1663051) (lf 8486529206778466173004) (lf 1663051) (lf 1663051)) (node (lf 16711983305) (lf 747687700647411720) (lf 16711983305) (lf 16711983305))) (node (node (lf 5570207763) (lf 1138814) (lf 7969786166841337839658) (lf 5570207763)) (node (lf 1098979476296319140) (lf 864793387331960872) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 101553901350691461164236816) (lf 138001460477960) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2007219) (lf 747674506507747340) (lf 2007219) (lf 2007219))) (node (node (lf 2214846487) (lf 109961632350236) (lf 2214846487) (lf 2214846487)) (node (lf 105015911211163) (lf 1008900882987483180) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332287348809) (lf 1130500274231050272) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326211) (lf 8781623033578455236620) (lf 3326211) (lf 3326211))) (node (node (lf 88858040197222780681601030) (lf 119859250413626) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 55530505183301) (lf 7379562422871689527354) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101206689) (lf 1130522266879852612) (lf 15101206689) (lf 15101206689)) (node (lf 3211569) (lf 936857579513495572) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548883) (lf 3162431) (lf 7969786155846221561878) (lf 548883)) (node (lf 26940786647049) (lf 125357748158536) (lf 26940786647049) (lf 26940786647049)) (node (lf 8412670170696942895236) (lf 1035930176393625658) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15772442819) (lf 792710503452475400) (lf 15772442819) (lf 15772442819))) (node (node (lf 112710479093893) (lf 3424627) (lf 7674638258362913259556) (lf 112710479093893)) (node (lf 8781505959783715651750) (lf 8412490002516081475612) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535388921925) (lf 1117009263874408532) (lf 44535388921925) (lf 44535388921925)) (node (lf 9224444023324234498218) (lf 828755793682972680) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 10256777044238822162438) (lf 9329049640) (lf 7969885249331675054128) (lf 10256777044238822162438)) (node (lf 105015777091735) (lf 1026932871938015272) (lf 105015777091735) (lf 105015777091735)) (node (lf 14295916739) (lf 1130512367516958732) (lf 14295916739) (lf 14295916739)) (node (lf 8523800663) (lf 7010456379322219577356) (lf 8523800663) (lf 8523800663))) (node (node (lf 123158188531856) (lf 15704342568) (lf 123158188531856) (lf 123158188531856)) (node (lf 106115691372719) (lf 8486421107193269551156) (lf 106115691372719) (lf 106115691372719)) (node (lf 136904298930377) (lf 1130507971215212582) (lf 136904298930377) (lf 136904298930377)) (node (lf 3326223) (lf 855771894291628052) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597603) (lf 3342663) (lf 7231844337501482516506) (lf 1597603)) (node (lf 129205167022243) (lf 125358553464916) (lf 129205167022243) (lf 129205167022243)) (node (lf 963880284776317062) (lf 1116998268758130752) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 130307497435301) (lf 107756703088648) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1187979) (lf 10470088732) (lf 7969759143044550311974) (lf 1187979)) (node (lf 864788446912544912) (lf 8633995046589074866204) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 114912724033677) (lf 119855224062042) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856897103) (lf 891813885987192840) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 85232590831888008332066826) (lf 1117004867103031372) (lf 7674737351848366751806) (lf 85232590831888008332066826)) (node (lf 9076653868811560468630) (lf 126451354222632) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098999269854716114) (lf 1130493676490096662) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1121531563521802424) (lf 6272640659568023879692) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 8338730055520019054755) (lf 100067638165556) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115691323553) (lf 8633913996089433210934) (lf 106115691323553) (lf 106115691323553)) (node (lf 120410684874907) (lf 1130534359763107882) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293467) (lf 765703198936973332) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1105927) (lf 3490133) (lf 8781587012478017601562) (lf 1105927)) (node (lf 130303739125925) (lf 14630649946) (lf 130303739125925) (lf 130303739125925)) (node (lf 12101460473106039095364) (lf 1035937873914544200) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15503777959) (lf 972859988789870600) (lf 15503777959) (lf 15503777959))) (node (node (lf 5436219409) (lf 14362402902) (lf 7969876236634862157862) (lf 5436219409)) (node (lf 12282388627) (lf 1116987273641295912) (lf 12282388627) (lf 12282388627)) (node (lf 7449731143) (lf 137998104625160) (lf 7449731143) (lf 7449731143)) (node (lf 131407344877742) (lf 972886377069330440) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 18143888187405) (lf 1117018061242564708) (lf 18143888187405) (lf 18143888187405)) (node (lf 136902151184567) (lf 8043645201829859950636) (lf 136902151184567) (lf 136902151184567)) (node (lf 119311441649815) (lf 1130500273828397082) (lf 119311441649815) (lf 119311441649815)) (node (lf 925793) (lf 7305739392490930634764) (lf 925793) (lf 925793))) (node (node (lf 810742502000967812) (lf 119858981978166) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14161584323) (lf 963870384271835190) (lf 14161584323) (lf 14161584323)) (node (lf 1835226) (lf 1130534360702631992) (lf 1835226) (lf 1835226)) (node (lf 3522857) (lf 882802288551657492) (lf 3522857) (lf 3522857)))) (node (node (node (lf 221195) (lf 3539301) (lf 7969876233336327274528) (lf 221195)) (node (lf 3154468903) (lf 15704391786) (lf 3154468903) (lf 3154468903)) (node (lf 58829174300739) (lf 1117004865827897420) (lf 58829174300739) (lf 58829174300739)) (node (lf 16644882632) (lf 882795691481792520) (lf 16644882632) (lf 16644882632))) (node (node (lf 10403111059) (lf 1053928081825431559) (lf 8781505956480817807402) (lf 10403111059)) (node (lf 1499191) (lf 102262098051112) (lf 1499191) (lf 1499191)) (node (lf 123709085524113) (lf 138002265882632) (lf 123709085524113) (lf 123709085524113)) (node (lf 2023603) (lf 855760899175251980) (lf 2023603) (lf 2023603))) (node (node (lf 4228112407) (lf 125354795368476) (lf 4228112407) (lf 4228112407)) (node (lf 1126004372998013082) (lf 1053936878321745964) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 66526963769429) (lf 1130514567882424352) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211529) (lf 936831191234035732) (lf 3211529) (lf 3211529))) (node (node (lf 88859811120685952352403462) (lf 12483280954) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926090784102505085681668) (lf 864793390553235514) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709622460577) (lf 1130517868967493702) (lf 123709622460577) (lf 123709622460577)) (node (lf 3326257) (lf 972891874627551252) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 7305793441184017317910) (lf 1138821)) (node (lf 10920724719606218129416) (lf 136352864600136) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 47833655337027) (lf 102263038017594) (lf 47833655337027) (lf 47833655337027)) (node (lf 195719848542276) (lf 936825693675814920) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 7527046280383705464964) (lf 3252619) (lf 7674674287159932289060) (lf 7527046280383705464964)) (node (lf 62125695672361) (lf 7379535384781250838556) (lf 62125695672361) (lf 62125695672361)) (node (lf 1495239061920104516) (lf 9150566962934502342742) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 15906726117) (lf 936842186350477320) (lf 15906726117) (lf 15906726117))) (node (node (lf 100065692762246) (lf 918833289358835764) (lf 8781623053369664536624) (lf 100065692762246)) (node (lf 105015642841255) (lf 1008923970718318632) (lf 105015642841255) (lf 105015642841255)) (node (lf 14430134419) (lf 137998775795732) (lf 14430134419) (lf 14430134419)) (node (lf 7986667575) (lf 7969687071156861091852) (lf 7986667575) (lf 7986667575))) (node (node (lf 2886000675) (lf 98967589650476) (lf 2886000675) (lf 2886000675)) (node (lf 105565935583406) (lf 981883682330198068) (lf 105565935583406) (lf 105565935583406)) (node (lf 1117015867454570696) (lf 1130514568285077542) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3277077) (lf 936836688792256532) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1409359877) (lf 3244363) (lf 7305649328194964455450) (lf 1409359877)) (node (lf 8633913990596238000266) (lf 136353669906516) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1035945575395639430) (lf 9150503904843137646664) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 61029808136231) (lf 118753161543688) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433735) (lf 1138728) (lf 7969786164642314584102) (lf 1433735)) (node (lf 105564995944592) (lf 1053928082228723740) (lf 105564995944592) (lf 105564995944592)) (node (lf 130305886822541) (lf 1035951068054077536) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826438324303) (lf 1071957873766367240) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 120407060603027) (lf 116557293273172) (lf 7969885260326791331908) (lf 120407060603027)) (node (lf 66524279136309) (lf 8456634408) (lf 66524279136309) (lf 66524279136309)) (node (lf 1761367) (lf 1130504671606538262) (lf 1761367) (lf 1761367)) (node (lf 2056429) (lf 7969741114352389636108) (lf 2056429) (lf 2056429))) (node (node (lf 55528357437477) (lf 117659824472116) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115624206496) (lf 7379562420672666271798) (lf 106115624206496) (lf 106115624206496)) (node (lf 14832853197) (lf 1130512369932877872) (lf 14832853197) (lf 14832853197)) (node (lf 3244321) (lf 882796790993436692) (lf 3244321) (lf 3244321)))) (node (node (node (lf 581639) (lf 3277145) (lf 6789149504627947126816) (lf 581639)) (node (lf 130304007577741) (lf 128657893703776) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311039013063) (lf 1117002666804641864) (lf 119311039013063) (lf 119311039013063)) (node (lf 135805726941383) (lf 882790193923571720) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 11879587985) (lf 15436144742) (lf 7969885243834116915238) (lf 11879587985)) (node (lf 1482805) (lf 1008905279020367912) (lf 1482805) (lf 1482805)) (node (lf 62127843434569) (lf 137998775795720) (lf 62127843434569) (lf 62127843434569)) (node (lf 974899) (lf 1071967769371164680) (lf 974899) (lf 974899))) (node (node (lf 121506572230797) (lf 128652189614186) (lf 121506572230797) (lf 121506572230797)) (node (lf 136352328261814) (lf 8486457131592242069548) (lf 136352328261814) (lf 136352328261814)) (node (lf 16577650887) (lf 1103490770692259866) (lf 16577650887) (lf 16577650887)) (node (lf 3187075) (lf 7305793435686459179020) (lf 3187075) (lf 3187075))) (node (node (lf 8412526040113556504708) (lf 128655075131446) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15235342531) (lf 1008906379606097974) (lf 15235342531) (lf 15235342531)) (node (lf 53332287299617) (lf 1130517868430622782) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260715) (lf 882806686598234132) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1269899) (lf 3457383) (lf 7969930276531855818784) (lf 1269899)) (node (lf 7449468967) (lf 1032304) (lf 7449468967) (lf 7449468967)) (node (lf 99740291179273090748661770) (lf 963886876006727764) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 58830516477995) (lf 972867685371379720) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 14161240211) (lf 100059182333963) (lf 8781587021274110623786) (lf 14161240211)) (node (lf 34638307680295) (lf 981890277923356712) (lf 34638307680295) (lf 34638307680295)) (node (lf 123159329734800) (lf 138004682096648) (lf 123159329734800) (lf 123159329734800)) (node (lf 1859795) (lf 936825693675880460) (lf 1859795) (lf 1859795))) (node (node (lf 10625612834976808796176) (lf 136349911810076) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 35738356244535) (lf 94566456623148) (lf 35738356244535) (lf 35738356244535)) (node (lf 12691900403601495457864) (lf 1130496975964553252) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3326217) (lf 792718200033984532) (lf 3326217) (lf 3326217))) (node (node (lf 819750800901554310) (lf 119859653066816) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 117111747289283) (lf 8486403096093294919738) (lf 117111747289283) (lf 117111747289283)) (node (lf 7181475939) (lf 1130517869235929162) (lf 7181475939) (lf 7181475939)) (node (lf 3506485) (lf 7305631311597431685142) (lf 3506485) (lf 3506485)))))) (node (node (node (node (node (lf 155653) (lf 3473719) (lf 6789149499130388987926) (lf 155653)) (node (lf 26940786663461) (lf 12885819456) (lf 26940786663461) (lf 26940786663461)) (node (lf 125908377247941) (lf 954865384040333370) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504023779) (lf 76967156219912) (lf 15504023779) (lf 15504023779))) (node (node (lf 80999653353768227677749252) (lf 3244399) (lf 7674593222366639472676) (lf 80999653353768227677749252)) (node (lf 16040468655) (lf 1008892084880736284) (lf 16040468655) (lf 16040468655)) (node (lf 1053962173263995074) (lf 1008922873220038740) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 131407546245323) (lf 882796790993436680) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 10182981059645083369476) (lf 123154362794024) (lf 7969822198936891752496) (lf 10182981059645083369476)) (node (lf 93694038668630720082395158) (lf 981894675969933352) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5704933443) (lf 1130493675819008012) (lf 5704933443) (lf 5704933443)) (node (lf 2007269) (lf 7231799293808627335180) (lf 2007269) (lf 2007269))) (node (node (lf 106113677893777) (lf 12885426216) (lf 106113677893777) (lf 106113677893777)) (node (lf 34638576148527) (lf 837768495193604148) (lf 34638576148527) (lf 34638576148527)) (node (lf 136903762043093) (lf 1130512369127571492) (lf 136903762043093) (lf 136903762043093)) (node (lf 3293453) (lf 909811792090447892) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335431) (lf 3227973) (lf 7969885235038023893014) (lf 1335431)) (node (lf 90068884532267570048622602) (lf 125358016593996) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 98531217785703672605851654) (lf 954868681635692608) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676963) (lf 87963077869576) (lf 15906676963) (lf 15906676963))) (node (node (lf 647185) (lf 3219847) (lf 7969885242734605287460) (lf 647185)) (node (lf 62125695639569) (lf 8043645193033766928412) (lf 62125695639569) (lf 62125695639569)) (node (lf 121509793849541) (lf 1026938371241181270) (lf 121509793849541) (lf 121509793849541)) (node (lf 15906480301) (lf 891809487940616200) (lf 15906480301) (lf 15906480301))) (node (node (lf 32437673631771) (lf 864793387331960839) (lf 7969885253729721565240) (lf 32437673631771)) (node (lf 135802505322647) (lf 119854284357672) (lf 135802505322647) (lf 135802505322647)) (node (lf 1531272257522516036) (lf 138001460477972) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16577781943) (lf 7010483400919983849484) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013838499) (lf 117659287601196) (lf 12013838499) (lf 12013838499)) (node (lf 35738356228129) (lf 1053941276368257076) (lf 35738356228129) (lf 35738356228129)) (node (lf 1558295504352788506) (lf 1130504672948715562) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3277079) (lf 828752495148040212) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630618117) (lf 3211601) (lf 6789167515727921758234) (lf 4630618117)) (node (lf 24741897609229) (lf 126458199326806) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933703852103) (lf 9150548940839411433544) (lf 48933703852103) (lf 48933703852103)) (node (lf 15504007367) (lf 747680004065902600) (lf 15504007367) (lf 15504007367))) (node (node (lf 3288473613) (lf 12483387450) (lf 7453313359374526644262) (lf 3288473613)) (node (lf 3959840803) (lf 900814488306286632) (lf 3959840803) (lf 3959840803)) (node (lf 8707854107422429315212) (lf 1053967664647323748) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110621361574202983892762670) (lf 891820483057057800) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 981886983818403978) (lf 119856096477274) (lf 8781623070961850581072) (lf 981886983818403978)) (node (lf 66524279119913) (lf 810742499382820908) (lf 66524279119913) (lf 66524279119913)) (node (lf 14564384979) (lf 1130517865746268182) (lf 14564384979) (lf 14564384979)) (node (lf 1040505) (lf 7305676342096147333132) (lf 1040505) (lf 1040505))) (node (node (lf 99517413499043) (lf 12080513076) (lf 99517413499043) (lf 99517413499043)) (node (lf 5033730115) (lf 900819988549009462) (lf 5033730115) (lf 5033730115)) (node (lf 14832804045) (lf 1130507972423172152) (lf 14832804045) (lf 14832804045)) (node (lf 3162407) (lf 1071947978161569812) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9740061023700435124228) (lf 3318163) (lf 7305703374689027883040) (lf 9740061023700435124228)) (node (lf 1062944631225090188) (lf 128658162139236) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14564270277) (lf 954875278705459276) (lf 14564270277) (lf 14564270277)) (node (lf 16711999717) (lf 882793492458504200) (lf 16711999717) (lf 16711999717))) (node (node (lf 1543675923) (lf 16644104312) (lf 8781623047872106397734) (lf 1543675923)) (node (lf 1387137825643986964) (lf 1026920777309929512) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 101553310987325458780586000) (lf 138000118136840) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056437) (lf 693631310173995020) (lf 2056437) (lf 2056437))) (node (node (lf 120956816408716) (lf 98966515908636) (lf 120956816408716) (lf 120956816408716)) (node (lf 1414162721943142426) (lf 8634058105779951190060) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332287348821) (lf 1130534358689366042) (lf 53332287348821) (lf 53332287348821)) (node (lf 3285391) (lf 8781541968785162420236) (lf 3285391) (lf 3285391))) (node (node (lf 56628540153895) (lf 112162668904506) (lf 56628540153895) (lf 56628540153895)) (node (lf 42336097181763) (lf 1053942376819408950) (lf 42336097181763) (lf 42336097181763)) (node (lf 15101304993) (lf 1130514570298343492) (lf 15101304993) (lf 15101304993)) (node (lf 3457325) (lf 909834881834975252) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 286731) (lf 3359035) (lf 7453250300183650320406) (lf 286731)) (node (lf 26940786663433) (lf 116561655005256) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412670172896167502018) (lf 981886981804605498) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15772475619) (lf 738667307118723080) (lf 15772475619) (lf 15772475619))) (node (node (lf 95118293082253) (lf 3482023) (lf 6789194542823244169252) (lf 95118293082253)) (node (lf 12819226791) (lf 6641602571436743295004) (lf 12819226791) (lf 12819226791)) (node (lf 8634058123378647646346) (lf 1035944470984310868) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131407411765419) (lf 972868784883023880) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 47832447049751) (lf 126450682626059) (lf 7674728336952530599984) (lf 47832447049751)) (node (lf 101717107957927) (lf 1117002666804314152) (lf 101717107957927) (lf 101717107957927)) (node (lf 5839151123) (lf 1130504670935449612) (lf 5839151123) (lf 5839151123)) (node (lf 8121147479) (lf 6125012663782550487052) (lf 8121147479) (lf 8121147479))) (node (node (lf 105563922071696) (lf 15033172008) (lf 105563922071696) (lf 105563922071696)) (node (lf 96111964126363120197550110) (lf 8043681235024925491252) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123709622493385) (lf 1130500274633703462) (lf 123709622493385) (lf 123709622493385)) (node (lf 3244303) (lf 747685501624123412) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597579) (lf 3227975) (lf 6272613645666841002010) (lf 1597579)) (node (lf 129205167038635) (lf 117661971955796) (lf 129205167038635) (lf 129205167038635)) (node (lf 118210990497987) (lf 981890280339488832) (lf 118210990497987) (lf 118210990497987)) (node (lf 15906676933) (lf 96760244633608) (lf 15906676933) (lf 15906676933))) (node (node (lf 647199) (lf 9060024331) (lf 7010528451209908797478) (lf 647199)) (node (lf 91882494649641645491159056) (lf 8633977032190565351452) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 130305886871693) (lf 1053962167089184858) (lf 130305886871693) (lf 130305886871693)) (node (lf 69826572574827) (lf 1071953475719790600) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 50031738724379) (lf 900825483422728203) (lf 7305793463174249873470) (lf 50031738724379)) (node (lf 9076653869361651925142) (lf 123153758814248) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311307530437) (lf 138004682096660) (lf 119311307530437) (lf 119311307530437)) (node (lf 16712130777) (lf 7969714092754625363980) (lf 16712130777) (lf 16712130777))) (node (node (lf 15235080355) (lf 128654404042796) (lf 15235080355) (lf 15235080355)) (node (lf 4362477601) (lf 7379535399074901999670) (lf 4362477601) (lf 4362477601)) (node (lf 14698569931) (lf 1130514568553513002) (lf 14698569931) (lf 14698569931)) (node (lf 3195163) (lf 936838887815544852) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13221601413) (lf 3391829) (lf 7969876230037792391194) (lf 13221601413)) (node (lf 97318390292621) (lf 14362329174) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535120437257) (lf 8634085142770878251080) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911015) (lf 882787994900283400) (lf 16040911015) (lf 16040911015))) (node (node (lf 5435957257) (lf 13691314252) (lf 7305766428382346068006) (lf 5435957257)) (node (lf 12148170899) (lf 1035922479140667432) (lf 12148170899) (lf 12148170899)) (node (lf 7449747535) (lf 1117021358502314090) (lf 7449747535) (lf 7449747535)) (node (lf 131407344877742) (lf 1071964470836232200) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 18143888236565) (lf 123154362925152) (lf 18143888236565) (lf 18143888236565)) (node (lf 11511308769138242388008) (lf 8633913990591875072044) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 16577667287) (lf 1130493676758532122) (lf 16577667287) (lf 16577667287)) (node (lf 991345) (lf 7674638245168773726220) (lf 991345) (lf 991345))) (node (node (lf 125906229502117) (lf 112162400469046) (lf 125906229502117) (lf 125906229502117)) (node (lf 97322144410151951708749891) (lf 918834387998048310) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15101288663) (lf 1130514569493037112) (lf 15101288663) (lf 15101288663)) (node (lf 3309863) (lf 1071950177184858132) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9740205152083120300038) (lf 3424613) (lf 7305766425083811184672) (lf 9740205152083120300038)) (node (lf 3288719399) (lf 15435956326) (lf 3288719399) (lf 3288719399)) (node (lf 58829174317131) (lf 8634103159368411021388) (lf 58829174317131) (lf 58829174317131)) (node (lf 136354878750920) (lf 765702099425329160) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 1812127763) (lf 810733704162213916) (lf 7010591503803715354666) (lf 1812127763)) (node (lf 134152768102578) (lf 981886979388424232) (lf 134152768102578) (lf 134152768102578)) (node (lf 123709085556937) (lf 138001863180296) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056439) (lf 765688905285664780) (lf 2056439) (lf 2056439))) (node (node (lf 4228128799) (lf 116558702215196) (lf 4228128799) (lf 4228128799)) (node (lf 102816351084699) (lf 8634112148975479734316) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526963769431) (lf 1130507970812559392) (lf 66526963769431) (lf 66526963769431)) (node (lf 3350935) (lf 693636807732150292) (lf 3350935) (lf 3350935))) (node (node (lf 88859811084653856798556166) (lf 126456320278586) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 55531042054213) (lf 7527136375461634375738) (lf 55531042054213) (lf 55531042054213)) (node (lf 123709890961617) (lf 1130534361507938372) (lf 123709890961617) (lf 123709890961617)) (node (lf 3244337) (lf 972886377069330452) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 548899) (lf 3244351) (lf 7305739397988488773654) (lf 548899)) (node (lf 31338833158153) (lf 126457259802696) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412670172895966150788) (lf 1035930177333149754) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15772442787) (lf 882782497342062600) (lf 15772442787) (lf 15772442787))) (node (node (lf 112711552966797) (lf 3473779) (lf 7969786163542802956324) (lf 112711552966797)) (node (lf 1450033) (lf 8412526031313100505116) (lf 1450033) (lf 1450033)) (node (lf 44535388921869) (lf 116556689178708) (lf 44535388921869) (lf 44535388921869)) (node (lf 9224444023324234301610) (lf 882798990016725000) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10256777044239291965446) (lf 9329164328) (lf 7969903263730184568880) (lf 10256777044239291965446)) (node (lf 101717107859607) (lf 1026937269984591912) (lf 101717107859607) (lf 101717107859607)) (node (lf 14295916691) (lf 1130514566540247052) (lf 14295916691) (lf 14295916691)) (node (lf 8523800631) (lf 7231817308207136849932) (lf 8523800631) (lf 8523800631))) (node (node (lf 1335331) (lf 917544) (lf 1335331) (lf 1335331)) (node (lf 105015911309487) (lf 954862084565925940) (lf 105015911309487) (lf 105015911309487)) (node (lf 9150593986187843240136) (lf 1130511269750145062) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3178773) (lf 882793492458504212) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7158066364012550996100) (lf 3408201) (lf 7305631313796454940698) (lf 7158066364012550996100)) (node (lf 6862972516324592599178) (lf 126458065109076) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1035937878814244998) (lf 105561572900928) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9003074083391570215076) (lf 108856348934152) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1187975) (lf 10470121500) (lf 6789194543922755797030) (lf 1187975)) (node (lf 105564995961004) (lf 8412724189696705167388) (lf 105564995961004) (lf 105564995961004)) (node (lf 121510062301325) (lf 1117012562812010586) (lf 121510062301325) (lf 121510062301325)) (node (lf 69826572574767) (lf 909828284765110280) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 85232590957989897477251082) (lf 963886877550231636) (lf 7969885257028256448574) (lf 85232590957989897477251082)) (node (lf 1515577) (lf 126452293746728) (lf 1515577) (lf 1515577)) (node (lf 1098997070630109380) (lf 1130494776001740822) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2056427) (lf 6789149493632830849036) (lf 2056427) (lf 2056427))) (node (node (lf 1351717) (lf 105565196386356) (lf 1351717) (lf 1351717)) (node (lf 106115288670369) (lf 837769593765707830) (lf 106115288670369) (lf 106115288670369)) (node (lf 9224362949183415074970) (lf 1130504673351368752) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3490077) (lf 792724797103849492) (lf 3490077) (lf 3490077)))) (node (node (node (lf 73735) (lf 3539285) (lf 7305649331493499338784) (lf 73735)) (node (lf 130303739125901) (lf 136354072559706) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912455614661) (lf 1053952271484534856) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407143526599) (lf 1071939182068416520) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10805715085) (lf 14630838362) (lf 8781532975879558823974) (lf 10805715085)) (node (lf 12550824099) (lf 94566456066088) (lf 12550824099) (lf 12550824099)) (node (lf 1712209) (lf 16441835528) (lf 1712209) (lf 1712209)) (node (lf 7584210993) (lf 1071965570347876360) (lf 7584210993) (lf 7584210993))) (node (node (lf 1279038238836817932) (lf 126451354222603) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 136902151184565) (lf 8633941012189639344172) (lf 136902151184565) (lf 136902151184565)) (node (lf 135804250415255) (lf 1130504671874973722) (lf 135804250415255) (lf 135804250415255)) (node (lf 925761) (lf 7674674273965792755724) (lf 925761) (lf 925761))) (node (node (lf 1026919682631049378) (lf 123157516910646) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 15235326147) (lf 8634058111277509328950) (lf 15235326147) (lf 15235326147)) (node (lf 1835222) (lf 1130511271360757822) (lf 1835222) (lf 1835222)) (node (lf 3162411) (lf 909823886718533652) (lf 3162411) (lf 3162411)))) (node (node (node (lf 352267) (lf 3359079) (lf 7453376406470775062560) (lf 352267)) (node (lf 4228243499) (lf 136355146301546) (lf 4228243499) (lf 4228243499)) (node (lf 58829979639883) (lf 112158642667596) (lf 58829979639883) (lf 58829979639883)) (node (lf 16644866248) (lf 891802890870751240) (lf 16644866248) (lf 16644866248))) (node (node (lf 12013723795) (lf 1053928084040663068) (lf 7674728333653995716650) (lf 12013723795)) (node (lf 34638441930791) (lf 102263037575208) (lf 34638441930791) (lf 34638441930791)) (node (lf 123159329734856) (lf 138002668584968) (lf 123159329734856) (lf 123159329734856)) (node (lf 2056419) (lf 882782497342128140) (lf 2056419) (lf 2056419))) (node (node (lf 1318945) (lf 126454307012636) (lf 1318945) (lf 1318945)) (node (lf 1126002723126591642) (lf 9150638997438796218412) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 66526426865737) (lf 1130517866417356832) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227913) (lf 738675003700232212) (lf 3227913) (lf 3227913))) (node (node (lf 127005338427555) (lf 109964048269376) (lf 127005338427555) (lf 127005338427555)) (node (lf 97926681079912863791333380) (lf 9150449853951027707962) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1013430876934635680) (lf 1103500669249847366) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3375413) (lf 5903651740395191353366) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 7674728322658879438870) (lf 1204357)) (node (lf 1400875) (lf 13422805064) (lf 1400875) (lf 1400875)) (node (lf 47834058006599) (lf 1116994970625966138) (lf 47834058006599) (lf 47834058006599)) (node (lf 195719848542244) (lf 972854491231649800) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 7527046286980976582794) (lf 3375481) (lf 7305766427282834440228) (lf 7527046286980976582794)) (node (lf 62126769446957) (lf 8633913981795782049820) (lf 62126769446957) (lf 62126769446957)) (node (lf 114912724082885) (lf 981902374967394390) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726093) (lf 972870983906312200) (lf 15906726093) (lf 15906726093))) (node (node (lf 117657878806662) (lf 981883684142137396) (lf 7305793459875714990136) (lf 117657878806662)) (node (lf 105015642841239) (lf 117655261069352) (lf 105015642841239) (lf 105015642841239)) (node (lf 14698569923) (lf 137999044263956) (lf 14698569923) (lf 14698569923)) (node (lf 16712130791) (lf 6051252709085342334988) (lf 16712130791) (lf 16712130791))) (node (node (lf 3422871587) (lf 100067101294636) (lf 3422871587) (lf 3422871587)) (node (lf 105565935550638) (lf 8412724202890844700724) (lf 105565935550638) (lf 105565935550638)) (node (lf 1117015867454554312) (lf 1130517866820010022) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3326229) (lf 972865486348091412) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2483101701) (lf 3293515) (lf 7969732114849716273178) (lf 2483101701)) (node (lf 8633913991695749628042) (lf 14228111444) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1646665) (lf 8265096218100487585864) (lf 1646665) (lf 1646665)) (node (lf 13208400242012121219142) (lf 130849265844232) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 95667176423558) (lf 11543863340) (lf 8781442903887011250214) (lf 95667176423558)) (node (lf 1466419) (lf 1053928083168247836) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898132676) (lf 1053965466563592288) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826438291535) (lf 882809985133166600) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 120409073885339) (lf 1117010364392734806) (lf 7969930296323065118788) (lf 120409073885339)) (node (lf 35737953558569) (lf 6715425585324827770924) (lf 35737953558569) (lf 35737953558569)) (node (lf 48934106488855) (lf 1130507970141470742) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056413) (lf 8781397853597086302220) (lf 2056413) (lf 2056413))) (node (node (lf 55528894308389) (lf 123157382692916) (lf 55528894308389) (lf 55528894308389)) (node (lf 869299194036617376) (lf 8043645207327418089526) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 14832853149) (lf 1130514568956166192) (lf 14832853149) (lf 14832853149)) (node (lf 3277089) (lf 891803990382395412) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1237127) (lf 3342681) (lf 7305658338692754096160) (lf 1237127)) (node (lf 130303739076749) (lf 15033303136) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027399367) (lf 109959619412040) (lf 14027399367) (lf 14027399367)) (node (lf 135805726941351) (lf 891797393312530440) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 14027071633) (lf 15704580202) (lf 8781541983078813581350) (lf 14027071633)) (node (lf 31339638464533) (lf 98963563118632) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750395977) (lf 137999044263944) (lf 53331750395977) (lf 53331750395977)) (node (lf 811091) (lf 972891874627551240) (lf 811091) (lf 811091))) (node (node (lf 121506840682637) (lf 136348770959472) (lf 121506840682637) (lf 121506840682637)) (node (lf 1531963) (lf 954857686519414828) (lf 1531963) (lf 1531963)) (node (lf 14430036119) (lf 1130512368456482842) (lf 14430036119) (lf 14430036119)) (node (lf 3195139) (lf 7674728317161321299980) (lf 3195139) (lf 3195139))) (node (node (lf 1026919682631049348) (lf 12214730806) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 14161633475) (lf 1026920778115612726) (lf 14161633475) (lf 14161633475)) (node (lf 6510288929) (lf 1130522266477199422) (lf 6510288929) (lf 6510288929)) (node (lf 3309867) (lf 891813885987192852) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1400971) (lf 3539303) (lf 8781587015776552484896) (lf 1400971)) (node (lf 7449600047) (lf 16644030584) (lf 7449600047) (lf 7449600047)) (node (lf 99740291233317385855918090) (lf 9150548947436481200212) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1630363545429098570) (lf 1071946878649925640) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 945853788618670227) (lf 102263909990440) (lf 8781623050071129653290) (lf 945853788618670227)) (node (lf 30239992635415) (lf 1026926274868150312) (lf 30239992635415) (lf 30239992635415)) (node (lf 123159329702032) (lf 134699569807372) (lf 123159329702032) (lf 123159329702032)) (node (lf 1859763) (lf 972854491231715340) (lf 1859763) (lf 1859763))) (node (node (lf 10625756950164884652048) (lf 10470015004) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 35738356244511) (lf 1116987274044571692) (lf 35738356244511) (lf 35738356244511)) (node (lf 12691900407449987498056) (lf 1130500274499485732) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3178765) (lf 828746997589819412) (lf 3178765) (lf 3178765))) (node (node (lf 1035923583015338118) (lf 123158187999296) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 125907840311491) (lf 8633977048683239768122) (lf 125907840311491) (lf 125907840311491)) (node (lf 7181492323) (lf 1130522267282505802) (lf 7181492323) (lf 7181492323)) (node (lf 3522869) (lf 6125057705276382412822) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 286725) (lf 3522871) (lf 7231871356900223533078) (lf 286725)) (node (lf 31338833174565) (lf 136352327729216) (lf 31338833174565) (lf 31338833174565)) (node (lf 117111747289221) (lf 8486484160886587736122) (lf 117111747289221) (lf 117111747289221)) (node (lf 15772459235) (lf 675616911396012040) (lf 15772459235) (lf 15772459235))) (node (node (lf 81000833945388945089052676) (lf 3285391) (lf 7969741127546529169444) (lf 81000833945388945089052676)) (node (lf 11745452199) (lf 1026906483658653724) (lf 11745452199) (lf 11745452199)) (node (lf 981896882577490058) (lf 1026937271729553492) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 130307900334283) (lf 891803990382395400) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 1237015) (lf 123154631229480) (lf 8781478938181588418608) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 1026930672914726952) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5704933395) (lf 1130494775330652172) (lf 5704933395) (lf 5704933395)) (node (lf 2007253) (lf 7305586270103599759372) (lf 2007253) (lf 2007253))) (node (node (lf 123705863938193) (lf 13422362664) (lf 123705863938193) (lf 123705863938193)) (node (lf 34638576148511) (lf 8633941016587685855284) (lf 34638576148511) (lf 34638576148511)) (node (lf 123709622509769) (lf 1130514568150859812) (lf 123709622509769) (lf 123709622509769)) (node (lf 3326221) (lf 936833390257324052) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597575) (lf 3342661) (lf 7969930271034297679894) (lf 1597575)) (node (lf 90068884532267569981440010) (lf 126457528238156) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 98531217821732469624815622) (lf 954868682575216704) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15369789637) (lf 90162369560584) (lf 15369789637) (lf 15369789637))) (node (node (lf 253963) (lf 3416479) (lf 7969930278730879074340) (lf 253963)) (node (lf 91880723694654925561987088) (lf 8633941003393546321948) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 130305886871749) (lf 8634112174264247173210) (lf 130305886871749) (lf 130305886871749)) (node (lf 1067481769849749676) (lf 909823886718533640) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 50029859676187) (lf 981886982408585274) (lf 7674755362948341383224) (lf 50029859676187)) (node (lf 135801968320663) (lf 1117012562409111592) (lf 135801968320663) (lf 135801968320663)) (node (lf 1531272257522515988) (lf 134703328296980) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16577650871) (lf 7231844329804901122060) (lf 16577650871) (lf 16577650871))) (node (node (lf 15235063971) (lf 119858310889516) (lf 15235063971) (lf 15235063971)) (node (lf 35738356162593) (lf 9150639001836842729524) (lf 35738356162593) (lf 35738356162593)) (node (lf 14832853195) (lf 1130507971483648042) (lf 14832853195) (lf 14832853195)) (node (lf 3293463) (lf 855774093314916372) (lf 3293463) (lf 3293463)))) (node (node (node (lf 2483200005) (lf 3244369) (lf 7674674281662374150170) (lf 2483200005)) (node (lf 26941055082509) (lf 128657222615126) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535120453641) (lf 963880279876485192) (lf 44535120453641) (lf 44535120453641)) (node (lf 15504007335) (lf 765694402843820040) (lf 15504007335) (lf 15504007335))) (node (node (lf 5435957261) (lf 12886040640) (lf 7674674288259443916838) (lf 5435957261)) (node (lf 12282405043) (lf 954857684640038952) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898083468) (lf 125352782200932) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 131407411994799) (lf 909834881834975240) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 8043618171440365453450) (lf 1117012563684425818) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 66524816023593) (lf 8412535047308448284716) (lf 66524816023593) (lf 66524816023593)) (node (lf 119311441748167) (lf 1130522263792844822) (lf 119311441748167) (lf 119311441748167)) (node (lf 1040497) (lf 7674611223571009454092) (lf 1040497) (lf 1040497))) (node (node (lf 125905692565667) (lf 136351522422836) (lf 125905692565667) (lf 125905692565667)) (node (lf 5033746499) (lf 9150485880549023481910) (lf 5033746499) (lf 5033746499)) (node (lf 14832803997) (lf 1103489673193881656) (lf 14832803997) (lf 14832803997)) (node (lf 3211559) (lf 792726996127137812) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9740205138888510980100) (lf 3514795) (lf 7305739403486046912544) (lf 9740205138888510980100)) (node (lf 1062946280693858444) (lf 15301738596) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14564335817) (lf 8412679180088710447180) (lf 14564335817) (lf 14564335817)) (node (lf 15504023753) (lf 891800691847462920) (lf 15504023753) (lf 15504023753))) (node (node (lf 1812111379) (lf 16644137080) (lf 6789194546121779052586) (lf 1812111379)) (node (lf 1387139475112755220) (lf 1053942375476805672) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 101553901283135817486237712) (lf 138000520839176) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007267) (lf 720652908340871180) (lf 2007267) (lf 2007267))) (node (node (lf 120957017759884) (lf 100066027552796) (lf 120957017759884) (lf 120957017759884)) (node (lf 105015911276715) (lf 9150566939844758159404) (lf 105015911276715) (lf 105015911276715)) (node (lf 48934106603593) (lf 1130494776672829472) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293443) (lf 8781559983183671934988) (lf 3293443) (lf 3293443))) (node (node (lf 30239724199971) (lf 116560715481146) (lf 30239724199971) (lf 30239724199971)) (node (lf 46734143692867) (lf 100064014762038) (lf 46734143692867) (lf 46734143692867)) (node (lf 15101272273) (lf 1130517868833275972) (lf 15101272273) (lf 15101272273)) (node (lf 3522861) (lf 936856480001851412) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 548875) (lf 3391803) (lf 7969759134248457289750) (lf 548875)) (node (lf 31338833174537) (lf 117661166649416) (lf 31338833174537) (lf 31338833174537)) (node (lf 7822338331541218279556) (lf 1008908579568877626) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15504007363) (lf 747674506507681800) (lf 15504007363) (lf 15504007363))) (node (node (lf 112710479126669) (lf 3359091) (lf 7231916400593078714404) (lf 112710479126669)) (node (lf 16040452263) (lf 6862963500321660567580) (lf 16040452263) (lf 16040452263)) (node (lf 1053962173196812426) (lf 1053958868554301524) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 129207851638955) (lf 1071947978161569800) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10256632915856606773254) (lf 126453166161960) (lf 7969876242132420296752) (lf 10256632915856606773254)) (node (lf 101717107957911) (lf 109959619084328) (lf 101717107957911) (lf 101717107957911)) (node (lf 14430150867) (lf 1130507969470382092) (lf 14430150867) (lf 14430150867)) (node (lf 8121147447) (lf 6272586616372495335436) (lf 8121147447) (lf 8121147447))) (node (node (lf 123156108116112) (lf 15301640232) (lf 123156108116112) (lf 123156108116112)) (node (lf 106115691405495) (lf 9150485879449511854132) (lf 106115691405495) (lf 106115691405495)) (node (lf 136904298930389) (lf 1103483074916057126) (lf 136904298930389) (lf 136904298930389)) (node (lf 3260687) (lf 765699900402040852) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335443) (lf 3260743) (lf 6789122479731647971354) (lf 1335443)) (node (lf 102816082649251) (lf 119860995244116) (lf 102816082649251) (lf 102816082649251)) (node (lf 127008023060679) (lf 9150639008433912496192) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676901) (lf 101158828015624) (lf 15906676901) (lf 15906676901))) (node (node (lf 647215) (lf 112159246352395) (lf 7305676356389798494246) (lf 647215)) (node (lf 106114751783085) (lf 9150485866255372320796) (lf 106114751783085) (lf 106114751783085)) (node (lf 121510062301381) (lf 1053962168028708954) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129856929871) (lf 855785088431357960) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 50031738740763) (lf 954873081225707592) (lf 7674728344649111994430) (lf 50031738740763)) (node (lf 9076626847213796245654) (lf 125352782102568) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 121510599237829) (lf 1130488178931875862) (lf 121510599237829) (lf 121510599237829)) (node (lf 16712130745) (lf 6493992581253686394892) (lf 16712130745) (lf 16712130745))) (node (node (lf 12013887651) (lf 11543642156) (lf 12013887651) (lf 12013887651)) (node (lf 106115691389105) (lf 8043618185729653817398) (lf 106115691389105) (lf 106115691389105)) (node (lf 14698569883) (lf 1130517867088445482) (lf 14698569883) (lf 14698569883)) (node (lf 3244315) (lf 972867685371379732) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13221798021) (lf 3424597) (lf 7674737332057157451802) (lf 13221798021)) (node (lf 130304007577771) (lf 126458467762266) (lf 130304007577771) (lf 130304007577771)) (node (lf 48933166948361) (lf 9150593976835685220424) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577781959) (lf 891795194289242120) (lf 16577781959) (lf 16577781959))) (node (node (lf 3288604689) (lf 14228185172) (lf 7305793449980110340134) (lf 3288604689)) (node (lf 12550856883) (lf 1053936877918584872) (lf 12550856883) (lf 12550856883)) (node (lf 5302214727) (lf 128651317084266) (lf 5302214727) (lf 5302214727)) (node (lf 16040935598) (lf 909835981346619400) (lf 16040935598) (lf 16040935598))) (node (node (lf 18143888236557) (lf 1117015861950873696) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115288719541) (lf 837764097147093036) (lf 106115288719541) (lf 106115288719541)) (node (lf 14564384919) (lf 1130494776270176282) (lf 14564384919) (lf 14564384919)) (node (lf 991329) (lf 7969786150348663422988) (lf 991329) (lf 991329))) (node (node (lf 125905692565637) (lf 116560447045686) (lf 125905692565637) (lf 125905692565637)) (node (lf 13356277955) (lf 954863184077553718) (lf 13356277955) (lf 13356277955)) (node (lf 15034171606) (lf 1103496270263746616) (lf 15034171606) (lf 15034171606)) (node (lf 3326247) (lf 828759092217905172) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1138699) (lf 3457381) (lf 7305793446681575456800) (lf 1138699)) (node (lf 4228259887) (lf 136354877866086) (lf 4228259887) (lf 4228259887)) (node (lf 50032947060803) (lf 1026932872743518284) (lf 50032947060803) (lf 50032947060803)) (node (lf 15436906696) (lf 792723697592205320) (lf 15436906696) (lf 15436906696))) (node (node (lf 3422773267) (lf 837755301926486044) (lf 7674674290458467172394) (lf 3422773267)) (node (lf 134152566751396) (lf 1035930175722176552) (lf 134152566751396) (lf 134152566751396)) (node (lf 114912724066449) (lf 134703462531080) (lf 114912724066449) (lf 114912724066449)) (node (lf 2023651) (lf 792710503452540940) (lf 2023651) (lf 2023651))) (node (node (lf 2080595991) (lf 117658213859356) (lf 2080595991) (lf 2080595991)) (node (lf 1126004372998078634) (lf 1035922479812231212) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 66526426882121) (lf 1103490771094913056) (lf 66526426882121) (lf 66526426882121)) (node (lf 3547567) (lf 738672804676943892) (lf 3547567) (lf 3547567))) (node (node (lf 88859811120682653817520134) (lf 128655343566906) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 46734143692805) (lf 8043645209526441345082) (lf 46734143692805) (lf 46734143692805)) (node (lf 123709890961569) (lf 1130514570432561222) (lf 123709890961569) (lf 123709890961569)) (node (lf 3260721) (lf 1071965570347876372) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277119) (lf 7674674279463350894614) (lf 77978150488493595035746308)) (node (lf 31339370061833) (lf 128656283091016) (lf 31339370061833) (lf 31339370061833)) (node (lf 8412670172896167501956) (lf 1053944574903140410) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 8634112179769926238370) (lf 891789696731021320) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 6346382602072256233604) (lf 3506547) (lf 7231952429390097743908) (lf 6346382602072256233604)) (node (lf 35737416605737) (lf 810733702350274588) (lf 35737416605737) (lf 35737416605737)) (node (lf 42336231399437) (lf 1117009264277127252) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224435015574619766954) (lf 891806189405683720) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 84023517546408279781031942) (lf 1053936880133685292) (lf 7969930285327948841008) (lf 84023517546408279781031942)) (node (lf 135802102669479) (lf 116555749425192) (lf 135802102669479) (lf 135802102669479)) (node (lf 14698602707) (lf 1130517865075179532) (lf 14698602707) (lf 14698602707)) (node (lf 7986798679) (lf 7305604284502109274124) (lf 7986798679) (lf 7986798679))) (node (node (lf 2617548835) (lf 16643981352) (lf 2617548835) (lf 2617548835)) (node (lf 864796144299327662) (lf 954862085505450036) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1008925627905638600) (lf 1103490771497566246) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3195157) (lf 891800691847462932) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1089541) (lf 3162443) (lf 7453205266386399789082) (lf 1089541)) (node (lf 8633859947400709554314) (lf 128657088397396) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8486466154191170060422) (lf 1116998269160849472) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892455) (lf 111055640625160) (lf 1892455) (lf 1892455))) (node (node (lf 1433745) (lf 1105960) (lf 7305703377987562766374) (lf 1433745)) (node (lf 97318457409680) (lf 1026906485403975708) (lf 97318457409680) (lf 97318457409680)) (node (lf 130306155323533) (lf 1026943867859796064) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826438324327) (lf 936849882931986440) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 85232590957989897410068490) (lf 1117009264881107028) (lf 7969930293024530235454) (lf 85232590957989897410068490)) (node (lf 35737953558581) (lf 128650377510952) (lf 35737953558581) (lf 35737953558581)) (node (lf 1098999269653364932) (lf 1130496975025029142) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2056411) (lf 7305658327697637818380) (lf 2056411) (lf 2056411))) (node (node (lf 29139809902627) (lf 109963242962996) (lf 29139809902627) (lf 29139809902627)) (node (lf 106115624272048) (lf 9150422830154240180278) (lf 106115624272048) (lf 106115624272048)) (node (lf 15101305051) (lf 1130507971886301232) (lf 15101305051) (lf 15101305051)) (node (lf 3178785) (lf 828753594659684372) (lf 3178785) (lf 3178785)))) (node (node (node (lf 188423) (lf 3490135) (lf 7674584212968361459744) (lf 188423)) (node (lf 97318390243469) (lf 14630764634) (lf 97318390243469) (lf 97318390243469)) (node (lf 119310502125765) (lf 9150639012831959007304) (lf 119310502125765) (lf 119310502125765)) (node (lf 131407143526567) (lf 720660604922314760) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 11879456909) (lf 15033491552) (lf 7453376409769309945894) (lf 11879456909)) (node (lf 12550824083) (lf 819754091852234792) (lf 12550824083) (lf 12550824083)) (node (lf 44535523156041) (lf 16844488712) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856716849) (lf 936859778536783880) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1279039888305586188) (lf 126452293746699) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 105565532897460) (lf 9150485875051465343020) (lf 105565532897460) (lf 105565532897460)) (node (lf 14430134471) (lf 1130507970409906202) (lf 14430134471) (lf 14430134471)) (node (lf 794689) (lf 7231979437793722482700) (lf 794689) (lf 794689))) (node (node (lf 1026915284114751620) (lf 125356540198966) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13624729795) (lf 981884782781349942) (lf 13624729795) (lf 13624729795)) (node (lf 1786070) (lf 1130512370872401982) (lf 1786070) (lf 1786070)) (node (lf 3195179) (lf 936845484885409812) (lf 3195179) (lf 3195179)))) (node (node (node (lf 614411) (lf 3408231) (lf 7674737335355692335136) (lf 614411)) (node (lf 7449468971) (lf 15704506474) (lf 7449468971) (lf 7449468971)) (node (lf 58829979607107) (lf 1117004866230616140) (lf 58829979607107) (lf 58829979607107)) (node (lf 1925227) (lf 909817289648668680) (lf 1925227) (lf 1925227))) (node (node (lf 14161207443) (lf 1116978478823964700) (lf 7674737340853250474026) (lf 14161207443)) (node (lf 34638441930775) (lf 900825483422728232) (lf 34638441930775) (lf 34638441930775)) (node (lf 1008921229187940496) (lf 134704670638088) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2056403) (lf 891789696731086860) (lf 2056403) (lf 2056403))) (node (node (lf 35736342749213) (lf 128653330300956) (lf 35736342749213) (lf 35736342749213)) (node (lf 9224227823600260169882) (lf 1053936879261270060) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 66526963769417) (lf 1130534359092019232) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260681) (lf 747682203089190932) (lf 3260681) (lf 3260681))) (node (node (lf 127005875298467) (lf 116561118134336) (lf 127005875298467) (lf 127005875298467)) (node (lf 112713432342723) (lf 864793391492759610) (lf 112713432342723) (lf 112713432342723)) (node (lf 1859683) (lf 1130522267014070342) (lf 1859683) (lf 1859683)) (node (lf 3424565) (lf 6272586621870053474326) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335429) (lf 3457347) (lf 7969876227838769135638) (lf 1335429)) (node (lf 58827831877675) (lf 116561923440716) (lf 58827831877675) (lf 58827831877675)) (node (lf 56630151028807) (lf 8043681241621995257920) (lf 56630151028807) (lf 56630151028807)) (node (lf 1603336999258325028) (lf 1071933684510195720) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 7527046286980775231620) (lf 3408249) (lf 7674728330355460833316) (lf 7527046286980775231620)) (node (lf 62125695672337) (lf 837755300114546716) (lf 62125695672337) (lf 62125695672337)) (node (lf 121510062301387) (lf 8412724221582542372950) (lf 121510062301387) (lf 121510062301387)) (node (lf 15906726061) (lf 1071950177184858120) (lf 15906726061) (lf 15906726061))) (node (node (lf 963870385950048390) (lf 1053941278180196404) (lf 7674728341350577111096) (lf 963870385950048390)) (node (lf 100617327796375) (lf 117656200593448) (lf 100617327796375) (lf 100617327796375)) (node (lf 14698569875) (lf 137999849668628) (lf 14698569875) (lf 14698569875)) (node (lf 16712130775) (lf 6125039685380314759180) (lf 16712130775) (lf 16712130775))) (node (node (lf 6644097059) (lf 105564659515436) (lf 6644097059) (lf 6644097059)) (node (lf 105015844192430) (lf 1008905280094470196) (lf 105015844192430) (lf 105015844192430)) (node (lf 1794139) (lf 1130522264866586662) (lf 1794139) (lf 1794139)) (node (lf 3162391) (lf 747687700647411732) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630585349) (lf 3342667) (lf 6272640667264605274138) (lf 4630585349)) (node (lf 1417261) (lf 119861129461846) (lf 1417261) (lf 1417261)) (node (lf 44535120453701) (lf 954873079682203720) (lf 44535120453701) (lf 44535120453701)) (node (lf 13208400242012121219110) (lf 693636807732150280) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1187857) (lf 12080734260) (lf 7010591501604692099110) (lf 1187857)) (node (lf 3691421747) (lf 819749693805658152) (lf 3691421747) (lf 3691421747)) (node (lf 8117504253868195217548) (lf 1117015860944175200) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 110620845065368920025317422) (lf 891817184522125320) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 120409073868947) (lf 117656804900950) (lf 7969930297422576746566) (lf 120409073868947)) (node (lf 66524279136297) (lf 7084360466799689891884) (lf 66524279136297) (lf 66524279136297)) (node (lf 47834326425623) (lf 1103490770423824406) (lf 47834326425623) (lf 47834326425623)) (node (lf 1941725) (lf 6789167508031340363788) (lf 1941725) (lf 1941725))) (node (node (lf 55528894341157) (lf 125356405981236) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115221553312) (lf 8633941017687197483062) (lf 106115221553312) (lf 106115221553312)) (node (lf 15101305045) (lf 1130517867491098672) (lf 15101305045) (lf 15101305045)) (node (lf 3326241) (lf 909818389160312852) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1368199) (lf 3359067) (lf 7674593220167616217120) (lf 1368199)) (node (lf 792728653582860428) (lf 136354475212896) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14564270279) (lf 1117002667207360584) (lf 14564270279) (lf 14564270279)) (node (lf 131407143297191) (lf 936833390257324040) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14027202705) (lf 15704612970) (lf 7969903258232626429990) (lf 14027202705)) (node (lf 1387139475112869924) (lf 98964502642728) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 62127843418185) (lf 137999446966280) (lf 62127843418185) (lf 62127843418185)) (node (lf 811059) (lf 1071971067906097160) (lf 811059) (lf 811059))) (node (node (lf 87971467575436) (lf 136348771008632) (lf 87971467575436) (lf 87971467575436)) (node (lf 34638576050203) (lf 954857687458938924) (lf 34638576050203) (lf 34638576050203)) (node (lf 16577650839) (lf 1130514567479771162) (lf 16577650839) (lf 16577650839)) (node (lf 3219847) (lf 7453376395475658784780) (lf 3219847) (lf 3219847))) (node (node (lf 1368103) (lf 136351656640566) (lf 1368103) (lf 1368103)) (node (lf 15235375299) (lf 1026920779055136822) (lf 15235375299) (lf 15235375299)) (node (lf 6510223393) (lf 1130534361105285182) (lf 6510223393) (lf 6510223393)) (node (lf 3326251) (lf 936849882931986452) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1663115) (lf 3359083) (lf 6494001601647080685604) (lf 1663115)) (node (lf 11879702699) (lf 774704900767809564) (lf 11879702699) (lf 11879702699)) (node (lf 99740291233317385788735498) (lf 963886876946251860) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1630363545429098538) (lf 765703198936973320) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 46732801187861) (lf 109960223064104) (lf 7231952435987167510576) (lf 46732801187861)) (node (lf 34638307581975) (lf 105561572507688) (lf 34638307581975) (lf 34638307581975)) (node (lf 1728595) (lf 137998104690700) (lf 1728595) (lf 1728595)) (node (lf 1728691) (lf 1071933684510261260) (lf 1728691) (lf 1728691))) (node (node (lf 87046201075363972919820304) (lf 11543085096) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 69823350956091) (lf 8043600170231632674868) (lf 69823350956091) (lf 69823350956091)) (node (lf 12691900407449987481672) (lf 1130504672546062372) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3195149) (lf 855768595756695572) (lf 3195149) (lf 3195149))) (node (node (lf 1035927981061849222) (lf 125357211287616) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125908377182403) (lf 900822187572265018) (lf 125908377182403) (lf 125908377182403)) (node (lf 6913024067) (lf 1130534361910591562) (lf 6913024067) (lf 6913024067)) (node (lf 3359031) (lf 6493992586751244533782) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 548869) (lf 3178809) (lf 7305658333195195957270) (lf 548869)) (node (lf 22542605918217) (lf 12885934144) (lf 22542605918217) (lf 22542605918217)) (node (lf 125907840311429) (lf 8634058113476532584506) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369789635) (lf 693631310173929480) (lf 15369789635) (lf 15369789635))) (node (node (lf 81000834017446539126980612) (lf 3309935) (lf 7305676355290286866468) (lf 81000834017446539126980612)) (node (lf 12819226795) (lf 1053928081825529884) (lf 12819226795) (lf 12819226795)) (node (lf 1053954476615417994) (lf 8634112170965712289876) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 131407411962059) (lf 909818389160312840) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 30238650327059) (lf 125353654517800) (lf 7305766433879904206896) (lf 30238650327059)) (node (lf 93696104703966975552176150) (lf 1053952271081603112) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6107619411) (lf 1130496974353940492) (lf 6107619411) (lf 6107619411)) (node (lf 2007221) (lf 7969669056758351577100) (lf 2007221) (lf 2007221))) (node (node (lf 123708011454621) (lf 14227767336) (lf 123708011454621) (lf 123708011454621)) (node (lf 69823216705591) (lf 864790092018352180) (lf 69823216705591) (lf 69823216705591)) (node (lf 136904298930391) (lf 1130534359360454692) (lf 136904298930391) (lf 136904298930391)) (node (lf 3162383) (lf 972862187813158932) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1204363) (lf 3162439) (lf 6051252716781923729434) (lf 1204363)) (node (lf 102816082665643) (lf 13691125836) (lf 102816082665643) (lf 102816082665643)) (node (lf 98531217821735768226848774) (lf 8634058116775067467840) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15369789605) (lf 91262015406088) (lf 15369789605) (lf 15369789605))) (node (node (lf 647179) (lf 3383707) (lf 6494019617145101828134) (lf 647179)) (node (lf 91882494582086001678942224) (lf 7527172387765978988572) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 112713566560397) (lf 1035947768579670106) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 936845484885409800) (lf 1957999) (lf 1957999))) (node (node (lf 32437539397651) (lf 981886982677020730) (lf 7969903268128231079992) (lf 32437539397651)) (node (lf 7010591510958326464662) (lf 119855223881768) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1531270608053633044) (lf 138002265882644) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2039929) (lf 7305631306099873546252) (lf 2039929) (lf 2039929))) (node (node (lf 11476983971) (lf 125355869110316) (lf 11476983971) (lf 11476983971)) (node (lf 4362592305) (lf 1053941277307781172) (lf 4362592305) (lf 4362592305)) (node (lf 14832853147) (lf 1130511270018580522) (lf 14832853147) (lf 14832853147)) (node (lf 3326231) (lf 891802890870751252) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4630683653) (lf 3342673) (lf 7305793443383040573466) (lf 4630683653)) (node (lf 1351106279510458404) (lf 14362214486) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 48933166964745) (lf 8634058121173113978952) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577847527) (lf 792716001010696200) (lf 16577847527) (lf 16577847527))) (node (node (lf 2214731785) (lf 13422878792) (lf 7969822193439333613606) (lf 2214731785)) (node (lf 12550840499) (lf 981879282806915112) (lf 12550840499) (lf 12550840499)) (node (lf 5436465227) (lf 1053968764158951526) (lf 5436465227) (lf 5436465227)) (node (lf 16040935654) (lf 936856480001851400) (lf 16040935654) (lf 16040935654))) (node (node (lf 981886983751221386) (lf 119856096591962) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 11511056563710617616424) (lf 7084387488397454164012) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 119311441748119) (lf 1130534358420930582) (lf 119311441748119) (lf 119311441748119)) (node (lf 1040481) (lf 7969759128750899150860) (lf 1040481) (lf 1040481))) (node (node (lf 125906229436579) (lf 12080627764) (lf 125906229436579) (lf 125906229436579)) (node (lf 5570617411) (lf 900819989488533558) (lf 5570617411) (lf 5570617411)) (node (lf 14832738461) (lf 1103490772705525816) (lf 14832738461) (lf 14832738461)) (node (lf 3227943) (lf 891806189405683732) (lf 3227943) (lf 3227943)))) (node (node (node (lf 79791760605864921497911300) (lf 3375461) (lf 7674674284960909033504) (lf 79791760605864921497911300)) (node (lf 1433647) (lf 15301853284) (lf 1433647) (lf 1433647)) (node (lf 972891882211819716) (lf 8412724216084984234060) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 16711999689) (lf 972865486348091400) (lf 16711999689) (lf 16711999689))) (node (node (lf 3422724115) (lf 1106046) (lf 7305703380186586021930) (lf 3422724115)) (node (lf 101716973740197) (lf 100064014286888) (lf 101716973740197) (lf 101716973740197)) (node (lf 101553901350691461298454544) (lf 138001057775624) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2007251) (lf 738667307118788620) (lf 2007251) (lf 2007251))) (node (node (lf 2214846491) (lf 105563585773596) (lf 2214846491) (lf 2214846491)) (node (lf 105015911276699) (lf 8412724198492798189612) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526426882133) (lf 1130496975696117792) (lf 66526426882133) (lf 66526426882133)) (node (lf 3318163) (lf 8781587004781436207116) (lf 3318163) (lf 3318163))) (node (node (lf 56628540203047) (lf 117660227125306) (lf 56628540203047) (lf 56628540203047)) (node (lf 46734412161093) (lf 1116992771602710582) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101272225) (lf 1103500669115629636) (lf 15101272225) (lf 15101272225)) (node (lf 3178801) (lf 972885277557686292) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 286739) (lf 3440955) (lf 7305703369191469744150) (lf 286739)) (node (lf 31339370061861) (lf 123158724870216) (lf 31339370061861) (lf 31339370061861)) (node (lf 8412634141899923931268) (lf 8634112156672061128762) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15504007331) (lf 765688905285599240) (lf 15504007331) (lf 15504007331))) (node (node (lf 112711552868493) (lf 3391859) (lf 7305703376888051138596) (lf 112711552868493)) (node (lf 16040583343) (lf 7379472334386467536924) (lf 16040583343) (lf 16040583343)) (node (lf 1679437) (lf 1053958869493825620) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234498250) (lf 792726996127137800) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 10256777031044682629126) (lf 128652189450280) (lf 7674737344151785357360) (lf 10256777031044682629126)) (node (lf 105015777091751) (lf 954875276826345512) (lf 105015777091751) (lf 105015777091751)) (node (lf 14698586323) (lf 1103490769752735756) (lf 14698586323) (lf 14698586323)) (node (lf 8523800679) (lf 6789095450437302304780) (lf 8523800679) (lf 8523800679))) (node (node (lf 123158188531868) (lf 15435874344) (lf 123158188531868) (lf 123158188531868)) (node (lf 106115691405487) (lf 900818889976905780) (lf 106115691405487) (lf 106115691405487)) (node (lf 136903762026697) (lf 1130504672680280102) (lf 136903762026697) (lf 136903762026697)) (node (lf 3293455) (lf 828750296124751892) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597587) (lf 3293511) (lf 7010483408616565243930) (lf 1597587)) (node (lf 129205167055019) (lf 123159530176596) (lf 129205167055019) (lf 129205167055019)) (node (lf 127008023044291) (lf 1053947874377547840) (lf 127008023044291) (lf 127008023044291)) (node (lf 15369543845) (lf 104457765552136) (lf 15369543845) (lf 15369543845))) (node (node (lf 81605370723245044590002182) (lf 123154362793995) (lf 7453250308979743342630) (lf 81605370723245044590002182)) (node (lf 106114751766673) (lf 900805695837372444) (lf 106114751766673) (lf 106114751766673)) (node (lf 130306155323589) (lf 1117012562409291866) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826572574823) (lf 882806686598234120) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 85231410240267290920763402) (lf 109960223506504) (lf 7969876249829001691198) (lf 85231410240267290920763402)) (node (lf 9076653869361651826838) (lf 1053968763756265512) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002018649834406084) (lf 1130491477466808342) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16711884985) (lf 7969732107153134878732) (lf 16711884985) (lf 16711884985))) (node (node (lf 15235113123) (lf 11543756844) (lf 15235113123) (lf 15235113123)) (node (lf 106115691389089) (lf 8412553067204515938358) (lf 106115691389089) (lf 106115691389089)) (node (lf 14698504347) (lf 1130522265135022122) (lf 14698504347) (lf 14698504347)) (node (lf 3277083) (lf 1071946878649925652) (lf 3277083) (lf 3277083)))) (node (node (node (lf 107763146522757) (lf 3473749) (lf 7969885237237047148570) (lf 107763146522757)) (node (lf 95119232770189) (lf 128657491050586) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933703852041) (lf 8634112164368642523208) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577781927) (lf 936831191234035720) (lf 16577781927) (lf 16577781927))) (node (node (lf 5436088337) (lf 14228217940) (lf 7674728331454972461094) (lf 5436088337)) (node (lf 12282388643) (lf 94565516541992) (lf 12282388643) (lf 12282388643)) (node (lf 7449731147) (lf 136347898544240) (lf 7449731147) (lf 7449731147)) (node (lf 16040902830) (lf 936857579513495560) (lf 16040902830) (lf 16040902830))) (node (node (lf 15944730714125) (lf 1117018060974129252) (lf 15944730714125) (lf 15944730714125)) (node (lf 136901614297269) (lf 7379562415175108132908) (lf 136901614297269) (lf 136901614297269)) (node (lf 135804250415303) (lf 1130496975293464602) (lf 135804250415303) (lf 135804250415303)) (node (lf 991297) (lf 8781442889593360089100) (lf 991297) (lf 991297))) (node (node (lf 125906229436549) (lf 117659958689846) (lf 125906229436549) (lf 125906229436549)) (node (lf 13624713411) (lf 9150548930943806783542) (lf 13624713411) (lf 13624713411)) (node (lf 15034171606) (lf 1130517868027969592) (lf 15034171606) (lf 15034171606)) (node (lf 3457321) (lf 855780690384781332) (lf 3457321) (lf 3457321)))) (node (node (node (lf 106507) (lf 3506533) (lf 7674728328156437577760) (lf 106507)) (node (lf 7449485359) (lf 15436071014) (lf 7449485359) (lf 7449485359)) (node (lf 58829979623499) (lf 9150639015030982262860) (lf 58829979623499) (lf 58829979623499)) (node (lf 136354878750920) (lf 828752495148040200) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 5570256915) (lf 981870490002604060) (lf 7453340383171314171946) (lf 5570256915)) (node (lf 134152768102564) (lf 1053944574500093992) (lf 134152768102564) (lf 134152768102564)) (node (lf 123709085556881) (lf 138001997414408) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023635) (lf 828739301008375820) (lf 2023635) (lf 2023635))) (node (node (lf 4228112411) (lf 123155772080156) (lf 4228112411) (lf 4228112411)) (node (lf 1126004372998078618) (lf 1035922480751755308) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332287332425) (lf 1130512368859136032) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178761) (lf 747680004065902612) (lf 3178761) (lf 3178761))) (node (node (lf 88859811120685952419553286) (lf 12483166266) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 55531042086981) (lf 8633941019886220738618) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709890896033) (lf 1103496271203270726) (lf 123709890896033) (lf 123709890896033)) (node (lf 3309873) (lf 936859778536783892) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1106053) (lf 3309887) (lf 7969822184643240591382) (lf 1106053)) (node (lf 10920724719606218145828) (lf 13422690376) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1630279) (lf 1053944575842664506) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 909804095508938760) (lf 1876069) (lf 1876069))) (node (node (lf 7526974222789667537028) (lf 3539315) (lf 7305739405685070168100) (lf 7526974222789667537028)) (node (lf 26941055115281) (lf 819740901605031964) (lf 26941055115281) (lf 26941055115281)) (node (lf 44535388872717) (lf 981902374027870294) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224444022773874507946) (lf 909820588183601160) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 118209782145171) (lf 1116987274916986924) (lf 8781587024572645507120) (lf 118209782145171)) (node (lf 135802102669463) (lf 116556688949288) (lf 135802102669463) (lf 135802102669463)) (node (lf 14430134467) (lf 1130534357749841932) (lf 14430134467) (lf 14430134467)) (node (lf 7986798647) (lf 7453178237092054122508) (lf 7986798647) (lf 7986798647))) (node (node (lf 2885984291) (lf 1032232) (lf 2885984291) (lf 2885984291)) (node (lf 105565935583414) (lf 8043744285419708792884) (lf 105565935583414) (lf 105565935583414)) (node (lf 1117012018962530504) (lf 1130512369261789222) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3227925) (lf 909815090625380372) (lf 3227925) (lf 3227925)))) (node (node (node (lf 872488965) (lf 3195211) (lf 7969714100451206758426) (lf 872488965)) (node (lf 8633913991695816810634) (lf 14227996756) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1035945575462789254) (lf 918844282663174216) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 61029808365639) (lf 114354578161672) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1433739) (lf 327691) (lf 7453277330577507614758) (lf 1433739)) (node (lf 105564995960976) (lf 8634112140179386712092) (lf 105564995960976) (lf 105564995960976)) (node (lf 121509793800333) (lf 1026943868799320160) (lf 121509793800333) (lf 121509793800333)) (node (lf 61030076833871) (lf 972878680487821320) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 102814874558611) (lf 1117009265149542484) (lf 7674737355146901635140) (lf 102814874558611)) (node (lf 31339772813353) (lf 128651317035048) (lf 31339772813353) (lf 31339772813353)) (node (lf 1098999269854716100) (lf 1130500273559961622) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 2056379) (lf 7453232280287582666764) (lf 2056379) (lf 2056379))) (node (node (lf 29140078370853) (lf 116560312827956) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115624272032) (lf 837769594705231926) (lf 106115624272032) (lf 106115624272032)) (node (lf 14832853205) (lf 1130511270421233712) (lf 14832853205) (lf 14832853205)) (node (lf 3211553) (lf 855775192826560532) (lf 3211553) (lf 3211553)))) (node (node (node (lf 319495) (lf 3178841) (lf 7969732118148251156512) (lf 319495)) (node (lf 130304007577765) (lf 126458870415456) (lf 130304007577765) (lf 130304007577765)) (node (lf 13490512069) (lf 1053952272424058952) (lf 13490512069) (lf 13490512069)) (node (lf 127008828350631) (lf 828746997589819400) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 14026940557) (lf 15033524320) (lf 7674737338654227218470) (lf 14026940557)) (node (lf 6863008549520194945170) (lf 864790088797028392) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53331750412361) (lf 134700240912392) (lf 53331750412361) (lf 53331750412361)) (node (lf 7583965233) (lf 972888576092618760) (lf 7583965233) (lf 7583965233))) (node (node (lf 88521223397517) (lf 1117021359777448042) (lf 88521223397517) (lf 88521223397517)) (node (lf 136351858475188) (lf 900814491930394668) (lf 136351858475188) (lf 136351858475188)) (node (lf 14430134423) (lf 1130511268944838682) (lf 14430134423) (lf 14430134423)) (node (lf 3162371) (lf 7305766414088694906892) (lf 3162371) (lf 3162371))) (node (node (lf 1026919682161262724) (lf 126456051843126) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14161600707) (lf 8412724203990356328502) (lf 14161600707) (lf 14161600707)) (node (lf 1843297) (lf 1130514569895690302) (lf 1843297) (lf 1843297)) (node (lf 3244331) (lf 1071953475719790612) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1155211) (lf 3424615) (lf 7969885240535582031904) (lf 1155211)) (node (lf 4228243495) (lf 16643981424) (lf 4228243495) (lf 4228243495)) (node (lf 99739700883462732043010058) (lf 8265105231896812109908) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076604459) (lf 936838887815544840) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 12013756563) (lf 94567328481320) (lf 7969885246033140170794) (lf 12013756563)) (node (lf 31339772698647) (lf 963875879145439272) (lf 31339772698647) (lf 31339772698647)) (node (lf 114912656949392) (lf 138003205521416) (lf 114912656949392) (lf 114912656949392)) (node (lf 2056371) (lf 909804095509004300) (lf 2056371) (lf 2056371))) (node (node (lf 53330676293661) (lf 10469900316) (lf 53330676293661) (lf 53330676293661)) (node (lf 1564735) (lf 1116987273641852972) (lf 1564735) (lf 1564735)) (node (lf 12691792317210438565960) (lf 1130494776941264932) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3293449) (lf 765696601867108372) (lf 3293449) (lf 3293449))) (node (node (lf 127005875364007) (lf 117660629778496) (lf 127005875364007) (lf 127005875364007)) (node (lf 125907571876035) (lf 8043681238323460374586) (lf 125907571876035) (lf 125907571876035)) (node (lf 6913040483) (lf 1130534361642156102) (lf 6913040483) (lf 6913040483)) (node (lf 3473717) (lf 6125039690877872898070) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 7453376400973216923670) (lf 1597573)) (node (lf 90067113590792198824411146) (lf 117661435084876) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 56630687899719) (lf 900825486107148352) (lf 56630687899719) (lf 56630687899719)) (node (lf 1603336999258325028) (lf 82464848642056) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 253969) (lf 3449251) (lf 7969876235535350530084) (lf 253969)) (node (lf 35737416572945) (lf 837755301054070812) (lf 35737416572945) (lf 35737416572945)) (node (lf 130306155323595) (lf 9150593984532266614870) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906676941) (lf 828759092217905160) (lf 15906676941) (lf 15906676941))) (node (node (lf 117659959222406) (lf 837769595577647158) (lf 7969876246530466807864) (lf 117659959222406)) (node (lf 105015642742935) (lf 1035947767908483112) (lf 105015642742935) (lf 105015642742935)) (node (lf 1744981) (lf 138000118136852) (lf 1744981) (lf 1744981)) (node (lf 16712130743) (lf 6272613637970259607564) (lf 16712130743) (lf 16712130743))) (node (node (lf 11208532131) (lf 109962706092076) (lf 11208532131) (lf 11208532131)) (node (lf 1581121) (lf 1008905281033994292) (lf 1581121) (lf 1581121)) (node (lf 190221619183690) (lf 1130534359494672422) (lf 190221619183690) (lf 190221619183690)) (node (lf 3211543) (lf 765702099425329172) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1409392645) (lf 3457357) (lf 6789149501329412243482) (lf 1409392645)) (node (lf 26941055131685) (lf 123159664394326) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933166964805) (lf 8265105225299742343240) (lf 48933166964805) (lf 48933166964805)) (node (lf 13208400238163494748198) (lf 720658405899026440) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1140957193) (lf 12214919222) (lf 7231952430489609371686) (lf 1140957193)) (node (lf 3959857203) (lf 837764092583575592) (lf 3959857203) (lf 3959857203)) (node (lf 8707800064226900869260) (lf 123153758945376) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 110621361578709332567638062) (lf 936853181466918920) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 837755303000948874) (lf 1035947770391609434) (lf 8781587036667273412678) (lf 837755303000948874)) (node (lf 35737953542185) (lf 8264952087519248678956) (lf 35737953542185) (lf 35737953542185)) (node (lf 65426780905495) (lf 1130512368188047382) (lf 65426780905495) (lf 65426780905495)) (node (lf 137455329968348) (lf 7010528436916257636364) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 88253503491431971867082756) (lf 126455917625396) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1597507) (lf 9150449851752004452406) (lf 1597507) (lf 1597507)) (node (lf 15101305037) (lf 1130522265537675312) (lf 15101305037) (lf 15101305037)) (node (lf 3178789) (lf 936839987327189012) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1630343) (lf 3440987) (lf 7969741125347505913888) (lf 1630343)) (node (lf 1062946280693907620) (lf 15033417824) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 119311039013061) (lf 8486457149184428113996) (lf 119311039013061) (lf 119311039013061)) (node (lf 135805189808295) (lf 972862187813158920) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 936845490254913676) (lf 1106032) (lf 7969930279830390702118) (lf 936845490254913676)) (node (lf 1387139475112869908) (lf 837769590141796392) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 62128917192781) (lf 137999715434504) (lf 62128917192781) (lf 62128917192781)) (node (lf 679987) (lf 1071975465952673800) (lf 679987) (lf 679987))) (node (node (lf 120957017759898) (lf 10469310492) (lf 120957017759898) (lf 120957017759898)) (node (lf 1414164371814629418) (lf 8412679162496524402732) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9076770979996205891734) (lf 1130517866014703642) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3227907) (lf 7674737324360576057356) (lf 3227907) (lf 3227907))) (node (node (lf 30239321546787) (lf 12214845494) (lf 30239321546787) (lf 30239321546787)) (node (lf 8338874188302428700867) (lf 1035927977370370102) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101305049) (lf 1103490773510832196) (lf 15101305049) (lf 15101305049)) (node (lf 3375405) (lf 1071957873766367252) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1155085) (lf 3457387) (lf 6789149506826970382372) (lf 1155085)) (node (lf 11879702695) (lf 810733698323644444) (lf 11879702695) (lf 11879702695)) (node (lf 120410282221763) (lf 1008922872280514644) (lf 120410282221763) (lf 120410282221763)) (node (lf 1630361895557480490) (lf 792724797103849480) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 10182836931262867980292) (lf 109960491499560) (lf 7453313364872084783152) (lf 10182836931262867980292)) (node (lf 65425170161703) (lf 918844280247222312) (lf 65425170161703) (lf 65425170161703)) (node (lf 5839167571) (lf 1130485979237498892) (lf 5839167571) (lf 5839167571)) (node (lf 9224480056518695862450) (lf 5682272791614206427148) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10625756967207516225552) (lf 12080021544) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 35738356211759) (lf 8412535051706494795828) (lf 35738356211759) (lf 35738356211759)) (node (lf 123709622509781) (lf 1130511269615927332) (lf 123709622509781) (lf 123709622509781)) (node (lf 3244301) (lf 882790193923571732) (lf 3244301) (lf 3244301))) (node (node (lf 1035927981531652230) (lf 126456722931776) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 117111747322053) (lf 900822188511789114) (lf 117111747322053) (lf 117111747322053)) (node (lf 6913024035) (lf 1130534362313244752) (lf 6913024035) (lf 6913024035)) (node (lf 3408183) (lf 7305649325995941199894) (lf 3408183) (lf 3408183)))))))
set_option maxRecDepth 524288 in
private def p43806 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5b43f6810d0f421d843c580af22d637f42639204a46f48045bb92091b6223b49158dc10482345c03b823f1b0e012404c848f0e6a45ac6fe915b1bfe48d429c854d1c0248dc2ad8df6a46f131c1e2844300b2108441387590ede2104272829900d633e291ac7350ba945ae24787350e66465c25384a11bee37ac6ff805909920f0421e85d10baa175c29c916aa4672284413523191461e22917c73522b54806476920124571cdc14083b1073148066e080c919f11fb63f68dd10e6e0bc417b839d0516367a8f2c7b502f523b66ba91e511d94736900878e91db48246d887ed243e473418f8d9f04e2066402b82f11aea47cc6e8873711da02d405e8399073e05e43da8cf90eb208343e181e891db48246d88b7711da1fb490f91cd063e367c138819905e235d48f991dd1ba248ac91780bb05023702476c73b0e6e1ccc03b807902c223cc10e88eca45f015c10483a903d205e43e188a10f6948b60bc80af23d21ed2915cd750fda477406080cd1a2e370403b8281017547363f6921f05e235d48f987370dee1bac6a38055065a0a2c1cc839f077a4734086879d0eb21ed48f28179017a0ad28f2c149245247946b152298e6e1cd4913c0790285487e39b8397073a0a041de51dd8dee1bac02d805d065a47723f6c7370fda488c90f8dc1244b0eb41cc52238e6e0ebc1cc521fa41236c45bb823f1b0e090468b804900ee09a43f687370e6a35d48f98cf91302052404a91e102860bc4188830f1ac6351c6cf80eb0332487a4c0c26900e61cdc1ce8399061e0e7c6cf81990ec51fb65bb92091b6201cc39b80b5016e099c14582811b3e37040cc823f0482361c68b8049012a05244c08397073e0ebc6ba8cf90ec7082c06691f300ae05e43da87b90f761d643b087630f0e1f0c3b987ed015e07ac0358063055618d420e84d9007a37dc6ff915f1bd5488602b81e90f861d643b780c923e6487c0018062a43f015c105810d03d248763d188850f91486e086806324331e7490bc8a10edd26061878d9f16ee48246d887370e660a046e08cf90416260410e8990a42705e407f920f8f6e4766451879496ef1cdc907921316ee0d348ec839c96ef483c90983ad1b8225f45bb873703a6361c1018d9f23b24856187839ca42725f45bb8dd12422074c6c3821319f1484637b86e305d5483e39b839923b325f414582811b3e47646e0520d891e11da905c8a71119482639b873303b701ec0ed5207894212228e6c0e101d64732902d15b1bfd480e03e848ca40307a48ffc7670f9547f61888118a3f70a048fcc0d5056947de3e580af0ece1e3a8f7c7370e6a47ba0edc287046d074e0e9801d03b547d639b8311075e0e5a8f9c7370e6a059c0b48d631a8e47c603c91ee96f706640f44b7796ee47745bd51ef81e2051a8f6c2a523d702bc3f391e991421e1a8f3c7350e66034415287e70eb21e1c05784c70992478a8f2c14b1a55478e6fb91971bf9477639b80b907392dee5bd91dd05160a046cf8dc123b22b443a18ad2a3bb2ddc39b839719f225f48ee8dd1075a370410582111b3e47546c351e18e6e477e05a839ca3bb084c1068d871b3e475e02e828b23ab067c0fc4b7b8e6e2ddc1cb866316f6005c00d801d03fa33e46cf91d71ba2475455e82f70232351a8ebc3ad1b82082c4be4b7b8cc61cdc5bb839716f6475c1a983ad03a237040cf897d23b7367c8ecc20b19f12dee39b83971b0e2dec8ebcdd123ae33e25bdc3ad1b8225f41088cf896ef33e45bb8b7b0e5e198c6e891d7a3aa2b3c3a28ad2a3ab08341098d9f1b0e474e02e828b033e07ea8e7c3bd07312dee5bb91c716f61bac3718731069e198c4cf8e01239e37fc22184491bee37ac8aec05f22b9473e70087390de61b8c8e78df700be457c219863323a3007c01881d0a39f111c67c4b77a38e2dda8e6d1cb1ac52dee3348b7796f61d145bb51cb8e6e1cd48e4c079028d471e3a1874b16f1201638283ff0b8614ba3b6c76d100946ee8dd880aa38b1c142c18730a38706a40d586fea357171c8d551c18e0e0b1417551bf8e3e1c041a88730a37b1c0428685830a611ff645387fca377229c3f951b98a021492448c8910dc1213644f884ca36f212442ec8a710b946d60c385f2a3671b8442f889f112146c68d786fe8feb227c3fa51af805a00bc30a51ad8b8e02340c28160a357060c0468160a3530a1c11951a7850a08d28d2c56509fe148a8d1c01b005e10328d0c1a303420dca8cfc36f06e601ec0d08287046946762ad855501f5466e2df818ca3330f54242519780fa0f542465195854e464e3e1919191421f9a1b9c73706e5463e2ad85cc90232284408518d905a462e44287a2a31310cc8c3c6430c9a1bfa0d2c1a3034a1bfa8c2c05f0861460e03e87330919460638e85cea2ff1cbc2cd517d8b7e13028bdc59d22b545e62df84c4a2ef1a8c39f51758bd213ea8b9c7330e6e305a8b8c6730cda1c6c398516f81b245b61d982b6a2d710842719169904e459e4508840a2cb0a0c367448580fa12122f7c5ef0e7d458e2f0873ea2c306342f1873ea2b301f41e79158a2bf017c229915d879a10ca8adc5e90ba1456624d8484a2af073c0e38032a2ab1a8c37a86e722a7171c39f5151834e08ca434c8a510d1453e2df873ea29b19748a3514b81f205028a4c5110a2600ca8a3c1a7050a08028a2c5070b3d) (q (ReplayFast.packedGroup 6 0x4a8e039805703324a2411087c52543228c3ea525da4ba1f1a94fc18707794a7602b9288a50b1cdc3999285198d46563558ca896df36646789289019246525b6c73316d62dbc3558b6ca537059c0a680af010a4a663c388a10ef54a5e39b873318261aac6075255899e13446f6476b906202bc3b587908ecf1f0c3e587590ece1dbc4179254a52b1e2c0575255a4aa019a949c3c1015e108c3c59291913220aa947c7cb10c620ba946c05700b2365a945c19304754a260cc81eaa50f18e41e28428a40f01dc39a8733240d4a1610e8c10a5071cdc37b86eb065a0ef41cb52818e6a498293fd1cb050e49f6016823aa4eb0a1c11d4db38e6e0bc417b8397075e36ca934d23f1ad149862ad85d4a4af1cd439984cf09a248566dd91971b7147be03c91ee96db1ccc5b6921516e1493e5358a790d6a29c290ac6b516f124569278d8724120a2c09387370dee1b8c90a89151b42341c6d1826f00de030c9348399073a0bc418f8d351a16473c917924b239649d400d802d05d609140e88d78a45f015492d51cf8e6a132c8ad8dac9a17038407591cb1a9d245690a828b0e6e473c9308127249e48546c3828b0e6e1ccc1cc839d063e24546859257245e345436a8cd1042a2cd410e8af0a4f701540648215015e1e1c3c587590ec21dbc3d0927780c649ce001810c85530aa405752578e6a456c68a86d5135924563998241122a495c93b491584820e7c13a807300ba0154939816d24f249ec10a891501b6496692c84cb19e524561208733017601f448a867719e149ee120927b01761cd40c485d0a4f71ccc03e89150cee372a939c39f0dee1b8c93d8d53239648a400d802d02920bac0e892731af949ee93a9279042a336a93cc73324ef2b3456986ab159d49d61cf86f70dc6472c914801b005a052417581d124e6337c10a897ca4e7030c020923701060a94938c77d24df228c3f45261824e493c90a8d8705161cdc6849269073a0bc418f8d3700aa09d4039873522b636f406284cb24c2354492680eb24b549866d986f70dc6472c00d802d05d607446728d7b04264982936c055021949ae03e80baa4d30a2c39b91cea42b0a2c39b9214a4b7496c057526791321e82932c0cd075247b2931cd6f07523722930c7331322264c3558996a4bf1e8492ec8990f15496e3c6918b02194966137925119e602bc36a82a98f1e0aa43f7c7670fdd495e69c821519b149560038422a4a701c40398d4ea4a303440648cf2a49f0a2c03b805d0e6e0e741879221017549366a8816d1a6d492e6a7816d1a69201e403924991421e72923c0550076031c922c06323d302bc8f4876ea4870a2c02e830f03f148ee44287aea46f48dc67282131b6548de108820f19cd488639b80d3239d35fe6bf8cdf0882360a902c737043a2bcc35a8aeca3e71ccc5668ad30d6a2b2a8f3c39f02f132760dd8c9ca3b71cdc1d6830f072d23b6178839f2325049e91b807711da1cdc0938dc105020e643f6c3ad2481049e09387ed0e720a4c12f8737050e1ccc91b80770476008c47680ba9ba309ac02b8737015e47b43c5839f0ec20e5c3e382f103d11d8e1cf82f1072d049e91b87ed04aa37041278db104d201cc11e87370ec605249148d6323b6049c145839d07320c3c18f839f077a351c02a816d2409049e3b1814911da37440938d75075e062a093d2370fda09546e08cf90192093c6d88d9f0332015c8ed8763029248a46b1804911da01dc04b826900e608f439b91f324420e5c1cf82a523ce1f9c6ff8759096212843ab87d31bd637f410f803d0786049c00a4dd199f2367c6e88d752442487a6e8cdd1246e1fb412a8dc119f2093c6d88d9f0332015c8ed876311da08f491d5217a42e1f0a902c735240948ee0a492291ac609a40398735031648ec1cf87590fa6087c0919205a3ce48128edd2370fda09546e091db246e1fb412a8dc100ba0a2c0cf81f9061e374410a8cf8a47b05b40864763a47a0bc491b87ed04aa370467c80c900a6093c6d882690e6e1d8c1cc828b1b3e34ac1058b7b00721f0c3ac876f00c51d8e91b87631aea48f403b88ed07220ebc920d1dd017548fe0ab9228a477085406480530ede48ea91ed2370fda09546e08cf90192014c3b18d75049e36c4134823d0e6e0e5c1cf83af1ba2085415287eb0ec21dcc91dcd2b130300e4031476399f248dc3f6824f1b6226041458d9f033209546e0826900e61cdc9108397073e1d8a910d2370fda09546e0820b049e36c40cc8057019a09a411e82f103d248843e18d470eb20c443f38dd107520a928c9c2a5232607a291cc8a10f8526060b992370fda09546e0824f1b621cdc1cc83bd130233e291bc7ed1b0e48ac6ba82811a2e08f439b8399073e48dc0a4814d2452358a91bc0c123e601bc0bc87b70eba1df4041803719f1480645187aa9b0f1ce439b873304c2099403d828716ed23b63f687390e6e1ccc05880b507320abc476826104ca2dde0d0823a91db1fb439b80b507320abc6e0839f23c202c411e87350e66023c06b80d3091237fc6ba83bd19f237f48f9830f00a601d46cf826b0416479a3f6d2091b622ddc476922b1b82090468b80d3241236c4476922b1b822ddc1208d1700ee08fc6c38049012a055c6b18b77241236c4476922b1b82090468b8077047e361c0248d2b013209a4039873501ca480491b8d4700aa) (ReplayFast.packedGroup 6 0xa3c5b1c7330d992d2e6b881691a811fa615f91ba83bb3744052826b00ae482439a87330e6e07745b18acd1696082c973812d19c6336c0cc91cb044200b400d802f01c21f5c0ea918319aa22643178cf10ebe33ac1e18047002907766e8812724121fa48e781dd23e601e48bd51f3a58234b40b38d2e83bb049c9048dd10fd2473c33b81dd0e6a1bcc37591ef23ea059c66e85d50ab6082c8f951f583ba1cd437986eb0e66336c6ae820b232e47ce33091f2a39f359c0b381691a9e47bc69a47e99ba2029404f8127241247d491180b722f6492c671820b0fd145ee13581dd00ae1cd437986eb0e6619dc8bd820b23e62b4c31a86610d56465c5b7517b8e6a1ccc66c8cf102da123466d802f2395374614980a696db088405792310fa91d8e45087d28ec34b9495f8d068ebb157c2ea47598bca157a053c0a7024e23c43ac875d099e13445b8475d824e23c40538759019a015c13789151ba2338c03980af053e1e243c5875d0ec21f543e3876304de2db414c917b19e219dc3998a70a2f71cd439986f30dd611a48cb8b710cc218e49424b6d833201cc39a87330de61bac110867719e22dc48cb86390cc22db23b1c19900e6015c1378737047a361c110867719e22dc4903863924b21d8c0f84dd18e6e1ccc03d8287046e08ec11e8d87049e00b40c992e7239637440388cda8eb3082c39988b70eb2265c35c89909a171cd43998dab232e36a23acc20b019a015c1378733015e1e1c3c587590ec21dbc3e38063132e264400286b503d50a7e02b826f015e1e2c3b087c70f0e1d643f387370e6606649448b7b1ba218d41789205072e2cdc1cf86af0555029e4788057024e09bc48a87350e661bcc37580a725923374105829f1ae2465c3308d6f09a218e44858b2f16661aec3558d67240a4ada14fc05704de01d426780af0f0e1e2c3ac87610fce1f1c14f8d670d7701ec14387370e6608dc11d823d0326374214fc05704de1cdc399867716f64a2459b82f10d5e0e5c1cf82aa814f2a1c13787370e6a1ccc91183af016a02dc143839703160bc40a480a71a16361c049923f09121aec8e780c924a2338c8bd8677184e0a7c59051cfa4a64b8a35dd2531aba350467880eb01924b0a053c7350146029c26584cf09a2473c5b886bb0eb21dec977915b1bf14bbe39a873309124b2c24780370109342e39b83af072e0bc49118287016e015c13787350e66342c2349197091a4b3c01791cb24a602bc3c587610f8e4ba41058ce316e24bb60cc863903e14ba602b8b7b03de18e46d44d0b8e6e0ebc1cb82f124460a1c02b826f1a1633c46d580c9041601cc057925d16f54b1e44c87c69a171cdc1d7839705e2488c1438a8700ae09bc03a92ed247e342c33b92c725c74ba41058cd919b603ac96152c78e6a1ccc064925122f62c8414b8b62a5871cd49714d0b9a6a342c96192c6a5db01d402b826f25d602bc3c4878b0eba1d843ea87a10f8e4bbc69a8d0b25d94bbe03a805704de06645bd8677041608841208cd0a5db043469a52eb8192030c66852e9a4a6015c057878b0ec21f1c5bd8d351a164b1c6d552e78406082c66f52e5848a09046bc52e18036472a543c737062247d41cb839d073e02dc14392c923de494c39d8a871a9e359c68f815f19c6052c105895ea59b1ee4958c8990ee52a1e54391ef00b61cd43998119005e123466d8d5d041649fe33b8990950f47bc02d873b0e6e1cd43998119005e12340af86bb0eb21dbc3da927f19aa349c105867715de2c840958a86a4ff260466e814b02f11aee02b826f0e661e1c3e180af099e13445b8820b25121adc35d8b3696e31cd43998cf1232e33ba4c0c05704162602478c12704de245439b92b124fe2dc402d831123ea0e5c1ce839f016e0a1c6c4811923de35346b2816725b61cec39a8733005e123468e815f1b32052c33b88f1015e1e1c3ac85d10f6a175c0be4b71922a49fc95881270e6a1ccc69992cd02d205b46b28d4d244601e48e5923f22b60a1c0178d871a0a366c6c4848d04821b546cc867716e149fe39b873300da01c40398d4d24fe3622966c9151a664b3402a812725b609bc39b8735015e1e1c3c587590ec21ed43d092e11aca0ebc1cb82f125c74b1496c52e1a59a015439b8735021a043c1788539072e0e7c96fc17f0bae173a96ec6771b314b6e39a8733099e13446cc91971b2d4b6602a80af24be0452966c0e101d64b3296bc73525894b5606880aea3770b748dd8360a5a7229c40552d181b617c40c852cf8192030c928920719a14b368e58d4ca5971cd4399807d232e122468884a11be14b2606680c919b94b1e03a8735249602bc3c587610f420454962c5390ba94b0e90480c919c51fa69048d1f2452052402b826f0e6e1ccc1d7923f072e341c178803f01061dec3be87590eba1f0c3f481ef054e1aa43578b74a58305a40b68d48a4df1f5493782a6a57f08fc68152bd8e6e1bdc3759223065a0e7295dcd990c7237b2938d271010d4ae6451877ca56f47ac15352b585e22dea959c7350e6635346ae8639232e356a958c735019a03446b2915b1b354abe9408df0a2f745ec66e52ad8c36482e370920b10cd4aae35786a919594aa606b92a780920252952c23d00ea015c39b87890f161d743b087ab106e1f1c0f781eb05e2003c00991e1073a04c423b80b70292123c040809b1a0d))) (q (ReplayFast.packedGroup 6 0x12229b6c053021d4dae3719369a586358a9b3c67708f94cde1399336a6cb4ac44225363829a2a629b0c6770e82305a99dc733267511d6139835d0022004c09a84750449495692a8df7099a37f29afc787015d2d1e1d2835d168d4d7699e826d1b494d6e9298d4f03324d4a9acc6491b714d5e8cb8dd4a6ab4d5413c827b1b214d566cf82771bb94d4e8fb81eaa6671cd439984cf09a24cca9a8c6771b494d3e452888f911e1b829a6c37d15bd4d2e22c84faa66b1cd439b933506f20e046054bbb8e6a1cdc5dd8c2b070e2fb29a4c053040e00ec031534786ba0e2a3f5d2b10fd54d168f4806aa68715246ed5341818e082c135921aa67f18d4368533d84e609a46da533b8cba1b4299cc0391a394cde13d8db0a437014c93b88630f9607a40078005243549de02987770f4a49da92ed25d03dd4cd639a873717aa0df45d653339ae2465c6b75331910a2052997c23d05614cb66da82fd1a6d4cae0b492290e6a1cdc03c814701c20524086879d11421ed40bd85d726531cd42e853278e6e4c96140839ca463499c3d64d7b802a02bc918875a8fb7218c3ed4b778e661cdc6bd8da100f62dda990d3211ac535f60d08d7ca647016c2a6811aa6430d746d852f782de01c497b48239132208a418c81910614c7e1d682b6a63b01dc3998737049608da984c2830d994bde1c5812f102e218c3d85299a53202ba972c049049e06840e852e18f1202ba960c03900a6031c0a5806524871e5407f52379b420d746da4d7f80f6354a6bec7330e6e01ec1248238998f4b340bc4cc3833e490a616c05b02312e9e02980bf010601945c2d2b10efd2dd6075810c96e70d7410f4b538e6e4c4a405c05d101526ae039821e8dc71b8c1ab88db1356330a4f6ccc7015d26ae8f780790dee1bac39c923f23220cac1988d5304c2264606c83b3261d050e03c873b0e6a1cdc13f82b101aa05940a146e396e62d4c46d91ef06ae264437b86eb19861b8c1958d7d245608546bd46e396a62dcc66183330dc61bdc46d82ed25ea35e439989c113564b944f64b73a612236c1ab86e30dee1ccc97092f303a235fc17592c1069e30b25a9c8db00f2264437186f70e6606cc5a98cc3239648fc01682ed25ee2e9c0db8b7496a71d0c4c881b311b647bc03c83570dc61bdc3998cc3239648fc01682ed246e2e140db92f716ea2dcc3a4835116a54bde39c87330e6e09941318ba584fa08ea5c2c3570e662e9c5d283510e922e1291bc6f70dd60cac9159236985b1d246164d538e661cdc6a94d7f8e661d0c53a4cc386ae4bdc6618d7e901b2294406531b80a6031c0b48179021a499c3dc5319910a1f626bfd2f711b601e439d86e30e6a1bdc39b83bd05d6050c665816501aa1bdc37588db23de0d5c19591dd05020cb44c891cb005a07ec017801b00f21cd439b81430dc60bac3998a7513821d0c53986670cc6194450a8a63056a06ec049840f1afd46ee325828d2375236e46d8d1aa62f175c29c85cea62b036415b531385020e62988c7db10c61e0a987c27f056d4c3606a825505614a9e03b80d504aa4a9a983d22b1aa1236e46d92f78e66280653a8749140127b6399873714ea27b4500837d0fd1354e0d382850475236e1ab88db19870d446614ba3a5ee29d24bac9c1146a03f44ba48db86ae4b044c887331aa62e8c1a182db11b629cc6a58cdb041a08546a68d5104fe067c0fd86630ca2199c0eb8d5b142a01342208d56a5831b8c37b834d05d51d964318764a3ab09fc0fc4dc38fee1f3e44587ce998f22143c6435790020d5c39989d9070e29d2405c27f23a9200639b873313d90d5e399873713da1ccc4ec930706ae1ccc50043579002264437186f706ae331c6e182eb1015331e39b921f24560e741458cc725823542663d22b0dc61bdc8e5923f05d600b400d8d8703a10d5e40089910e661cdc663930d075a0e74145828f11e2078c98791cb005a006c0eb83570cc629a2987cd510416336a986ccc7100226446aa930d1b6a0ecc665c0790e6a1cdc0a381430e7600b400d8ccb03a14c3603c87350e721ccc39b82930772051c91f802d003607441308ce90476082c1428d90999709540b24cc786a6330e984873325ed23c64788d8a90031b8c37b82ed1002202e4c88733066e2702400d3090e260b044c887330e862e8c1b0880b101e229c44f87f310020b7418281bb03c6330c3a28cca99871ccc3a28cc70cc6330a5d1d3090e661d145d1530b88b613da984c73314e94c1e399874914e94c163c780aea60735548f78d3aa32348ac6c34d399a7247bc6a9484b914a212a8b9c2bf05bd26463998990977b0e7c3998737177a4c0c8b947d38fa64644152528b8daa3052617c0570e661cdc5bd81e92516353a5dec733177a0de41c38c2e977b1ccc5f1837d17794c0e1c08bb0a603061c1dc52ffa5124bf631a86c6a5f70afc16e52f99bae133c6ee52f580f21ccc39b92f4a5ef1d0c53952f584724bce01691caa5e3064c11c52e584360ecc91f87611a12090c6bd52e38072348a93cc28f0d991e563ca88a30ee107768bd812703ba49e2961cd4f0cee35720eec29322f624540ee8209042a33820eec29322f624540ee8d8f0416339a960cd4d0412354a364c64b0d914afe07592d8a50b09a41358d88a3fb08446bb41dd83ba0a4c8bd88f0a3eb016c8fe51bb8e661b220eec1dd22f7) (q (ReplayFast.packedGroup 6 0x4c246fe53f3874e09cc038816f00a602bc3c5889910561e2445187d50f561cd423a93d324e217542e882830a7237fc21085e527d3111c70053d380a61cd498bc44527cd49c602987350e6617542e88539084210a422386350da2364e6ff85e51c0111b60298735088a108498b84e2874f05bc03887350e661cdc1d3846900fa465c244848d091e00c41e7846d1542354c9ce823b047209f411e8d9323c6365c6dc8de10996082c01e92cb24e24fca6c9c7330e6a465c26884c91bd64e349da803d170a021a550c07d0e6a1ccc24683cf0ba21224234837702421cec6858da709a213242208db11b5a481c5b1915b09d6341c0b082831ace0ee40a68da1074a2a82236c7350baa14e403e8733091a0f3c1df80250062465c1bb80530e6e11b46a9939d04764d5413e80af0f0e1e2c45088990ede20ac9da8d9327ea365a6c9c053084210a422086391b2511b639a807d0e6612341df846900a6342c236882b11321e2c057826716c64cda1d3c16f0e6a4f549f483a709a2495426584cf26ee017c9408df900f6354c9bf915b25b60bf46b893411b764efe13e93c4874f4fa413d816f00e2014c39a80af0f16226441587a1074e35fc6d586d31b524a043608d348da735fc1e2846d80a61cd42ea85d10a721084223844527a50e9e9f4827b02de4fbc23686d302de09ec0388053015e1e2c44c87a1074e2ef602987351b2e4a0469986c18baa03ac9c943a780f609ec02980af0f1622643d0878711421f9c1bb87350dee1bac3998737074e02e42ea853927ea4a04198932d04164efc11c823d054a0a9c5de86a90d561b029dfc78b11321f1c3c388a10ede014c0188193034207ac0f4863505fa10cc698843b277d4cb6029932d022634da9fac07b0f1622643e3878711421f9c13d80530e661cdc6dc820b27e608f411c802d032607a417882fd023234fa9f9c27b0e6a0a9415383a50daa35bc8ad8df0874f01ec39d87350e721ccc39b8237047608f401181a104ca0e9c2ea85d101764e7c2a480d30be50e9e3c388a10fce09ec6dc820b074e0a92369c07b04f601c40b78053015e1e2c44c87c710561ccc39b841727e6366495d8dbb041607ac0f7819300260bc417e823b0852350405c86d2a7e701c402980af0f1622644158735078a340c2ea85d10a72108422384451b3b36742f28d9a9a070f1402980af0f162264415873527e511b603d807100a602bc399873704fa35f498e8237047608f401181931a064f142368deca78b1cec39a85d50ba202ec2a480dd1b0b03642f9446d8f12228c3ad878711421dec03880531b06344401d846c9a0701c402980af0f12228c3ad878711421dec681803b1b0a366468283c5278936160298639040e4d4a681c78911461d6c3c388a10ef601c40298d851a060f1401b93c5a78a020a9f7c27b00e205bc02980af0f16226441587351b5636249fa8da925024fbc69a53f580a61cd41e293f38c724fc69628428a7d34f541bb87350dee1bac39987371b6237f403d8d531b3e4fa492a84c708e64a046ff83311a8e456c5de80eb05fa35d45d8812b26354fa66d8807b1aa6367c1bb935502de01c40298735015e1e2c44c882b27d237dc9408d4727df175407582fd27db14e496c53e98e6a0f149f48447088a38046ff93eb8bca17429f4c0530e6a4f9e9628420a7ab1ccc9ea93e5851a1b229eac16f279e4f6c9ea93df25024f646c48da11a6a4f8e10593e185fa486a9efd3dd273236a29eec4cd27a14f6e13682771b154f569e7816f00e2014c39980af0f16226441587c727aa4f6c6d493d705124cfa9edc7350baa14e40b7807125024f646c493cd1a694f6639982890c921b429ebc0530e661cdc6cb8da91b7201ec144823b0416064c0f553d58e6a175429c85d100a61ccc9e883c50852108431a8447088a1b4414493d39b5a17946d753d1a73236aa9e7c73326114f360758c1985fa4b6260ac7330e6e1b5460c86b518294f2e3578c14a79319849e3c639181d4c7613e931c88db1e3c041846d278b04a400a53c184824f029e1cb751a854f069b7878ea77f00ec03353bda76e48ac6b953bb8e6e36441cc922b073e05e46b253b780fa1cd439993b6a7730f3c06a84c4a76f03749d1d3a309192ade39986ab0d5e4a5c0958ab69bbb049c6ee53b580a6367c6fb8dc11bd6082c01e844100cd1e3e01b80868da714e408f46c1815e1e3c43188870da61b029d3c0c701924e9c6b853b384160a7a9d8d2b10fad4eb62638053078a4eb29d7c053275b111421153ab819202fc6845395a72a02ba9d4c84109c94e9e9158dbaa73f1ccc39b807b0476008c9cf4b4784822d1a9cfc7390e661cdc03d8237047602ec0d0939ea74b14e408d53a3804a02ea9d0c23f03b947368e680aea73f035c132539d8e6e01ec3998289047600c439a848ca737099c36653998e664e5e14486cca72b1e2c9588066a72714e408753918ca210da9c7c5f109f54e3668b92071bfd4e2e6a38ddd01d64e261ae8134a70f37dc6b792550996053496553859a7635049c1c47526cd4e063c880aea6c30d74399873726c14dfe6a384cf1a814df66bf8da926764dda9bdd37b04e609d46ea933b1bb94dee6bf8da51b524cec99b537991321d7a9bbcd0b099e36c29b9d33726e5478e39a873323c54dd63558c08a6e7369413a8ddca6e308f415a536f891e) (ReplayFast.packedGroup 6 0xefc1e2918325764f4c21351838e6a460a6cec73704ce09d413c9355073236246cd83ad00f603749204c1789a21cd42ea85390ba2014c2108429088e18e46ce4b3382524f3c6ee84d10e6a17442eb85d50a7201c402984451666120c60b8639252e364413a922b015e059c6b24c1780a61cd42ea85390ba2175c0948417279e37742228b330906134437586f30cc201c4213916b104e04b409588a1015e1ed460b5297882e1cd43998737257618e403e848d1b1200c45d2516b89a24a5c8b4c42722d2139a241c4d1082e1cd439987870f16228444c88411056138c2108427091e0efc24192ba966711140948417279e377426886eb0de6198439a85d10bae175429c807100a60f1421088271056228444c87b510821e2c27384e308de2ccc096812b015e305e133827927752cce3998737182e1abc5a44b3196622cd435a8b38965f2cbc59886ab166534265a493cb182d2ff63c5889910561e1c4508841088a014c39a83c5275a108431c85391b16173c36a931697f318e460a8d8a96931cdc9844a9d84de09e46c5446d806e0f1424980850efe1df444c88a31056210c23641298e6a1bdc37587330e6e0ddc09480bd018e032405f80cb0d8213a41ae880100ee2a7454692cb1692456c6b88d6f1aca4a049e783311a5e35d45a6c2fd0cee2ec25a4c3770dee1bac39987371bf24abc9fb8d9b06620bf49e78bb10cee37fa54ec129018e02fc065880100ee032436084e906ba02f439a86f30dd61ccc39b84170ba22a349e78773271a198490384891ae6366c25385e70c7237a42338bf8951b017413f80ba90031cd468a915b1a011dce20b87350de61bac3998737279e19843b9915b1ae235d46b28677278d1dce6fc8dff0cee0e9a360c7351ad2456c6de44e98e6a13a48ad8d67263a3402274cd15263a36b21d3c4170de61bac39987372792366a094c7350e721ccc39b83a704360d743608469232e1744094880109d24bbc6dc86d7259646eca00807f0482478c35c826116991b5e39984cb27ca478a274c07d0e6a1ccc24683cf232e37842e885d70912123c10d81210e761ce439b8d97153a4f3c6dc84e9259637c403f824122b609846b78161029a2a32274c20b007a014c22580670ee6226442286d709d12a763998735232e11a4090873b0de61bac39b91e30cc2132c9658df100fe456c9c38161153a2adc54f480182521b041d3835d0e661344264880127ca0a6e03e87350e6612341e783bf005e00942e8848906ba086c1bb87390e6e4f3c8b5920722b617942758261077234246f48bfd16920a6c5f44de9888e11046f44d098e7604840b087371b6e34246b4844126c545ae139807100a6366c6de8de50332082c01e844100ce1dbc45087570f8600545bd80eb05e204646a1480180fa1cd4399848d079e174424481210e761cdc6f5916b271a37fc220915b09d635d40b0936282531cd436085d10bae175429c807d0e6612341e783bf0912123c8cb83a704e605bc0388053015e1e1c3c588a111321dec420882b0f4220046f0803d02522ef49778db928064b2c1208086a807112c27152ef80fa1cd4399848d079e0094244873904fe4edc05d80d522f104a6360807d0e6a1ccc24683cf232e1744244848f077e175429c83a704e601c40b78053015e1e1c45088410f16226441588011bc200f43c488a30eb61dec2eb81991b26005469f81290a9a4bbc6fa844f09c52006029846d0842111c2208de90bca3792360c3a706ba05bc03880530e6a1b042ea85d10a72175c48f88011bda017c9408d4101d6043c3ce87a30f42228444288990f6a1f643d6812f28064cec6fe84cb1bf2456c6b8817f029a0e946898dbb00ee09fc9e2533b851a4ceaa01cd4104e60ddc37b86eb0e6e3664198819905fa08945db921b0d72082c6fe93cf1b7520061d386c106ba11cc400540186ee1cd439987371be236e48ad8d6f07724ffe1d28bee923f1cd42e885d702de014c20b84cd099249549e98df922b62d8c6b88283051a36ec6cc820b074a1d0603592cd02fd1b061d3827302de01c40298735015e1e2c44c87a10e82247c9b08ded25021b046a0491f8e820e9c139807102de014c057878b11321e849e691bb123d4f3639a85d50a72014c9e693fd81d6043a9fdc27f16c5247e39a85d50a720e9c139807102de014c057878b11321e841ae8733177a06646c993cd123e4fe69fa86c6a7ef4abc6a153f580a618d49a9820b26b1247e141891ea79b37dc9408d469b2705bc03893cc923f0ddc37b86eb0e6e2d8c6fb805f25024f141988d4705fa247a3a0c3a704e601c40b78053015e1e2c44c882b0f12228c3ea8787114221041ae87350e6e364c9b085d50ba214e42eb93d30842109c00983c1044a378c3a086a917fe139c2308df8a7a7111c2228dfb0bca37e298bc5d709cd4c2694b8c109b271ccc9848d9327ca37f26c9c3a704e601c40b78053015e1e2c44c882b0f12228c3ea87ab0e6a11d498b828d0baa174429c8421088e11146c95309a6120e9c139807102de014c057878b11321f1c39993d31bfa36646dd93f384164bfa9e9c3a704e601c40b78053015e1e2c44c882b0f12228c3ea87ab04360ddc39a873308ea4f4c93885d5052214e497e8428a62f0e9c139807102de014c057878b113220ac3c488a30faa1eac39a8475262e49c2984c73327e6)))) (q (q (ReplayFast.packedGroup 6 0x4f3c038816f00a602bc3c5889910562fe43c488a3106e1f543d58787114221043b785d10bae1ccc6cb8df71b2634fc2a68df5089e138c24787ed1bda36be03e84888fdb029c03887ed09264d9c688931d1b512fe602984450d912a1e02980af0f0e22843b78067000a4d4a400c0d903191fb60b7807100a6001c23a80671b52081c6be8d828d93105c2108427077e0f148c192bb1bf9120e0298bf8825305bc053807100220f1409a835d27a1029e39b8129014e02f406380c9017e032c3c886c110020a041cc812580ee1fb2053c733014e120c092828b0d922452092c483014e35fc09281290e6a1ccc6ea8db5232e4cec9ae92f91bb5120e0538483024a1cd42e885d50252048439d8737074e2a1c06e8a8d00ee230c0b0812b11652a1e39d8df10a9217ca053c483024a1cd42e885d70baa14e409087330e6e36bc353916924be2a7494b915b0bca2a1c8cb928123e64a0c47880a72666495c9bf80eb26824db4178879d072e22841cf829f8f6a05fa053c6a700e2014c05787870f16228444c876f0f6a1e840538287257e082c14f80631a6a000c08752bf9a6e498e075936c814f1cdc1cc839f014e05fc3604a878dd61bd46cb8d6f1b72157c0b3820b150e498c1de8982a52f01c439a87331b3636f46f893f70416465c0b68df9099e0a7c35d8daca4bf45a424181250e6a175409481210e761bdc3758737074e379414080dd07320e741d691dd065a02ec2ad80771ade34440b0814d116545a66d786a7024a04a439a87331baa45a48cb92f89b5f04a46ee917b1b5d45ae8bd8ddc9b5f04a439a85d50ba2120c9e781250bae14e403887331b2237546da8791232e4a049ec928502ce375c69d8da51bb611cc075819926da1e743d188a1110a1ed43ec817b02560892241c129090646ec6ee84cb1b5e24546da826f1bb536be09487350baa17440928483237637742658d7f09a614e4038873b0e6e09fc6d7839d24560bc418f8d9d1b6717cc2a48da91a7e09d495f4daf8252049424191bb1bba132c9bd8dda8907134c09287350ba2175c2ea853902521cec39b84831bba132c8b48de5153a2cc494085490be64af41438db30daa36bc0b6812d1a66082c5784daf8daa132c0388053015e1e1c3c588a1113221043d084e7177a113c105829f1b5d36ce03881211b16493469b80eb1b664b62598c6f30dd61ccc6cb8db90cc2082c36a8b30a2d34d546ed4de58e6a17442ea873b0dee1bac39b828124560e641ce85f3075a15341964ddb824a1cd42ea8539025201c40298bfd9baa4a0469d80eb02da2bb6057925f021d120e0928733279e120c13386d10c924d641358d96890704a49e781250e6a1ccc8bd8dd50906465c2638dd68907049439a85d5025201c40298d911baa36d410592810a9234ec6ed816d089e4d12092c7350baa14e42e8812900e2014c092848315da46ec6ee891509a236d45fe879104de111c0b38c15815e1e1c3c588a111321dbc4158bf980ca001c2104aed8906049420b812900e2014c39a86f30dd61cdc5fc8ddd0cc2134460b8a9d105622643c580af02ce04b43608c1522b6359431c820b15d9305637584170de619846cd863916911e4639a879097f3120c39a85d102521ccc60a8125090636145fc84cd0e6a174409481210e761ce43998b63016e0a3c1448dd91b6a375c6d2920722b61224686826102c235ac275814d04822a3a6c2c73327352fe624187350ba204a43998bf9182b111c93c8bfd9bb217946ed4bf98906049439a85d50a7201c40298bf9015e1e1c3c588a111321dbc4158421077e001c1e2918300ce36ec1058d9897f304a439a816716c60a3c3c8cdd922b635aa241c1250e6a17442eb85d50a7204a40388053099211142418d7f2376377448a8da51b6a09d436a84e7108a211c44c881910561e4421380af025a3052241c4450992049439a85d10bae175429c812900e2014c4ac8ddd153a2fe409680af17fa120a5fcc6eb082e1bcc3308bf922d5256622284c900a62d8c133828f051236946c88db50332082c3598421077e0f148c18dd68d671ccc41788630f964bf40f54125882e1cd42e885d5025201c402986eb0e6e1bd409292ef04fe1acc1d393fb1bba49545fd82751b3a02bc6c28dd712b237e26c2c6771b093676090873702ce47cc6b5831f073936161e2827f00ba14e4029873b0f121e2c4518899106e20ac23c84210852123c21d84410c6a07ec00e802900622a3406e85f31bca15fc2064bfb9afe1cd42e885d50dd61cdc37a8dad1b4a25662f2839d063e157a359c12504fe1cd42e892ef1afe175429c812900e21cdc2648b631bba1acc6eb8dab24560e7413a8d7105e20c7c0b392bf1a811ace09480530e6a175429c85d10bae049413f844516c6377426484d300e21cec3998737078a1084413882b11422264420878b09ce138c249846f0d6602bc096892917f62a342c28d848d6735fc39982750d66341c4ac8b3381aa2a3254dc63522d10496094807100a64f3c6ee84d11666367460b882b11321e2c0578167024a0e9c6b88d6b0ee70a049de43a78e6a456c9158dd8824b04a49e78ddd09a201c45998d9d00a6305c41588990f1602bc092812d02ce209c450877b02421cec39a87330e6e11a43b984e900fe00dc042846f074e2a6c8ad8160982f134420b87350baa14e42e88053182e) (q (ReplayFast.packedGroup 6 0x14e44ac429f888a048c0388053053e4cf405787870f122284451876f0f561f541d38a9d06ba3644105806a874f01c40298123267a02bc3c5889910561e2445187ab0436029c39a8737246e249409a80e1002203ac21093a51a6d0a7e09183a7053e4f6c1358d90853f0e9c222807100a61ccc0578bfb273a0a2414f4bfb80e21ccc6c4820b25fa2a1a1d3c1231b6a36849ce8289074d2dd66eb867719552a76053807100a61cd439b81351812000c00780670532087a4a3c7350e661cdc91b8dc1180e4dd460549418e6a1ccc6588cab0d6a329a49fd355153a049a477d28504e2362a236c35d15d50e9e091807100a61ccc9ed80af053f4cfc49f4123814e1cd4399829f00ba09fc09183a70da64df45b188ef1bba133c23680dd0176251c35c894091df029c39a873706ba344449393c48da70e9c13f8417099a11b49db93cf24a911b639a8df925de17421d3c7350992132c26391e30ba24cec9778dec82470a7c13f812308da05bc1d38d9c88db048c14f827f1afe017405380710242014c39d87350e661cdc236922b07320e741cf82f1063e2d8c0938b7504ea02bc3c588990f421b4c06e93b7017601dc4a081610cee23bc6b8814d1a252dd66d68d671a6a037407580bb263601dc0a68d068da7014c9e1446d88da048c14f827f00ba029c038805316c64dec057878b11321e846fa8dd91bba03749db9169017511b6091829f04fe01c439a8737082e11b41bb839d05e22d8c09386d301d617545fd853904ea4b62369c46d053e09fc39b839d063e048c6bf80a700e2014c6a18d35276e09d46a080af1af2497c3c4446d82460a7c13f8d7f014e01c4029873516c64dcc05787890f16228c44c8837105611b46e785d125de1b4c9e983c51af249c2236cda51bb237749db8d791bad048e14f827f00ba029c03887350e6e2dd40b7816d1b3a48ac06c8d3b017617542ad807700fa249c6ea8d0d1bae048c2364b7589a60a7c13f8d7f00e21cec39a87371b9648ac1ce82f1063e2dd48dd81270baa174429c8db296eb372c14f827f0e6e0e7418f80a700e2014c39a86eb0e661bd420b844516ea4fec09382750baa1744057855f0bae1e1c2c288a1188e4a5c6244dcb853e09fc02e80a700e2014c39a87331b964dec057878b11321e848dd8df51bba37548cb93c522d32f4c6eb4df584fe35fc02e80a70e6a1ccc39b85d50ba24f349778de506ba301c4938677278a37b26f2c53900a636a42ad93fd1a69372e14f8d7f014e01c40298735088a372c9b980af0f12228c41b8dcf1b4a37746bc85d125de375a6e7c78b113220ac3c488a30f560a7c053807100a61cd42ea85d10a724bbc21086d300224e226e5d3fb053d35e61e2936696eb0a7c13f8737073a0c7c1788399073e0ddc9158d9d23b635fc0298d671b4634d40758b7526361e740a4814d1142341c3b792a700d6084c6bc46d38f1622644158d7f0da636aa6e4c3b3032124fe3c5889910561e2445187ab275a4ebc0948dd6853f1bdc3758737053e0a041cc839d075a0cb449f8de1279e360e140812709a24abc9db928124a924fe14f873705020e641d691dd014e1cd43998de5127e366c06e93b7279e02ec6cc812700f6250433b8d88927f379414f873705020e641d691dd0dd61bdc1ce832d2456029c39a86f322d2049c6c181671ae617542ad80dd1ade198405d8639127d360e14f80a71bca45a4093873705020e641d691dd00e21cd43998df51b0637246e7919701ba372c05d807b128219dc6d1516985022d8a6facde5053e1cdc1408399075a477405380710e6a1bcc3758417279e049c3308d830c72373c49f8df181ba02ea6f2c29f1bc3134c6f24d8385021cdc1ce82f100a609e40578bf78f0e1e2c45088990ede1f1c029820d00c600140f447eda4ba02ba364c27116f50a7e05387350e660a7c3f693cf25f21b249ab47ed8fda0a7c053807100a61cd43c88167279e17549aa86c90a7202bc6ea878b2502226469d87a124c52f4e39a873300f64d444a046c99bba364439a86f30dd61ccc20b9168853f1fb405387350dee1bac399816f0d9217449e785d717ee34448cb928106624dfc99a829f25b60bf45ea86b917a50a7e39a8dff279a456c3ce8d7511420a7a688c7350ba2029c090873b0e6649546f8807d0912481c8ac915b0bca13ac0b08de1270e37d42268aa897ef1cd42e880a702421ccc39b841709a249546ff807d09124edc8ac85e509d609f46f4932117ed1b260b787ed00e2014c9e79355015e1e2c44c882b0f421b2460b8bbd0fda05bc0388053014e4f3c9aa80af0f16226441587a10d92305c3c388a10f6a1dbc39a85d10bae175429c86f70dd6364c9fb915b1a224a041988d2f266a05fa688cd6f02f64d240a4814d1b064a9c68846c98e6a175429c85d100a637fc9e685e527d21b228b4c66117fb18e46528ca90d56329a3f6d1690fda3644053807100a61cd42ea85d1279e14e42eb93551bba2ff439a86f30dd61ccc20b844517f218e433088271952329445092978d56210427352839052497e45188368fdb1fb48b4c4c90996131c9e791e28fdb05bc26980a700e2014c39d87350e6617542e88539279e4d5405787890f16228c44c87ab0faa20dc41587a117f21fb49e68bbd00be465c94085491b264e142f993ef01b2376e03d827d01751fb639a85d50a72) (ReplayFast.packedGroup 6 0x4e7c05a86eb0de6105c33080a70e6a1ccc447863915362502447c0a7024603b4094841700e2014c0578789114620dc3c388a10ede1cd49da91591bfa0f14230895888db105c39a87371b624ba431c8c05070e32a2099c23b08da08da094c6eb0de6105c33087350e66366c5fe8dfe81df03b423a812300e21ccc094888f267a250c09980ef1b2104ce0388053015e1e2445187d50f560e9c09180a70e6a1cdc1ae8927026a04cc0078149043e08f4120823f16461ccc9fc494381da11d40388123111e4cf4094873301de366a447c0ed08ea04a44478dd527b23692447c94301da11d409483a7024601c4029826d015e1e2c44c87c7111e342c6c48bfb087601c402980af0f12228c41b8123014e1ccc36686c7016a4fd454ec4f70026483223ac16f02ce1e42094c12908ea048c99e83a7014e01c402987350e6e02bc3c488a30f561f5454e8d9106ba249c09a8133001e052410f823d048208fc591cd05255235da54ec78b11321f1c029873327e511d61d380ed014e1cd439b8d9b08ea3762094c3a7014e01c402987350e66250c9cc8d851b4a05bc0578bfb0f1210ec22088a31b4e1eac41b915902521b349e880b512b311dc4a3c48f09ed250e1d380ed0e661cdc6cd8dad1bb209dc03d8289047608dc0b7846d832608f454e43a781da048c05387350e6636f41d3846d1b82229414f88f11b4219dc52748f1850e4e7a452c9151b16370439a86f30dd61ce43998737082e18e43308ca5180a2c7c10388a5043619dc10e8dbb16c2481c13048a59b420a1c5bb446da2f60e9e09180a700e2014c6da816f08da370413d80af0f121e2c45188990f561f5441b87a1074e36e414f88a51afe4e0c6d048a59b6a05bc4528d8a874f048c6da816f00e2014c2368dc104f602bc3c58899105603b46de873511e235fc6d083a7088e4fac6df48f1982e3702236c73327ca048c6da816f00e2014c9ed80af0f12228c3d581231b6a05bc0538071273248dc09a80e51a4103b609180a70e6a1bdc37587330e6e03b426484cb098e478c36b917b053e11b48cb92811bae366447893d488db132c26484c723c6029c39a87371b2e37546f6820b273a11b455048f1866235041ae82fd175911d6105846c853f1cd4399921481db048c053873501da11d448a8127053e1b545918679842a082c4788d8e853f0a7c09180ed08ea24540938b31127e01c409080531b1619e40579281249919e602987330e6e1e243c588a3113220dc3e386791b4201ec143823b073a2ddc0c982f1040e07a233cc7330e6a465c6dd80a700e219dc9b3847b19560f0c26e8db708ae311a23ac0ed053e029c03880530e6a1cdc4a186791afe4dcc5ba816f015e1e2c44c87a108ea1b54604835d1bca175223ac0ed0cf235fc9b9807100a6029c14f894316ea05bc0578789114620dc3ea87ab0f0e22843b781210e6a1cdc23a4679928603b414f80a70e6a251c4ac816f02da19e24acc0ed26aa250c14f80a700e2014c3998737194e37746c88b750daa2564105807b0c6a4adc9a9823d25e1329e076935500e2014c057878b11321e843c388a10fce250c14f80a70e6a1cdc65386d5196230241be82ab04162ef2653cca700f603b49aa807100a602bc3c388a10ede029c14f8943128e017c8f18d9f0416345c033843b089e112c7008deb079a10c46cec5390aa2364c6a34d1780e2014c0578789114620dc3d580a7006a001c0018005006e11dc0988a9d1a2e123c0a4823d0139329e076935500e2014c057878b11321e843c488a3106e1f543d587330e6a029c14f8943128e465c2ea8bbd279a4fbc2ad85391b264e125bac7350e6637746ea8da50daa465c5ba4a9d80e2014c057878b11321f1c053820b23da07a4178933488eb478c6d8932108ea2a7460484dd08ed251e37986eb1bee19844ac4943824603b414f80a700e2014c6da8db91b82251c0b7827b00f6354c0578d8b0f1622643d088a58e6a17542ad8539265903b68bd91bb053e1cd4076816f02da375433cd2611a7503b614f8679024601c439980ed1baa36449ec826b1b4a03be0cc93f881db0a7c33c86a70246029c03880530e6a1ccc39b826d015e1e2445187ab114a0d746038c0b026a003c07780ed128630142fd870f17f318ec9a78874928719249fa8d96914b048c0388053053e19e413680af0f1622643e3888f1b522fec02f86490876112c21983cd1b4d223e399828927b21b4431a93d68cf31a9c09180a700e2014c39a87330e6e36d46dc816f232e4f646dd933b1b4248dc6c593db0332301c60593f5015e19e460287890e1e228c31d87ab10ea04d445280ef01da223a14fc123014e1cd437986eb0e66105c14f8943122a049c33089591282362c31c8a9ba32a32924a1c123053e111405380530e6a2fe46bf8947128605bc6ee85d50ba21b544ac85390bae2a6a4a1c29f17f235fc9b980a70246251c222807100a61cd439980af0f0e1e2445088a3108220dc6538ddd1b4a1b546bc894309ca4dbc6eb4ca7853e2fe46bf937300e2014c057878911461f543d58787114221043b780a70246251c2228ca706ba2a72653c7351b621b5427385d70ba12fe6091829f082e029c03880530de61bac9aa866117f202bc0b78ddd12b236d25fcc7350f16226441592c517f1256636a8940853f1ccc93c812323761cd414f816f0baa))) (q (ReplayFast.packedGroup 6 0x4c6c6b348f1814e1b8c6af8d63276e4b0a452c0531a8e19e46cf476b82e2351c6a086c18cee34d233cc2fd021913a613b8d8888db01e49148147004211b405d4475814e031c05f80cb1ae6345491f8d5e88db035406c816485371084092d2330edd03be05387350e661cdc6aa8da500f249f40a340ed80a601d43b593ac814f1cd439980a701da02f406380c9019603bc09293ab1ad236f403b9207274e0a6c09388a51b7223c46d086771642018422d8c4685370a3c9119240824b03bc07680bf018e02f439b828124560e640928d0081df03b406580c701de1e42091cd911bba1cd437986eb0e6619846ea8639194903be07780ed0192032c06386c101da02fc06580c709d103be1ae80a70e6a1cdc4f440ed814e048c07780ad01da0a6c0938915074e19e426892db11e24ddc1058474853745ec076412986ee45aa076c0ef0246029c39a87330e6e04a414d83a70cf203b41ae8c0718161ae48ad83b91aea0e945f640ed81de0a6c07687350e664be46ee919709a2344214dd1bb1286249c09480ef015602b402987350536247c6c88dd5041617542ad85391a7603ac9b6879d0f462284442876f0f92018c944803d0c6a11b248fc29b1286249c0948123014e1cd437b86eb0e6e0d748ad83b9127e2fb419883a5250235ba14dc943025203bc07680a702421cec39a8733099a0a6c6eb85d10f22456c03e920722b212242f284eb02c234346f4814d15510a6e07780ed0536247a4a1c12901da029c39a86f70dd61cdc6ec91bb06ba366c4a193f7255e0bf41988bac928703bc8dd80ed099a0a6c6fc4927a376048c6da80ed1b7a04a405387350dee1bac4938db922b64a041dc8331127f4cd45dd492781de03b409184cd053636ea094c0ef01da048c05387350dee1bac3998129074e19e444784d1099e4ddc03d8d5322b634441dc9333232e4a041988dd7074a2eea447c7351bba36c403d8d5322b6367c1dc8d7504160e9457c467981de03b439a87331bfe13442678d11232e37e21d3d2571b8104a607781191b4a04a4685846927a904a655093dc82334e749ec93de81df048c05383a701de04a40938915127e046433c847580a61cd437986eb0e661cdc5758b2716421ad410e86770d562c7c5b791970cc1046609180ef0252245449f8127074e03b405380710242014c39a86f30dd61ccc08c88f11b12082c5938b210d6a1aac58f8661082e342c940924b015e4a9495b41199b5a0a1c08c4129a2f603ba08cc737073a0bc41cc839f00a61ccc6d6807b1aa6482411d8d9b047a064c105826b232503be1d380ed0246029c03880530e6a1ccc23a80ef1afe4d74057878911461eac3ea8837023204a444789271bb237746ea91971bae2f4c33b936708f60044009848f026208840a4823d0482343406b809a924f4d7423a80710e6a1ccc39b835d180e04d400780e501d6087c12092cb1a564e1433b92811bd9223e094811901da11d40388053074e048c0778d7f26ba02bc3c488a3106e1e1c450877b014e1cd4399888f1bb237746bc8dd700fa481c9e08d0c911f04a408c80ed08ea01c402983a7024603bc6bf935d015e1e2c44c882b0f12228c3d580a70e6a1ccc39b835d180e302c09a801101ca34ac35a93f082530464076847500e2014c1d3812301de35fc9ae80af0f0e22843f380a71b6204a4447492580ba116c9c8488f9b4a4d7439a8733076a368c1d08215184e30ac35582aa825303bc6bf80ed1b5a369423a83a702464d740538735025204ce99a8bbb22b60ee2094cd7f00e21cd417883131a6a175407593ec823346ec077c0ed08ea0e9c053807100a61cd439980ef26aa02bc3c387890f16228445188990fce1eac3ea88370f8e04a409981191bb237546c88ddd232e082c6eb928926ce18d41e1846da2be374a08cc0a701da4d5423a80710e6a1ccc39b835d180e04d4007821f04824b2c08c92dd1b3d0466076847500e2029c1ae813501c21cdc39a89251816014c1058b7b25120bc44ac8119271504ce09480ed08ea01c402980ef26aa02bc3c388a10ede0e9c09180a70e6a1ccc0998dd91baa36446d2805f232e4e7c1058dd7016a11b48af8dd3007a019c21d844d268610da236c0af0f12228c41b863526a6116c54e4133825203b423a807100a603bc9aa80af0f1622643d08bbd025203b423a807100a603bc9aa80af0f0e22843f383a7014e1cd4105888f124e01ec099846d017218d44a18b2712b31cd439987370d6a1abc603837d0555250e1d3820b00e2014c057878711421dbc8f18df71a2e457c0338deb0876113421b8d9d1c01249e09480ef1b62342c23493ee911f1cd43998dad1bfe11b431a92ab128111b603d80af0f0e22843f387330e6e1fb49a982f103264cd411c823d054904ce03d83a70e661cdc099412981da11d4038805301de4d54057878b11321f1c3c488a30f560e9c20b812908da0d746c88ddd041618e4944446d8dd61bcc33080a700e21cd43998737180e302c09a8c0501ca1ad469541298dd603bc37984170cc24d540768475074e029c03880530e6a1ccc39b81291b2236946ee820b00f618e465293531952064c3558239047a4ada094c0ed01de11d4038805326aa02bc3c58899105604a460b8d9e8253029c09180ed01de04a437586f3082e198423a807100a64d54057878b11321f1c1d3820b08da) (q (ReplayFast.packedGroup 6 0x2a1c3b3800b03d50e263998735232e029c029939d230600bc1e791cb1aae35446ad8d4d1a9e00f422080c90416019c3b788a10f864bfa099c0a70dc604cc1d38d7f127e47bc3b58133074e35fc49f87350e6e01e40a380e1005e03bc57c91ef014e1b8c23a93370712014c33c91e31bda35046938dab007201cc21880af0dae1ae46fc915b07724ccc1d28a068863017402987870f16228444c876f0f4210c233cc133074e35fc49f87350e6e01e40a380e1005e03bc57c91ef014e1b8c23a93370712014c03a8679015e133c23984c71bfe456c1dc8d75074a27e233cc0a70dc635fc359805d00a61e1c3c588a111321dbc3d086790cee36a468f803908630194087843b0a7210c233cc78b11321e843c388a10ede01740298d2b1bee00e4032810f087614e43288434874f0e2409980ef0e761cd439c935515d647bc1d3817102d634dc6a38d411a5e456c91f8d43098233fc36a8493144d0e9e077813307124d545758af923de0e9c591829e874f04cc9aa80ef07122bac8f786f70dd60cc405386e312b2086c33c83a7099e11cc263888f1bfd19e697a823d00ea1cd439b8079028e0384914814915f247bc02980af0f0e1e2c45088990ef61dbc3d088a50cf22a7499c80831a0a018c12791fc953b01d402980af0f1622643e3878711421f9c3bd823d014e1b8c10582a723da1aa499a935303de11bc002819505fa021c698824f19fd19e60298d370cf2362a4acc7350e6e01e40a380e1005e0084914814923de256454e4aeb814e358c6a88d5d1ab6353403a84cf15d605c49408d2c95d7032402980af0f0e22843b780c9014e260468d4389826603bc05386e3071235fc49f91ef15f21dac49f8735266e105c92a805315d636ac6938073007202bc3c388a10ede01949e985d095d71cd439b8079028e03848f79337014e1b8c02980750d6602bc3c589e991321e843d1d3930ba91b061d281788d671b046a344759b76368433b8dc08713105c09980ef26aa0e248f78b2101de04cc9aa83890e6a1bdc37591ef06622be420b92550dea17542e8855f0b0a17944f4844527a637fc6cd80751a050e2620b86eb0de6198492a80a70e6a358c6a88d5d1a9a18e423a816b1a92456c6af8b490daa0e24664447580ea029c6a880c91a0504ce8dd86b301de1cd457591ef24522be40a48b61051204cc052817102d62c8469b8d191a6a34bc2ea8549007248fc8ad8d4519fe4fdc120844f174d04ce07786b315d601e48f78af90e6a1cdc0a38b61051203849ed80530baa14e423a8d891a663664039810f0f3a1e8c45088850ede1e3409980ae88eb1ccc36387350baa14e407786b315d601e48f78af90e6e051c5b0828901c24f6c029863516ea082c593928900e606643e593f510c61ddc3d281331a820bf408a41338dee1bac19880ef014e1b8c39a84c708e604cc23a4b7581de4d625b0d3db0e661b4432493591b2e2c84598d3e31a7d2c9e9f08d3495d74f6c05387351aa2356c6a680c9041617542ad8d2d02e24f82359d1bb082e1acc8f78b2101de2be49ed8b6305122bac6dd8b239b324f8c6a04b218e6a1bac37a817102d634bc2ea85d1163f179c2af4af9818e032493493aa95d70f14266807527b61cd439b8079028e03848f78053015e1e1c3c4878b1142228c44c876f0eb61e843e38aa115d634cc96b810e95d71cd439b8079028e03848f780530332005401c8d211a32082c17e8b7a9543368468f89811b111ace0538d5d23760f1426680ef014e354413687350dee1bac6a6820b16c60a246a781990baa17443598d610a9a17942c285e71a5a0cc46af83b91a920bf422283a517711ace39a85d50a72014c22386b3084123c632581fa8a0b4cf49ae8da088eb11d46cd8d29130236f2077c0a70dc61cd43998737279e14146aa8ddd00f2051c01780ef0cee207e2468dd681df1414077827d1b4914169e7873b0e6a1ce439985051afe09fc23688f1127e134c03e8489091a4ee45464505814e1cd439987370a0a207c03e9197153712346ad802f028d207e28293cf26aa029c37180530e6a1cdc40f807923de48a40a3846d0292008401780e104fa175429c8a9d154219dc6cc8ded1a82349c0cc854905fa00e46fd81110f3a1e8c45088850f261f2408081f10a4218d454d8de2954347bc6d58d3502e2256254ec7350baa014c6a38d2b1b62367c6fb817105fa00e40cc8549114a38043ce87a3114222143c987c9020207c429086351bd62a6e22b843292b31cd439b8079028e03848f780a70dc6014c03a84cf0cee362469a82fd021a1e8c442878d015e031c05f8d67247e341a40fc0a71ab624fc02f807b277d14169e79355014e014c39a87330e6e175429c895908d201f4244848d091e00c401783bf079e472c6ab8d631a9a4acc01e844109a210a44138829105e22844518863103e1d6c3e583f307e22e9405386e30bf2014c9298d4f03324a249768015040e0bfc17c85052559256639a85d50a72174420b93cf26aa029c37186f70dd61bd44a191ef08da0cc42af827d0bca16142f3847512b227a422293d30cee36b24f4c7371392286c1c389e092b347bc0298d471b3e35d417e932a9287105c92a80a700a6358c6a68d5d127e18e41e28d7d0852352c4178195040e218c3e581ea88db1cec39a873708d924fe053936a924f01cc96c491f9a6a) (ReplayFast.packedGroup 6 0x2fbc5f6846f08e62fac6c984b109d633646758be9250210fc67746b982461ada33cc0570e761ce413081610cf21adc053873719ba2d1c66846b7814e339233cc16f00e21cd43998da11a0e359c0a680c3074a05f45528aa30f7611cc4f644e98f1a02ba10fc123043d123626392d4843f4f6c0b78071014e33846798ce319ca015c06884c706ba066405787890f1a228c44287ab0faa205410f823d048208fc6688cdf00ee012424680d319aa02540728149025d12360b780a70e761cd466e83a50ba217549a385f305fa153466c4475802a11d40414123824612260538cda8247048c218c0a719d1048e03893cf0e6e048c399807b04fa08ec0118237047a4c746be816f1be2029c67880a719f2133c6708057086111d69bc877e8863029c6708cf319be334413b804109260314099d299010d048e37986eb0e661cdc09993cf08da05bc0b68dd71b2236946ee8d3b250219dc3308dd5024618e40968c0e8267029c21893cf08da0a6c67486f70dd60cc409987350e661cdc1ae84751b3235046fe8057033203ac17e8bb717621ad40f885d50f9614e443187a5022911d637b86eb06620d7405387330e6e338466c8b4d19f110c614d93cf086211b69b488da8863029c37986eb0e661cdc6708ce919e233e41ae8677250219849e38cee8713029c66e80cf19e50a6e0538ce2826704cc13982711b2104ce2748da481df0a0c15b40a78e6e03bc09980a705160e7418f829b245611b48f9429b814e1adc07740a78e6a1ccc39b838900fa10c41c4807d01de029c39a87330e6e0a6c6a78287047600c4246429b8536029c6a88d4d04161ccc39a8389232e356c23481330156027c05480ef0dc6014c37986eb0912049c33092b3240a2b2c9448d870ece481c2228d5e871303bc39a87330e6e0e2403c8147005a49d439a8737071201e40a3801b005a47bc14d80ef014e1b8c244812708ea19e491f8d8703ba1d840e882d90d7219dc1208d128d731cd439b8079028e03849148149053604cc04f8d1f154200e492146b3910a1e6233cc133014e1b8c8e7867716950e2614d8133013e02a407780a700a61ccc39b8d4d1aa2082c1c4807b24120a1c11d823d07320e740c988ec871303bc3999279127d0a6e099809f015203bc05387350dee1bac39b82810d660e641ce83ad065a47bc9408d5b279e4b144a1413381de04cc14d83890cf21ade8dd89148cf304cc14d83890cf204cc077829b07120a2c9db8737073a0c7c1788d7f0e661cd48cb80a700a6356c9298d4f1a5a357c36984450d6e02bc13a86cd1ac51ade02987870f16228444c876f0f4249cc032429b81de031c065829b0ee62be21c4c13300fa1cd43998737086204cc35987330e6a465c07780a700a61bcc3758d4d1ab63544105826b0712049c33084d10c724d6c48586ba8d671ccc39a919700fa03bc05380530dee1bac39b828107320e749db83ad05e20cb408291ef1a7235346ad8d5f041a1114035876f11421f0c617827104f2353c9ce8d62826703bc099873705160e7418783991afe017435b807924521acc23686b78e661b3449f46b3877a060c05d467981de0a2c236413381de1bdc3758133053647bc57c829f96a64c9c1d6832c8537032406380ef014e4c1c6a4413381de1cd437b86eb0e661cdc099826707320e741cf82f1053601e48f79229028e4af41968149005a03841d6823b11de247a14dc0a71a9a09ac13c8d51279e358a099c0ef0e6a1ccc39b829b00f2051c0169275053e04cc07780a70dc6014c39b8489024e11d426884cf25b61adc35686b91a16082c579821d16dd12268bd80ee853f0a6c077829f050e122403980751b55122605386e3026603bc14d829f050e0a3c23a812700a602bc3c388a10ede2a8433b93b31b310a7e39a873700f2051c070802d245205248f780ef00a61ccc1cc839d257a08ec1cf82f1123e01cc05787870f16228444c87b50f4205e40868d2e853704cc0778377014e35446ae8d4d0536133c8b5429b8416029c6ae807501de014c39b80af0d761e2c49f8d4f11320a3c3e392b5073904ce07780a700a61bdc375873705020e641ce83ad05e20cb408291ef1a7235746a6807517ee02bc6f08b631b0503be05387350e661cdc0998d5500f2051c017881f014e04cc37180ef1b2235fc6d2867723763772077c075014e04cc9818d551a4648a40a480ef15f24b8c6da89810ee2228c3be829b02d235ac3c8923f1a1a124c042429b81de04cc6da80a72606355439a873700f2051c6918af913021dbc450879d01c2014c3d1413381de029c02987350e6604cc03e9197053635fc28291bb053e027c055816b0baa17448c18489164214e41df83cf091e47bc2a68d511ab6358c6a48de90bd210846af882722ce19e214fc7330e6a465c03e80a70e6e2a6c399873500fa1cdc218829e8cf311141d3c6d509c90a7e05380530e6a35449298d6301921344057878b113220ac8c183bf079e355c22093e685371ccc39a8133232e03bc0538053053e027c05585d523062c8429c83bf079e47bc2a68d571aa2356c6a68de9007a082c14d8066853f03bc9ed87330e6a04cc8cb8469014e0e9c14f8d5b1b2e03248f78b30874f03bc09987330e6a01f439b83a70863051c017848c874f4f6c1c48469014e014c6b18d511a9a4acc26880c90416460c1e78d570882))))) (q (q (q (ReplayFast.packedGroup 6 0x1b821e5c81d079500563b480148ebf1d7c00a475b8eb600523abc75700291f2e06380530f9525661ae816f04e60e2a4a1c05302ce0324105803902961f2a364c0570d912506075805524791f1e0b387c6927f01748ea49238b8a46f248fc71d2389245603d91a6921701ec8d448f381b645d204ec0770139026603b809885db1c1c17648f180ba45320fcc05d03f1121e03e8486891701f424546918e661a42100c05d040107f602e81fc83f701740fd41ff80ba07fa11dc07b047508ce03d8232846b01ec11a423780f608da477c07b22a108e603d823886df1cdc1b745318e0a14c234ac7330d2916ce39a85b28867017c219411f80b6047a04bc077012d025603b8094813701dc04d411d80b6047208dc05b023518ce38186328a6f1c1429b45338e0a14ca297c7050a5d14d638285348d271ccc34946978e661a5a347c7330d1d0bae38382ea85df1c1c17742e98e0e0ba2398c7010e610dd639b837486e31cdc1b8436d8e6e0db2476c0792295050603c8140827f01e409f414580f2051221ac05f086910de02f8436828711a40a148db814e2dc2452c3d52309223e02e9146907b029c67b4837814e33ca415c0a719dd209e0538cea903f029c6734817814e338240ac0a719bd1f9e0538cd88fc7029c66a47d5814e33423e9c7d304411f2e66380628f8f01c4072814b025d1d062ec844f0e811f0e30880328f5f12c427b47ab8d361cfa3d4c88b0fc51e8e06489808f4312d42f7479d8d46097a3c8c791029a052c77b479984da03341d282a48ef701cc0b7835d0ef604ba3c8cf29029e3e5a3c6c5e90b991e2e3a8817e8f1318bc20747878bce06320c7c5e7031d10e602f84388ed7082c3b5477b8ef608923bec72f0b311dee98c87ae8ee7218c40b476b8192486a3b0c27700ae05bc9a3876116f50a7e104829e8ecb0bdc90d47618f8e2264409429f841a3a920a1c0450dee1bac0a191ef053d123624688da8daf029c66c8ce705ee3382246c7350e6612343b0873302561b5a3b0c7330e6e342236bcabb156e2ae2246ccad12821abc652446d903220f20a1c737008a0a04236839923ba050c03d9209055e02ea0a1c045050211b48ee8143091a01dc06a80ba891b011491580a719ba336c140873b0e721ccc0b08cd1029a23cc6f88cf30982124c558446d808a0a0439b9224828f22843d44143814e11b2091c06f018609140208082823300543b287ca808b011408c80a7024633c467480752452052491f91ef014e1cd46728cd925d6334466a826d00aa05c401f814301061df44518789091a456c6794143814e08f412092f519c5048e0538ce9008a04648f780a719ca4b2466c8cdd02e20e9466a80e3014e47bc66c80550e6a48a40a4817913d21ee2086c0e302190116091827f00ba04648f780790e6a1bdc3758737008a03640a3802d23aa45b41954045814e33a408c91ef02421bdc37580450656050c1ab40458246017408c804525e647520a1c1231afe029c6788ce327f619dc67c4045824609fc02e8119014e33c49fd8cf9008a02be03c8df0808b029c6bf8ce30cee133c13991ef19b2015466e816b00ea09fc02e8cf3071202bc3c488a30faa20dc0228143047a0884009819708f2337c249930d19a101163c488a30eb6029c8f78cd900aa01d403c87350e6e0d349e28147199633bc0708cdf078a33540cb8045002911b66718677279e33e210fc75302fd048e08c91ef0dee1bac198812106ae01e405387330e6e33c49e78cf90cee338c13e92f30475046608c8d7f024646ec23641238862048c10f81191afe46ec0538ce519e21cd467c915b0dad1b4e02e88f08d7300c4209421f814e33a435c83b9023235fc3998737043e36ec6b88dab074a0d745fa8bef23761b4c6fe421f82321ae41dc821e8dc7067c0ea421f9afe029c67291bb043d1ae60538ce90247048c0bec0a719e1048e08c81231afe029c67c936119c5048e9fd8119891210c40538cf1014e3384038816f02464f6c08c86b90e6a456c3718679099e05f435b876100ae133c39a915b014e1bdc375873724a233cc05786d50f162264415876b01a61dcc1988cd905fa2ecc1be8be48ee7029c39a915b19e6015c267928119de06441e286390846179c2218cf68ed7029c679873b0e721cdc66884c1092630041be8c728dc71cd48ad93db02de01c41cf8679099e1b8c35b876180f6029c399873719c249446798057015e1b5492c8787047a228411c87e703424b9c15546e38cf21cd48ad86b70daf029c399873719c633cc1ae867725151ae605386b919e11b4e3558bf08d73048c08c86b70d721aee0538cdc8d734f6c0538ce10cf205bc03880cd00ae133c057878b113220ac05387350baa14e46c98cd925024a1c6774679814e33e210fc0a70e661cdc67c8ce319ba19dc1ae93fe82331ce40918733043e01ec1448737046e08ec0d082650232034c239c02301750466091821f0e6601ec1448737046e08ec0d0823d04364f6c0b78071014e046467280a719c2337496492e700ae0e948f6421f814e33c40bec735043e456c09193db02de01c439a87330e6e0ee433c8d891b1635941ae83a5019a248c5f78bed08e602bc3c385d11142175c3da817d0296347233cc1230772087c9ed87350ba217542eb85390cf20a6c1ae86b90bca029c39a87330e6e337467b92c9074a) (q (ReplayFast.packedGroup 6 0x100c29a4dcf8a1a14ca6e5c50d0a613706302868e9b7f061c1db4dbd850e0e626ddc6090c0e00ca6dcc28f0d9536de07e81529b6b08ac3484db384560db21b1c2bf06c536c60d082348cff17e433f45a38a02168a6d6c28706d20e726d5c057105e4a448ff9295001607aa6d4c07701a602ea6d3c01b03a136962dc85b29b470f3422a91849a0f05e468380829b43012c04b4d9f9b5e480c1e791789b3b4ae44144d9b819602fc0648f4a9b33108c09280668b5b15542fe85ad030a17326cbc0db0175364e0a880829b2309b41d2838a9b171c1c38181d69b13182c3474d8584da0e9498287730715360e2e081649afb00f422084231af304940324d779aea444422691089aeb1104223910c9ae73d9431c8f5c9ae316d42df81410036025a6b7c0f1027d2aee35184c28bfb16b4476450382e20bf4936436184162aec138819900a601cc01c87a301c61dbc3b8875724721d8c8ec86c9253a089438b82f705f60bf42fe87e906c2040c4078503110135ae317840f0826118c2db853099e71f5c94884270c6a18e46794d6983a6075416482ea9acf0f3466f4b5384e206645a94d65818a010c24b80869a031a646804bb7847e065c5db4d6180e2015c13b816f23991f0e2328ab08cb3037415a46138c261f0a329c6530cb21bfa6afc6150dfd355e2e2873e9aab0f641eb86fe9aa720c42104d51a42e07aa6a5c5f109e5352614083ad1a69351e1e9840c9a8b116421b4bbd84b22ef26a1c3b11a69350614080d907620ac269fc1952692485c0f44d3b858a0ba269cc4971a6f148450e4d3581ba0ada699c457086534c62658f649a5f0a0415a4d2d804e30b2695c0370896125c694c0651a4f2e140424d2385e230b2690c2830569347e12b873e9a270ec406c8d129a3b09d494a4d1b85024c7a68cc05b0175345e1ae816f025d34561d882b69a270a0415b4d11850237c2686c60b0d2920162c0850d1009342e1e084209a1320643e64d07a5721eda682c3d30821340e17b8940903b0c8c18d86fe87970f2c40e4d018c0a1a5267fc7970efd33e63ba87770f761fbc0bf8751055533de966817a97772eec3644cf3981e3b62678c147026133be31386fe969b4ac43cb9267169a0192675c03700c533a624b808499cf1d540bc4ce58b8614c2671c24116a533862f4819099bf156c8c24cdd8062075a66dc5d902f5336622b918499ab0b9c0eb4cd1821e48740f847a181a61e82665c62f19931cbc3394cc78c6a19c2653c86527021dbc4188ca6995b113c0354cab834a0752654c72f0b2d329e033800708413296380873e988f1fa407f4c2f821e49243c94c2790ca479260bc8652751303e14786ce981714840804c098992132c7668ed900be2e9a603c54d023d30161e684389803090470b4bfd85e24b625fdc19924721d8c0f4822505e20d6c1ca4bf781921e8c03180371ded2fd629c863508712fc60d281d897df4ac40334aeb8192113c5754bed85b20bc41aa4beb8782108a5e9c5ef03212ef625a809897771f244048346976f09a493782209767171c0af4bb1879a115c2084bad851e0e6a5d3c28f01752e96317841090ab21544464b7b8072059c03288990eea0b643dd91e706a92dde22b8a9a96eb0d6c1cf839496e74ac40354b7181ae12c404c4b6f879a10425b1c7db04412d8634e826096a7020c98882208fa701cc11f81970fa52d360808565021d2d2e153875305492d2606d818c968f020c598caa30efd2c9e0ad873e96472c8439f43d387a60f4437f4b218092096c25c809895f3018c90c894095d71b5426584e495971ff43f94abb819209a401d823f032e088455187d69573096c39f4ab781b613d2197c32f02352ac639786708f4313ec3d084f6865f1c941944327864e1bc41974aa5a51e108a551d2b100c51d0602987408fa709a43e9413380de04ca550c05726a51fb602b87ec953b030494d4a9b80be4622076c4cd01d91d9e02c876693db05a4923477b84e61dea4f4c07316e526060659402914f01d49b348a380ea35e2450c2771b25227e02c92ec91330394960489780de2e9a44ac737233d04360b4810c9127017c6f8489182d24db2445c1692681222626493ae8f1f01bc3c7488784e24a8a442c0b52441019e029806680c7014c031406980a601a2032c05300c901ae029806a825f01c409741e980ae07a2043c06f010d08860398220826301c4098413580e204d2212c0590849108e02c8422810701bc041447980ea11e2210c059084110a602c8428884f016421341ed80ae07b20f8c05703e107ae02b81ea83df015c0f7411580aa0452087c055021d044602a811082270154089447780ea11da23dc07508f502160378084844b01cc112447d80ea11f2111c0730445220644f889090ef227c43b486b913e21aa3afc8990ebd1e5e44c879690cb22849af475791421d5a41ac8a11101206e45088348ff7206c3fd47e590361f923e8c81b0fa12186432886090ab219442a485190ca21423d9c8650f650f2e44583ca90ff222c43f4879911621e241fc88b107d21b6445886c8ed3229c3b4487d914e21f2439c8a710e5206640c888890b7206442d48479032211a412c8191049218e431888690b3221442c4809910a20223ddc8850f751d6e451875a9043228c41047c191461f02370c8970dc1223644a86e0903b224c3704769911a) (ReplayFast.packedGroup 6 0x34b405b807d00ee01ec03c893101023c0410e89571a0224dc4a2812b1e1e3bfc17a839d1e2124de4a88931016e01dc01580191eee24dc209839d12ba0fbc1c38f549e0334b405b807700f63cf478082f5073a3cfa808c1b90c41403605b900b805207e27b1c5871ec5401627585f29e3f01f403d8d0100ee00ac00c869b1e3d38061c38e009fe721442914fcf8b8e13027c7c6cf0d2d3dee7c78f7b029a3bba791cfcf11c2239278fc4c3098213ac2084f0d9e1a3c8c1ae8f1e91c31d2c4704fed90da1fda7ebc2bd05bd3f5603b80791fa930062de8c009f1b218c9824f6b9f1205347734f1f80ee01e47b58f229e1b01ec7868f1f029a053c7c64f1f9e1a01dc03d8eeb02963c7a7eac5c1030e05827e7cfcf1f22061c46b467b88de19ea46bc8d71fa71d444704fcf8052009c1a982d71a5a00ac7e78b771eee17525bbc5830e0214346e5871d1b9e157c39d8b769eef01f403c85b71eed3f3e1a988cf1f9e2302467c8b3117a03f44674fcf91663f3c4614fd188b610ca7e7c0b7005207e41ce88b911d20e1c7db8f231c5e082c1d98fce9f97087423790ef20160bf48574fc98a4a3f1e16f8fc38ff6214a7c8c07700f205727bbc50f0b653dae7bb82fd1ed63fcc0a88efe8c83190437f4f7780ee01e48148f7502a23c2a79dc1b91bf13c3603b807b00f23c3481581511eed3cde2fc861a9e4701dc03c8f3b1e6e3e440a78f229e773cec8174fbd8e0e1cfa7bec4fb09813da601b8065170a1e3a7b1c71d0e613cee7be81511e213cde0a5814d1de13cae0a78f2a9e630a140d381fa9e0f48649364edf84fe3a92589c04b01312c065898b0f07d22c0276ac1ad035e1bfa769c6ff035e0dca766c07304d24c12752c19f03f53a7626683c508524a0c23e43d187a21434209866508193a5e2f385d29d27015c0ca87569a670f346994e5381b20ecc1584e45899e0f1431c84289c3b18e42134e1781d62bb20dfc207032a06fa706c0d504960262702c369027d366e252873e9af30ecc1594d7381b202ea69cd11f089644a269bcfdd08963f62698c27d0569341613e824919e706841194ce387660ebc8834ce18e961d0c62d4c318e9e33843a28749186133866678753186930ce3a18a3a8e9f1d2c3a1874f186530262e08c018afe372a5fbc5f90c3d2d4e0268d048db3467c05d807906e511d624984911de500561ac81910e3a161c1cb8731239a37ac38e83970e6e06440c585c10e021cfc1ad85870e4e175c29c837300f2055c09d8137185a0e6c05c826705160a0414780150abe1be428b85e90cc21a1490184750db23a8c7478e7f1d563a9431c867714d11b6629c8d9b14021b6401c8b53223243a433b911296a72d4c223844f221d2d4e2bd8ce300c91b667e98fd70cee3f1223ac1910bd20e6c14782810516099c2eb818b0292280423a8d9b16a61b6486e90af21aa3ef46048f368db3082c36c8bf703321dbc3b1923913564a741208d7296a71c9c5a9867719c2082c6008fed1ec644fc8a080390482113c44b4c0199e6450c7b48445006e3002679c4470af6338c0354ce1a1c63f0c86d8f3b1813111c01c8c018482225a5a9c6d91e6242b48588037078a133422387959af2108236cc7270db243d47e390f7089e1e5236cc20b0e4e1b6487d8fcb088e1e5669887a28db318e44c744758f2a1b6423a8e9d1cfa3a6474a86d50c7229aa23ac05500ea19dc70e8ed31d1a38ec061803f04820f140cc80e308e91e5674b8ed5181230047668ed71d0e110c67991688db3391433b8e528d0b1a5c34d8484802b1c740c885870e6230b40c585c10e021cfc39385d7029214e467085550dfe14c4321862307b20d5421982d905da10ec22b81a50066185401a86750d0a1a6c00a8d9b16a634dc36c80e301fe1e5403246d98db23c1c76f900c8db334c436c4d379a6e3bec76f8fc89a6f4014698c57b19c7216c3bc4b539b362d4c7ea8fd11a563bb25a9c0650ee21dd48ec885901fe15ec0719010802b00547088ea71c563aa47528ea1092634da00acce316a634e470c8e171a62383c7028e0d1c2601d424883c308f20154071819908da005269ccedf1d2634e474c4edf8186090404193110445338e7018e291c4e030c0cc8ce296a7386c7458edf1d363b5c061803f048219dc5a950058192018c032820b089a3ee236cc039019201943d1844d20090c2606d80d31df10c0e18186d9061147361638354a38b00dc2498084a37709048dd4d31898e34c28ddc083262226aa8d4c65d0401469e0b680eb025d302e0238c0aa33f01ec14380baa32b465c8cc869b0d2145ee226852122f601928c9c367072d462607180eb1dc545ee3ca8100a2eb03dc8e44aed80aa2bb28b6d3b1135545ae1209169833226aa8b3c04d006545460cb824313554536306914b8e461bfa8a3c0b50d9943c61348197047e08827cbc6d505553d96078811c9ebb152421b4f4b86d20a1c1ca4f2986d2242a76cc2590573035404c42b3857202d41594e01843a1aac8784dff871a0b341b64dfd8b8e024c0b24dfb877a34442f94df98bee186a6fac87310cd37b62de852e9bd70a1c1cd4de98a1e14ba6f2c58d1bb110561ea84328817102c00f84149bc7035c04c4de18096129c1e7840c9bbb1fec16e49558df618ca4a9c9550e8a254a6ecc5b70a1e14c26ebc2c706e5375628785349ba7))) (q (ReplayFast.packedGroup 6 0x14fe02f805d21b2481c86b453da146113c850419d833a017c719853d1fd2113c02f8feb129a3f6a29ec05f033a38cc21d80b3250e17942f48feb089a3f8429f88d10ada159447188cd1bca24f43d7805f1f0214f47ca453f80be17a47ca8025002e30042e5840d127a12c47c0853d82ba14f477a419d833a4a1421d853f223210ec2208d25088e11147f28ff10fc6009400b802312763eac5d2862f03aa14b48bb840e927701747df8207120514fe21d819d0882111c222853f12763f747f8894d8e5e49a249dc5e51fce24ec4a4cdd90ba924f6059802102821ebc6c1493b80ba2e9490b88b4915f02cc27b453f980214e469287e300ba016c01280170b9614fc7b88fbf1fca3fc45d2922b081a179c7d5924b1f323e1406380eb26924864448453f9a4a1f8c01280170bca17a47f38f9b24561034258924b1df605747c3853d829a22c20cece2d033a14f48a085871c72110c21f894f1c6e14fc718453d833a4a14716853d088610fc71b8e31129e235429fccd30fc610ec0288025002e172c600928b22b22e94915840d1c4638d4712848f0962492c03a84cd1c062a74710453d8a72334c3f1843b1c72150c2a5853d1802177c2f28e37246e48ac39f453d9c5a10ec4a692871c6e132429f893b198e22bc29e8948927702cc06780d11c463724715453f80b6387c059817102d238bc9288e228a7b38b44a7805d1c4e016c70f8cd30fc6014494c92971c760aec320419da50a450402e8e2700b6387c71680512516388c9478e390bca38dc91b84c9087a033c397893b083e14f429f819d129e24f4037807500e2380c71a8e210b5e42aa4a7c05d1c4e02e4059827704d638bc98f8e2a927b05a427493050f7647fc49e419d9c7238b4397805d1c4e06540ce819b1c4a219c44d862f0c3a1ca44a7493d82d207c41788359073e05fa0cdc19d03361da249dc93d12754a5e94a9291085200441e483c725b20c0494b52998c7209e494a9291085200441e483c725b20c0417d92978e521da444d528f8a762342945c5e70bd238e42218e36927b1d0c49e5289905a4a448c592950012043a943c43b22314a162eb9140a50344647674a9d80822a7293ec6f90dda157a93ac6730ce2180c3195273817202cc33986a1056949c692f87c4a4df09dc9f051e78e42479a934c8e30e86239a931c5c31b95498605981909a4b009400b87050e061044692525da24240ce220911c974b009400b8ba499ff054467f4f159e2a40cc0a78f269e2b05440a58f14a4b349249365257896e1cfa6e9c50d0b86374a92ac6a301261312928c3af0321164e2958592a49b0f1423b4e1782da385a925c02122a60502704ce071c46380c0a68e209c0f381c704814f1ca9381e0a8814b1c0d33fe0428cff0201491e9208eb0a487004c0028d988c3317dc30c5241888a112c88d523f8b723ef291bc05f246e48f6222844b1fc148de02f922d9c6610f4718522b804a005c3158410a44b211c911c4e30ea21392910c6a10e7d485e7e082071f59079e9a4876f03ce21927fdc53b1ff535f61e08d7ca42b017c02e8e85241b420410890b4a40f017c02e8443089e3a12461c1bb1185481610182071d51230e4618df8a3fb2354463856911a1479e02f805b0a1a157a484c639040624228f2c82107e1478e38f8730a3bb005c011869f0d4607628edc5bb0276057a8eac4ad0e7d473e2e285c7081947362dd873ea3773f0c8b9508b8416081c8455143841622d28a0c8df0ea2235284bc05f1d62081c84b5119816613ea241c775105a11142414d9182d63642889d219022543ee1358aa08ecf1d9c0f550f781ee057a78fcf1f047543be2dd8164a1d70f0421f8420a1bb065486dc27903d52fbe5f78844a177007c012802b0062452429950b1904620e2857c60b0d2d42b63288ea48da302d436850ab894e410e1e78484a07b05ac1d1922ca05f09bc0619294a057470c0fc500986ba0904815812f0006003c804502b8f6248ec3ed878113d20014041500d812a454c04c500984d246ea7fac16d01d604527c7c51707ba1bfa7c6c5af23311f7613881f0853b05c408a429780ea19dc0cc8297154207ac44387cd053a206435e4297852e08843ee92a110324b8415186bc852f0a6414b8f8d0d793dde37f86871eab0f742434f3f90fa1fca79ec11b06613c7e166836e9e2326f44b880fd14613c367d38fad0a763db2780c05b0236009c05d4eff80ba07ec01480ba9c03266c04089649aa31cdc39f4d2d8e4a1bfa686c3eb12bb17e430c495b8e6636e4093495783760b843fb87f910da214430d86db0a49254630282290d21251616582ec926f1a8c04982609263012c04e491780fa01ec68648f59d0242fc22090c091d31aa446e48e1a152430c33b90c891af17e430d88c39bba21c2460c07700f61a840e582629177354403346cd8cee42ea17ac8c31182235c17a88bb1faa22cc791900d11c21b3410e88dd11ea23a439848f5816e01f403d86ed0e363e3a474cd2d016e0e742f38f0c91c30e1c47446cda01a34b405b807b073a42ac80482f721d50bd646b8fd5118223847918d2d016e01ec48b88f505ea16fc4ad8931128a3ddc78f839d12ba1b3470089569263245c7ea88f5016e01ec0148079025624c44ab821d20863fd417b81f9207924c603e807700f6340434d917d0d2a13ac305866a85eb) (q (ReplayFast.packedGroup 6 0x135c063819d0072017c41580b300ba016c1b083cb250a11c46e390c120264504920816919ee17046c18b23212d11c61e5928509ae113c225836105f6067406380390876014430080e302d211c41d6817b0f721e5c93380ff17da0432238c43b033a135c17d83cb08961df41b08509089e180407192a508e1142602f882b0876017401280170a7e365428490cc8c03017c415805b004a005c69e90192046142639791cf1b1511c6063803900be05a498d81790f960bf43dc820722561e5c84d81010a3e2e921e5c2fb0efa135c0ce805f00ba016c89090d72042038c719839f075a1ebc98d436185f622c2180c169018e1dd43dd928502f50bee3be84d7033a031c059805f00ba016c0108017029205440a582fb21ae40847af904d02d2025409f823d06b60c04953824b214243d49a4819504e245b2180c021027e0d6c02d805f2042017486b910f1ab21e8c10593e10ede44c43b18e0522d243d217dc19d02a2052426b80c700be20ac21d80b300ba016c02880170896113c67f82fb1a7a404c8038f052032408c04b8095096e1cbc253823d1b16407c8078d5900ea131c3d1820b0ede1ddc43287ef02ea0a9217dc0210292067426b844b19fe05040a8877d00be10ec059805d002e0bec29f8f35219a025c25c805f00ba20ac6c08d950e7d0bee0b4819d01c6052401084d7089633fc0a0844f02960544063803900be20ac21d80511ae23d447ac8d0f1ec21cbc6c08d8b1e9235643d1820b11164f843b7877106020bec7ab92491c0a22447a1807306c22524432850908e218041e54d8ba4e61cfa6c0c025002e16e4296840c9ae31df426b8d710166005c04b80950d4600840a085b900be20ac2538def0e7d35c60598017012e02543518021028216e402f882b087612ec7b8873e9ab3017c010826b04ee09c48838e0521cd33fe0a5814900be20ac05980171ab23c54823809719db12dc25c873e92671e8c13591e88efb1df40b4805b00be34f4415843b250e458c2f0893325660594458477d887602cc3be84fa995341bc02f92151297081c847477d89ae06744a587b919521df495880c70072017c415843b00ba016c67690071b2a038c5a68cff21b133b63be80c700be20ac21d80b30f464d246768cff116213dc05c80b300be37f425882b51aed33fe2f592b499db017c00b80231b163602654cd83126622c24a5c5d709ae031c0bd89338292008402f819d09ae1df478a81410b6a054421d89331c6a3d6422685e51ec124ce02f8d0f22511df60a4805f105610ec0598017012e16fc258877d1bbe4ad23bec05f105611343be85e51be51df60598017012e16fc21d92b489af017c415819d0876016c6768eb11c9a038c3be89331da2135c7328169021e499c3dc914112963b3c2f58cff018232a267fc5eb0bae017c02d8e4d02d233b4415817b02a232a695a8e149297175c02f805b1c9a05a4071810f24ce1ee4676882b0166005c067817b029205440a58e151cb6025c04a8d7122ed13660a884d8849f02cc00b824f0129252603981990eb51366060808489af017c4998ed100b63934071843b19524a04930805f00b639341d78ebd02e2017474283b31d4609ac17e894901a2135c96c88a100de396c0ab8e1489af135c26c894a9953017c49985e71da1252605987869267017c21d80b3004a005c499851f0ade1484761840d195233fc8cd894899ff017c0108cff11a2235472d85cb028132a621d89330a3e009400b805f0a423b0c20685c7129348ac02f8ced225124ce02f893312923854676882b0166005c6548097012a1a8c39f805f096612dc76784491d8533fe02f8e65029622c2654c561119a2344617c5c51b95252602f805b1c9a038c4a48e5b02da30bc8fe4949807e017c02d8e4d01c6017474280b9004205048e4814902021e4c3cb92490efe140c0878ebd013e05a41b480831cca3a5411e82411ca63a8a499c5611bb224cc2e591408efb017c21d85390efa33fc7678ca91da211244a48ec2a3fb00fc0a7810092933f8402f8ced10561cfc4a4922a9fc3009400b85bd1fc132a602f877d0a723ac4654858d24d132a621d8ca899ff067402f805b1c9a1df42f48e6501c610ec05984f7091e16fc8fe8ed10aca233429b84b11c2a00fc0608cfea3fb017c4a68eb08efb017c758853900be10ec8fe877d1da14aee2cd85990b864ade28685349caf381472b52b58e7e4ace05984b509ed4abe21e8e4ea55b0bf44454cf799ee018a955c245010d4aa631781d4a54b0e7c71952a3875a38ca94ec5f122314a6e223843f1d5d4a66064820b04d62194576876f0006018a94bccf5107a1cfa894c82b0e7d3e6602f8f992247448c22384452251448e891844f224137be6f7844b1bbd4a3e6f380b90166481c27b528b83322a82928c1bd05ca48de7f686209bcf3dc46f3521784e24a7271ac0b31c6934fe1038d3ea40f45dc15a5081895e1cfa598d06f0192017c02e90811e6a00ec1228b310f1d41be149820b24293f862df840c9f33017c7588eb708863ad23aec05f00b61bd437587350eb9349669286b69f0b09041228e6a9ee3009400b87050e06104271ac4af09ed04ce0218241026538ce05c80b3056d37269d0829a9a4b0174012918319a7050c0be4cc7a0da11148374a9d8e06253e34f9152927b179488e493b840e42623d7c2fd2261) (ReplayFast.packedGroup 6 0x144086879f0756496c06780c1019a3b6c70d8ea902063b241e0804712923a6c12582b487570174745826b04ee3aa49518ec0849f10ec15883ab1db610f4764824f1fc24a5c9158dd91b961752127c19d00c2038c15883ab1db61324930805d1d1601441d983af1d523b0413580d105fa05c4454925a83c31634339406180c2093c1f18f9880c301841278eb5056213240ce805b1c92038c02e8e810172014473088a902d2033c94283cb24ce140c0868ead05e2078427487bb083305fc1cf839a83c3017474081e111690f2e02d8e4902d20174740805100421ee494a817b04ee09c40a4814b1d5a395c748424f80c20ac4127929b1d6e179494341039c6a02cc25884f51fc21cfa030c10300c222d2081c2b1088a067440f843b00be017400b802302060f2c7cc925d1b9a43149a487a3213244045d2862f0a5a347c0ea43cb833a040c1588441088e207c21d80b901660174127911f1b8a42fc9a487a3212a43f415a825709f60c062f5873e849f207c21d81e59c6a3dc405991d509ed040e3b8847103ca040c0ce82b1088a016c80a80e31f3210ec7b891d9257200e40128021002e0c04206840f0796147c296862b1ea604048fe8149049d0c06010848f094a128c2538f53010a05240a7824f86024112081c19d0562111402d901501c601748628f990ee247643b78039087601440128017224a01d41e28e93129242648768ba50c5e147c296840f0202040c0a482d9049e477426041e588e20eac3b792490ee2067401c82b1088e10ec02e805b00a222a420c84d720d2405c863853d021a05a40719127099a0f140f24419833a016c454876f24921dc41588445007201740289067202a4314086816901c6043c20c841b03cb07943ad44d78bca45020f2c1e510c911c615884450882111c88f893d05621104222928722390c066a8813e85630ac418083e38bce4502180c4d700be0c04158843b224617a488c43018562135c21d805f06c20c041f184712222113c887805f105638d47b880b30f0511c61f1843b06023dc4158819d09ae00e402f882b0c02038c23885090a7e1e8c3b891d919da0f2e0598025002e025c2068149079514f60128017093645646ec840c88e3180407180c9007210ec02f88f30a7e082c3d1876f0ee2492495c91d90f821df429e84711ebe113c7b04471832a009400b8471048a123c0e08617081d1e0e2f784fa88e3017c0118085010e053c955823d048211c481c8f29210d1df600b8023174a18bc0eb851f05b2040a300c0c90072017c415843b00ba016c00b8023200e408c105844f2042018c3b892b90a123c14457848f010e08f412292a91ffd14267b887a089ab091404143e389ae067415883610876017c1808ccb195200e402d83e30196018c3b7924909aa450c80780e30a06338c28444d58876017c66583610072017485a805b00be017480380cb1152014465480630ede1804865826d02e2219426a84c711962cc425390d48c030ebc284c5e724c111c602f805b1ffe426c071850287c7135c158843b00be4a741b0805d21ae450c88743018562135c21d80b300be0eac180872f07c645fc0c685990b8a4ada1f1c4d700be0ac41d585e706010eae2f4928686c302e48b743018602113c2269136860344e4225913c85f705c493742b189ae067402f805d05f6419482d830120c60ac41b082590756095482982070166005c04b805f1ada20ac21d873f1202170427a890309b641d21d5c36104b2017c6b6882b0e7e12cc25b83aa86c302e405982b48563017c02d8ff901c6017482d80390876014401280171e4e01bc05f836108e21dfc0418085047a123c1589053269206543b8875b23b20f8c080906d0a3e1032158c05f00b63fe402e905b017202cc00b802303a20ac41a683ad117e0bf4835447186c2017c79380bf00b63fe4071805d20b600e421d92b10f2e499c9a481010a06414c28f906b174a35241d5d06d089641d21b0c05f1e4e02fc02d8ff901c6017482d8039017202cc01081491e2a04fc1ad83ab20d605c413b82fd0a064f843d282070ee6414c1c5839f056208f4124836120c10eae010813f06b602e4059805f075a3814830932f06c3017402f905b033209c405f806f08760144012801713561f5c3ed92b10ebe1e0c9a4878f20a6123c1f1878920d90c060ce805f00b60bec7fc80e300ba416c26b80210f4609ac3b787632492140c835830102920d847938f151c0a04fc830835b22d50d860ce84d705f6017c180814900ba416c3d187770fde09ac10580c90166005c04a823d16950c0602f805b1ff2038c02e905b0f461dbc924850320d61dc43e091d92572032401c843b00a2040407f851f05b20c0483a836120da0f9c1f2808512923c9c83092e520a63a4c03a88ad094241ca1b0c05f004a005c206848f09620214793430180ba017c82d820b019210ec0598025002e008c269844b198e2e94206841120a6123c30b8195010a0704793823d047e12dc04a90611e52057a17dc19d09ae017c02e805b018e1df417d8361060205a4803900f250a1e8c3ba87bb07560602180c4d7033a017c02e805b08e2435c810910f06021e8a238c4d7033a031c01c843b00be017402d844b250a05ec3dc92b10f2e018c65485090f46401c23890cc8a13017c02d9109201e11c65d280e30797147c080436185f6)))) (q (q (ReplayFast.packedGroup 6 0x324c3a58c949907320c63fc7450e8e31fa641cc930ea2320a65dccbb19821d143a18cbc998332ec65f874b198132ee3a387510e9a333a5d4c74519752e7e3a3875119992e765d48b9d0e8a2e7a5d4c7470ea22ea26cac02f2405364e00f81d689db13b405d43dd87ba480a6c5c5bf19493606428886e9af703c40a04d7581b613ea6b8cf8f240532362fc8afe990f321c6464d379a6e38b2643c6af190d322635586b5191135b607e897a9ad700cc16a8d638a321bfa2d1c5010b4635768db85229ab703f44b34d3981a2305a645cd391d6d30966ed83b89847322c61287451845322e3a4875319252e563548c8a97272e543a28b928c77107c31d4d5987d646926a7c6610cce461265bc6610ce12e2620381cd0c652e1e5c387450ea62e225c3cba90e922e1a65accb70e8a32d26a6c0fd12dd310e0d382850475158e2b785710ac6310a69ec56f0ac62832012c0250e7d34ae13690089a4b1cdc8064d1f809a35aa3a0c0cb0e8124262208908915b032c4564419819a1062241c0cb09051d9610687649a1f01bc8174d0781a23e5a67fc0c702f51dae135876a81db032c0764cf780824aaa67ac20d2115252602b8948837f00ec0df4ced89a23872674c0c519d1338e06e84f699af0a046b94ccb807e364a663c0c51a5527a613989e8914f133c45348a3899a228a44fc275113d225e01b8896927306a449c47a3809a1e8a3aec4c70eb9142613f850889b300fc26c4ca98b8e495262bc28322dd254634e895098a30a348d44bfd81e230b25dec0d717791e3e05f878e910b0354442495380e21ccc39a80751aba465c6ad80731a9e35fc6a6939d1ac61bcc3758952804b1cdc0118733017208ec01091cb24a6016c3f3848901d6017c41580250e6a480c0be84cd1a4a017440b826b0baa14e40b68045257a4b245fe839c989f0b1c1b64c158d323702252c645094923be14288ee97db43d487984411d312d2e5a58099003e121a5d2c6390ecd0d8e038807306c52d2e05a82350062121a5a3c2890175254e31c866112a52cc62a48da29647067c0fc4aff8376186a548c73d15212a4e2c68730952314bc3778730951716042974a8584fe07fa53fc02d0036075a4a6cc15000200343ca494b803600bc49ec41124c6103a49cc30b03f924ce0cf81fc8d0b1a14348491581921d9a484c3c1007a083417b80690ede48cc91c8423015a07ba481c0a100c5240637e832c802b0ebc00a48e3858e0dba46cc3c108491e6611f879891ab0a2434586ca8ecf490c3b347dd83321f72469c3ef17ed23464b589690ae625e2081c1031e5640da466c5bd0a61232e5328a2707de28da45fc8bf18a21aa462b48bf8d5e1aac62748b187de0fac57f459f806e167a457c5550ba922b622785d909cd22a690e81128f5f065413b81e88f4709243d0c62f034207523c4c6ff07a61e0e30780328efb0f348c2475d8786124423b470f86e60e72300c649086512b60d38914860318bc02681d504a20c0439f84ad09e517ae13b82f30fd9167e05f8b468a7f4834105894a8a7b031c03145098c9607fa281c5af0ba1135e07891f489ab135426b8a8b03762a4226bc1b703722a4a26aca7d150a06f453f44c180fa016c192831d23861bfc1ee8032894b1bb437286f30df2470c238c27f03f50ac6918813483cb01c4075816d1af5018631c90da802f016c0308017056211c4223843b0fce1114812844103ca4072238c05b08763944221843f1c9e392c71a914100b6335c3f391628837171c0b2441982a213521f1c76f00c50f2e2e185348757055c04b4017802e01864a6806086c3140429142c38bca093e2ce85cc833b16bc0a0419b82d20334576410d85e23d2a028c0c11a0d005e21d91410562005c22284470882014489d8fe100c217cc08683612229043602e914321bd01468a0819d002e0ac42208039088e038c02e8051049e22a408688d11802172c46688e711a61404291884910ba167c2d084cd078a05b4087879f0f4e48043ad883108521c3c2ff819b0ed2417c16187c6821b45040ce80170562093c2f088a90882111c053843b00ba014420d810d21a24a3c8388d75018e05a4499410d8562450400b843b088e11046f380a71c6a458a081c15102963c6200bd1410562043421f844302063b1c29d806108763f841d588e30be6234402e8e890172009400b8c01174a104473b866322de1b3c75389091db90eae158810d0a7615cc4688c010e8624e2081c19d021a0ac4081824f8bd24502081c53b087e038c21d88d10eba450460085cb0206398c0b4810f0f3e1e9c93392b910621ee412783aa8207009400b8f71020638d41e5924b08190f2e703815d11610eae21f843b0172017474183ab11b218e43678eca875702cc31a842909ee001c1e2848f09b23b142508e12849f016c02f843f0876009400b80a3083a23648f38721119a157c2b7857302f6238c0a4814b0cc617f42088e58821b067407182b10876093c7338169021a132420e841b099a3b6c46c88d1021e3b5c8f3879f0a7a233495c8ec907ce011c46584d90942386a086c19d049e22a4733805d1d160184158843b021a0bc417e8ec107560ac421d8edb087a4a1476488d51fc217ca1d5c16900ba3a2c05980511a923aa413580cd09d21eec27d80b90bae1062086c8a902d233d402e8e8b107a038c21d80b90166) (q (ReplayFast.packedGroup 6 0xd9c09d83b7066622040d888d312ba26b42808e630e8a2d5a4aec2bb2025234e56385f905ba40e43fb83eb10da2bfc58141b1836214044e18e630e8a2e3a440cb9310df404c46945a39ffe168c2ea46e78dce21bc834874916f11b9e28081bd12ba0fac8348c5b0e92307a31dc5911e850cd619a8c2b10dd0cd60de863b07d62fdc43887fb13a20cd44fc463b98921d2460e45a38b821cdc65282cd058e1bc437e813b0b6612ac0b085e71e850d863a98a16836317e45cb8b7d171613fc38c920b1a190616354863a826f04dc8308ba31ffe1b9c09b90610b9606147e48bcf0b461d146384185a0de04de3738185174606c46188d811ffe17e4648813709d60cc653985011cc62c9209bcfff1b02061c09b85c10be6152c2c2932302be0cc40908a530a02168442f884d06c20fac62e8bc511022e32198cdff071a0cc20d8cc311b02324453987071ffe061c64f9269169e13bc0d89052969f14047ff81870b8217cc2a1854b0b0a3b4c09085a110be21341b083eb164b31743a28c5894e72f3c659495da06e0d820c2cfff0b821cdc6528587030a1b660c38b2483630e3c612836c830b1b646118a7314023ffc7b1834f03a61cdc2e0871d0b0e32943808185096a06c420d486f96a239945a741b18bd23ffa0c2cfff0b821cdc2f981851ae206c40ab84bd07c22574437885106c230a20d8cc9f06de3b141b9830f035e06c2539c6d91ffe29cc1aa8f6294e73ffc2e08f6314e63ffc2c385c116b71cdc6528b258be612d420d4a73830a00546f5836d02ae0bb40d081d5003e013490185e90979234e5ae8b5a8dcf32c483090730dce29cc51485a307de2d9464c84ff0a46213c4368b2511a53f2665985a318e92d2e7ff85c11f911b9e7ff8cb120c230c40c385c10e6e04ec1b98161169616cc373867ea0e732c4837d06114713f267e48ec4996332c4657ca7b0e8a29da5e7c745195d1c4e3888713179d41b61a983b69abb14046ae8a14a0d73ffc0c385c102bd32c68338cb09abb0fac6ae85a0a0d31d4c3a28e631841419e2ce85d4996332c46e58a50a0cb16448024a5194a21d1452a4dcb82760dbc1c79062996332c4782839320c630a2658cdcb185330a4615c7490ea632c2614cc2b0e8a30a2831cc9f1ffe04ec76291ad08e52c960dc8b24a0230fac80850619ffe170439b86a5194931ee280850718f5414e27780baa08b17142985039a0720b723c1c0e525ed183639086ff0c1a1e0a307c60f00651b6636c8dca9bdf0fe429a47898e421e2236cc13b0a2a16ec1b78ec50b660e4c0118031090e37bc36c4dcb827637aa6c0cc9f027622547628373095a36022c0c5811b950cc6256833091030af438988809b0304ec1b981af006216ec28a85b3036246ac2434cc59b020d8265accb50e8e1d446624fe19fc21fca7ffd0451ffd2b4e0de8ad2986f0fbc1f58c36a08f0fac50b50458ea21d1c53c50399fda2fda81bcd8117ed40be1a782ea826f00b409b50238122106a80fc07d27452b1e0dd8ac695a72b4c5a1452f8b8a14ba769c7371da63b1280bc4ab02c140560dc897ea02706f446b500f8bf61c5c354900d83c618f243fc5271b02257233fc6a50e7d168e23783ef06c2168c427812110fe19fc1b950099aaa10e2803cd810c413ffe52d874514bd3f2600e8fc698e70af42808fc88adf31cc6588b9f0ade316a2b4c569141528fe51f8a0e9ff3145c37f4ff3858e0d4c1754fe190ba168251fc565147d15a62b48a2a9cb70af472d4b5d8e8a2d7272dc1b71cb537ae1b98deb06dd3d4e1f391a4907f3d4c52e456f8a0211bc2b783e709b6148c24cc499107e213a7e3c15f02c6034c04c4f7d803a00c42064c818aae1bfa49ac7030c06452a496c3fb0c6524862b88573141d0ce64968921067224d263bc299048d31361a08343130530fe52e8a190ade28e261dc33f132915ae03b807d01623df2116cf6106d906c601181b1045a02ea2b1cc3b0ac615ac51c4c3b987630fc6264c3b98ee32042b68c3a987f159c2b98c3e9f33286c3a18a18993f01e40148ec4989b31342b28c9e9f2f046c1934f8f86da0ee413e91f89ee301e403d83708ad715ac2ba8a0c826f04dc7624f6185a60b540194f5980f201dc0b14f578b8a14d27a9c75114ed3d46522846f143d3d2613e82349e870d543984f3d8202483c0bd4f2b879e121a793c7450e8e296a78cc1b705b914be28685830a5d3c1638f82cd06da0dbc25681371e793b5e1e7848a9b8f06f46e3460f8e46183c37f4ecb81aa0252762c37306de0a1c11a4ac7837a2b1a756c6fb06d93a6e39086fe9d3316dc287804d0a693a563808737059a1c7c37f4e93859a0dd2732c5011cc70fac6868ff310dd39862e0814106e51b7e1f786de958306f40dd8ac09cb70cdc16e4e598e6e454a72bc04d0821394e06980948cff086c33f4e4f9f8e14a236fc0fd0dbe2fda569c1bb15a5392638f8351065138d63fb886d1bf138ce2fd86b50c7524b600b892c9c3b0af416e4e1b9fda0b926f9c5b10dfd37be04681629bcf01fc0aa4ddf8e02354219ac2bd066a06f416e4dcd89fe14926e3c1bb159137163a38ab29b831fec1714ccf859a0e341b74ccd8092025a565c30515963f5a36fc86f10e21fec42882e30dbe149a660c3d5090d32f638d8660992b1c8433044058b86101429a4c91992a1d143a18c90992b) (ReplayFast.packedGroup 6 0x418e17b820d0d914186264904b8a7643aa81cc07b050a02ea81bc4cd078a1082694c4531acd08de22684951a5106be11b8233035e1a3a80cc0f10339405e01c917aa0271a2c9cb50058c0a1a42419c84b10653fe606480669f931dd40324f8f8c1636d22a0c2770715142e071850b0a813d36268819515493d1e06381791e874b340324f3f88c614d2756cdb504563ab26dac69d1b693cbe32e8b64883300fc20c44838992120a683c26f1a0d1dae17b876a99ef16fc832488d8b7622325c4c6a31711030e0618cf69bef116c6714ccb8182332a6f4c5b71bd1049e39a87331bee049c8cb8044860311841804b7b82962dea0f3c05703cd36160b58d8497f709c45fd44bf80aa4a2225ec4bf0e7a12f2552c639154a0182782c169192d3b4e225803d00c91f263e4877500c600140f54795890611148c588910022000c3ca4e1780e2385a75bc2af055a02ea74fc8690c41168609585a09ccb0b2c1754e4b850635ca6f5c26504c60ab411d4dcb809605726e4c69111de1982686cd0d0569369e37786f101f534ae0618d2a9b0348043b84c4d8cb61bfa61ac1871b052df62048b7c97cf122c0224a0597ce30d24d9c7251ff10d1650289b3189a0d126b8c9970e8e262a60fc1cf183d2ed6162914c848f087412347898a1a1e2233ec5fb0d6a08745da8f3f0cf9077635b81dd0fa9358e1fe85110a6935763908d629a7b2e5c0c84c9980fa3262696cd2d21d23d3412190929a5b34b411f82451e8d34b67978241211134961678d2483b71adc02281db1029349628a8d2c9a1b09f4141869099eb09f411941dda4120774120829a99d3010c6744cb3834208e263dc74318f532c616382ea993f00b46d34c99879e00ca63dcc7b138d325e071810e928741c48688ec9221a3f9c4a1904a98f70d0c4cb4c5b850e08ea0edc73303b63722624c67704413116219855e9883460c0224c3b87b61212615c11b065930a675b91030416431a3c1c2730f05306e14581fa936731344d9478386ba1e0a5f3cc1b06f22f9a612d1c902bd0cbe197832698473a9c8858441221d04e62dd851d0272121c2d94c1f97160baa5adc723059e1bfa4fcc9f916b530761be8baa981300e40324bf790fa19f25f9c0e3179f05a45764b79879a2e2a570cb79269a2b82503ca071cde33d483f4bbf836e085a5dac1b725f52e8e19680f50dfd2e5e05a83989727150c2a581a4971b1c946b14b8b85920b2c0194b7d87fa2512167c2cf16f92dc60258b70970f0c3437f4b578a8e1bfa503cb57140d2df6168803296f30e041c38ae891fb005c47e4b65851a07ea2b8ca0b0ae2283a14bc279052d2d7602b929896b72fcc1c38bbe928b251417682c900652d5e10882031d012c96392851905a21bfa53dc0931f9d0ca637e83288ad334f42b44a07a16633d474f494d80b22532502c9c5187628121a2c34512fd27e61c0837d176921be38f85a290c31704652485f8d3a1ccc39f45a385a20ca22c2c33f140d15ce079855e86730e3c05d42358b821cfa09bca2d0ace28f2048cb510b0a04dc5a880910e4e2e8c7ff85c10ac2061c43087270be613ac27789f91faa168c2b98b930672414c1c783b7046a0ccc15d886e8b473ffc2e08561030e17cc2778fd510be168c11ac3b906da09f411a8dda90c33ffc2e08561030e17cc4fc886114e715cc497ca3b0e8a28da430cfff1faa061c277885f077234c4627485f89d60e3c3a1892f20a5024609b8b51012229ec5d140919ffe170409b856116a2061c04885f309d613bc4fc8a7b10be168e37485a31cb1217e7ff85cb10c232440908a730a022c942d0885f10d6343253dcfff0b8215840c38b5a86631d1453d40919ffe17042b081870be613bc2ea813b066205843748091096a34925a8cb510ea61d2453c4b5194061d145034b03960628d231dc63b14712d3e6cf917c969715cc515486186de3b144308372960729142b28a14958f285c562c7451435293e6208745188918ee50c8565149104de7ff85c10e6e04dc382873f0c761a9236cd23705b918ee39b8fff0b8204dc38286d90e7e061c4fc857f0baa143c31d4a01a036392c222901893f31cdc7ff85c10e0a1cfc0c385f3095e14da4aec84709c9234e616855e912b1c9c339488d827616ca2cfc2450b3d1b6636c8c3090c3008c8cf46d990c21b6444686f1059a3d0a446c137111a3ffc2e08737194a1a9444a8f050726418c2ea489598023ffa446cfff026e30046f5813b0ba9220605a839a90c304dc7ff858d18611c4e37e85308dcf0f3421a46d9826e0b1c176889502763ffc60485d48b0b0b342c24137826e19fe3a5874314f117e628084ff192d08d601182348b0b3ffc0c3838d1f1e360a198c13b1b962d2a0d8c2bd202504de09b81b10dd23ffc2e087370cfe17e46188c9117463ffc2e585c1030e0cc42c290048bf30b3437482bb0dfa3ffc2e087371862061c39f863b17463ffc0c385c10bf229ec3898bcf18f62234430815f0242168231dc13b202e16ca0d8cfff0b821cdc65281b10d490cd60dd8ac483633ffc2e08737194a06c42c383350db2280219acfff059a161c2e585c10e6e329416386d90669168e25a8d82866b1bc431d8c23170e0cd428086e683633ffc2e081b10b46061c8359065024204ec51a8d5d149d168e50081b19ffe170416682c70576168c0c3906b20ca))) (q (ReplayFast.packedGroup 6 0x20d49488841084641cc1df80130782123c5db8ef29a1309bc36a80d109921af433a8d0908464a44422907309ce123c2eb84870a0600bc771816f02da3bc4770831f1859342667e8cfb077e0f0424392031de616e46cd4bb784de1b542649043090e16bc2d586751dc6347c0b7816d1dce3bc47708bb71dd218e410186bd1a1207aa5dbc6d501a20c7c00a8eef1c0608545db92cba2063baa60bc3c51dee0f04779800d077e09bc36a80d1099201649c09305182e20643ed848f25961af431a86391dd2410c2d58d1f1dce43c496acf311dd54b361088ee6a597123c1e28ef7077e19d424352c3823e3c5e2a68efb088e380a6dcc28f1e2e36e200ad2c31dca30b4078811f1dc605bc77883af11020052961c16717fa3b8a7bdc6390782134421446418c8e190261fc6650d4249d25bfc4570c01248604581648aeb15d47648445227515d621e84411db515c661f8571124215d4517454f96fe3dea2a2c54f0a8a1bfa502c5550ab2470a4fcc9f914094b062fb863ea57f031c0bc52bd9ada28ea95bc9a112c203f44cc447588ea3f927f7d2b71fde125477c52b7892e124477b4bef81962fbc86552b59e5e19740188438a04f01cc81352b3809a104a7b4c0bf1ed1454e24890cb0cee210e421925f08f1432e24890ca92ff25fc4c380fd12bd40d6065844f09ce4d9403242639e623b7c1314f8795da12fc00884209f07169c9134d6d9ada271a7acc0d7096613d278bc6fb0d121c3a60ec6fb05ce0b2416583df009e00ca0bbc98b130605dc4af4afb81ee04fa1c0c38118392b5e56b8ac115f53a6e50d8747141d247619b89849237128c2d290428e93260c3a489968cf717ec33d49198a1a3a6a483c5c51eb123ae2de8fbc8f23246c4758919123a11bc3c8410382063e1a462c90f2546241a3c8c07d00ee01e43c888c5206a054478b48c580fa01dc03c87911f050d0645e8341118942be00c802903ad409e139922e9ed7090c1208fa0922f1a7448b4f218d46454a5fbc07d00f642ba3efc247043a2fdc3ef4f1580ee01ec78a82609e3b3dac7b94f1b9e36409c0a78f889e2b01dc00c807b00521a840eb825c9c23053c78e4e0f9e2a3c82705ce0f2566382c11f8e10a56709041218e6ca557174c954c5b50b6539f673e86771d1939ae0a6817a9baf01ec03c8dd691ef243c47b821d11f5383e7078e6b048a3a3a952c031005e0b5a951c07b00fa34026e3c0d5012d33763a88a5c936326c464ec9cd01fa25925cdc74d13152d9e2d785cc967f0ebc5d641ed832a081c0f64ad995b22e6c0dc8b3e9653013466e84109633371c5b381b7165121ee64e8b188303019496681808edb1db443d529ba466215a94cc70114ee1c041985297824a40da947c4a101ae13da42dc9c30e8a271a3dec85b0f794a262bb874d0af14a1e2588da0a50b05c464b528181963b4a939c0fd1505448e0689122992b32542168672a4d31a743058690846308ac11881d4a4c3170c85a500d8e2e40325dfcdc3177d497643987f29aaf1c146ab525b83760cdc15e88d6a057198481583190dfd495637d82eaa4a748342e6524b8a922292815c28b2055490e1ed85ab240548fe1bb835ea14339dc22390a0a4630a2c187902aa21b112c886522b83c60b0418252158e062c9c25c86a11625076e39c825f03b538fe0b681671c7d1fae84382110fd5483638287350b6e1cfa79ec0e302d23cf2905c5b50b820502858c3c308f242c41f951fd8092378a8fcc24d056547761c382c106bd37ce39b8df306e540b634e822b06e20db437d80f7033a1a525bfd1dd16fe053c8164755800e032c0338779108e1ddc3f784cb0daa341c3aa84e69517143454551eb85e647528f3c07b0512365a8eec15116fd3c2e0a8814b1e15475613b81ee86531bbc1945141851607e25d2c4d1174940c605f80669f370a2411d4f258b8614da789cf13029e052c7924f139e2605448184f219e423bd2787cf0f1dd13e1e77d8f87029a3e6a7c0cf7f029a3e4a790cf95029a3e02787cf75029a3e2a5bfcf2102963c3a5a2c43f078206642688aa496772cec5bf81b716892cee0dd81b91675402e80580baa10f00ec8a04fcb80760192555cfcb15553e1603f8d2d1f0a39b4223908e9f0b09047c28447210d473e10587c8a36f00ac20751ad806e020a8d5c0eb021d46a623085f2a33725ec3a28976a2ff3b54119517b8b5e410a8b6c1671e8d45ae0b48f46a2d33b5448547eb8fd60a928a6c39d229702d427b51438c8a1bfa8a0c21100c544a63dd817ea24f114c3be5125806e01927a1cf4302fd447e00d911ea24709bc8f58d068fa73bb477387d31dd5447e017840ea23325e43a58976a22301cc134823f23d9443e13482aaa21306540f551078d3a218266dc0cf19b5440e0d3828503f1440683780f5185943f6078811aa1eb0f5421c50f3a12e074a876cdab084643a600680131541439e2528edf0c65401634c9004a1b70a340ff50d581fa3f5a35cc04d0d720762865c4c709c93d5637c8f550b652ed63838bb4a16b1ccc34d8ca4a05f0b14817509b8a32157a84bc34d2381422e1a68d3aa1131cd491f5075809a326248ac26b122941ce06883a6a0e3014c9ca506fa38607f247bc07b00ee097447b506b8ca234ca834c1d11962242a6c0c03901ca052c06381311b020192832c93908724024018831503f9) (q (ReplayFast.packedGroup 6 0x49a631a939c898301f49348efd1dea3bcc67e8cfb1c064d8431a86391dd23b7c13f8a8d094a3b9c0278f31150a07ec775802d00624d0c9b684c11dc14d86264938d1af949a677a8ef30506380c9348ee501b245bc9b08a8d273e3bbc77089091dd149a670184c9271a49a431a8d7ca4d3132402c938d11aa303c7758ef100e605ac139938ea3d74e342698ef71fde131c27150dd850602ea4c8c3c109a210fc31a842310621de401e8bd31dca264477488871af34ba47764991807a0f04268843f0c6a108c418877913223bb40648064932310fc01e8bd313223b925e9c0c700c9221e70180dd19fa33ec7748887041a081c7778ee71af20ecc5a2c25717a5221e3538ee90c6a380c86e8eef22de35e413e823d24d23bac4438b450cee3bcc96b8ef6a1bb111c26893a123d6437490b8ef11dce3bac1409382a7431f3491c88310ede108c0038068a52710f49494c4984ea31229cfc635273e3ba413f8efea73f18d431c91651df94e7631c939b9e623ba225fc4bf08414e663288ee8a72f47fc3ee5395889e112c77d8b311de54e4e5bf93919da63bca9c7d29525623b4a9c6c0cb1c054e2e032800708454e2601e8ef2a70f10f46855385807a49129c1c2490cb14dfe76a823aa6fb0324701537b8192421a3f5c0c9074209b43f5838b047a08fc775835b11dd4de632881fa957f3bac7738eed04ba08fc55f537780763b9a9bac4d11df9236646c8ef2a6e716f429a536f88ca4e3a9b5d10300e63baa239c2490569042617881f88047069c7758073033e3b9c770936b051614e40c9863500463bf4268847326de3bdc0848ef9061203747728eed042227b29b7c1f5034e06a414585d50b5e1c3a9b6c5ab0d0a490a239c02908e504261e2805900764eb4076882902121d6a011c64b034e3bac0cf8ee70a7200c4014802308723bd429d8efb174e4d0c74b931f01bd4dae0d38eeb033e3b9c014802304ea3bf45d3936984ea3bf41348eed0c964d0a9b1c26d26c54d9e13493639dda0374546536181b234629afc4c7078611e2692c3d500fa017c67e8cfb0d4e1b547768651094a3cc454290f51a4a46529aec6351c2e3be41428eeb00e609fc776805504ce21943da935b8ba6175c2f48ee51d9b0e940bf4e17850a3bac039827f1dda0a3477e805504ce034426586d527024b8440c92010d7a19dc77b85d50b3a16bc771918906ba04d266fcefd0daa132c068863504ce14e42168cdf1dc201540b88cd11dd20a1432b8eeb1d9a218c35e86771dee385c8ca4cd182e2015417e8cd1252a4b64963800f03e13346004800b19a14b9e14592e71dd1337e2178cde9c2f086c82185390ab6172c77086350b5e3b8c7fa8eed04ce02d470b84fb1df13fd6133827f05023ba4778819905fa3fd270bc0d11c2d3fd60f8921d1fe934e636a8d38a0873bf405a84cb09a2133c77c8ef51dee10bc21690430c162fc43425043885a465c5f8c5cb09f50a5e267829691533b840b68ee30c6a14e40cc88a91de20a04776828f1dfa1c8405c80b719fa33ec2af842f17e2366c77b867720863b9c0d2803301ee2a6a454c26702e20bf445481f097e318d410d80b9016e33f467d86750d8a182c9349043200a1bfc7738b8b17e14d6631a8efb04ce01347018ee70196113c7e5876f24724d6477582851dd244261039108a6b33b9c31a821b269e3ba413f8eed1587097411f821115854d5e1d288650f6a4c143b982f1062636444ac8ee106b63b8c91792bf01c24cc29aac16902d64d4e770831f1de14d3e0cb8271040e07aa9a1ce0301b23b9406e8ef9017a02d49a18ee9269e4d1c0fd534f817a380c06e8ef901b23b949a18ee9016a4d4c77a934f03f54d4e06c8ee51c0605a4039805301ba3be405e84451f961dbc9588865264209d47789351981e3bf29a7c0bd1c06037477c80d91dca4d0c774934d806233f467d8a0508714d1e67e8cfb098e132477b8ef5140a43d29a1c07302d209c41038d3f13da1d9493782f109963bbc7788efd26830eb45d6533f985a3b825bac269047e1fac5ba89aaa67b0a2c67e8cfb005a03dc99e86ff171a1c84100533d805a0a2c32a81faa677492499d82f1063e044c770533b8c96223a99cc45b1df14aae34592ab0ba94cde00781eaa66b11142238ef90bca3bea999c35b2663052409f532d82d609b4432532b874605ac039827309d240f4998814912b20e2c771835b027d4c86039827325294c7e2f285d2a63b084c1038eef06263ba28b3c3d322cd4c6602e8cfd19f6421c0318ee7006a067c01e803307a63bca98bc3a102e23bbc1898ee0a623153487e530da6463bea984c11b1dc14c1e1848e031106084401d910e9a2b036468a5303823a3b8297fcef102e2044a97ec67521e23baa887c0cb00cd220e2228e028fe34b9c774819f01a220643f888832522218c2688059182e18d47988ea51dd60a2c7668ef102e23b8488781fd06263bba887c2150742443a60bc44511124eb460b8bb71ded4be65918ee6a51701cc94552f785e24bc67758f4b1dc54bbe0788e04a5db01cc975d19f1dd50f8e0f787ed247200041f152e98416380a973d2dd1c054b8e31c84d125224b1c211801300c14b76068827904164b6e2228ba4a5af126c7955043840608fc4434d9b8b5e465a68fc16f0b5e3b8a45dc001001622ea684d3e11dc12ede2648d091106) (ReplayFast.packedGroup 6 0xbc32a8ef50c724b8c3f6844705e2301c77d46558ab610e48c2863508762a1a2f5c231016a03c477180f501e602840178021004e027c0b3816f1dca3bc45d38cd705163bf47018eed1dd2082c2f58ef5174a4b7421d844708824cd477c8efb1de613d42a6849b1b4a17522f5ccfd19f617aa118c0f501e600bc67e8cfb04623bd42f5c55b230e10e2276c55b274d08c62768efd0462009c01080bb017a195477480f11dc6028431c84d10d123b940b385ea8d1302f41848883174a380a2f5c0710fda43b417892c28463009c01080bb04623bc432a8ee925d23bb4701820d1dde0c441d6888089db03cc07a8cfd19f60f2632086ce878f08346a48eee862f0c4400a42ff89461cfa118c23101ea03cc67e8cfb0c821b3c11842f98ab610e2118c021004e1a2477e80f11dc605bc32a8ee900ae01c405084ed0cae4c1494a91ff252208c429c855b1dea18e4676842900260f241e381f105e60bfc17c8eef0ed2380c44d84470e523bec3978a6c8463195477480f11dc601c40b78657005e10e477a863904623bbc2f5820d1c0508c608f86551dd218e402b80f11dc601c4050816f260a47fc1bb80f501e6006c0168cfd19f60bc418b87dd03e21fb437f8eeb032a4ba478f8ee71dda18141188d048caf03cc07884d1099e3bd477b919d21e913b627687210e46047a276cefd01e23b8c0b783770caa3ba402b807101ea03cc05080e1005e00b467e8cfb0dfe182c32b8eeb03320d743ec82250cee3bdc27684e9247604d42ce920289db03cc078802f0042009c26584d1090e3be477a84ed233a46123ecc071014203843ec92a124764b8409a84d1099e167477a91971ded195e1b7823a8cab03c4771807101ea03cc0508cfd19f622bc1788325063e0c4c37f8ef11dde05bc32b8ef500b2076432a860b1dfa313462184d11dd61b4c982877312b20e7c1d083a31dda4c5477246d38042009c344c0bd0175195e45780f301ea33f467d83250dfe00b432b81fa8cbf195c32f86fe8d0f33ec67e811f049b1c848a140a181421b4c77e41d9805a07ea050c24d1b7a099c01686a704f609d41378ef11dd63bb405081f903f6362434e91f9071a08ca050cdbd04ce00b40fc824d04ea3bac346826f1dda09ec77881d91dea36f405680a90142099c070802d19fa33ec17882d1063e0c8437f8ee10a3a07ec31a8e031afa49b4779918b22b21e8c3ba8ef91dce11147e541d9849a36f467e8cfb03b23bdc3438efd04f61a247784687805e00b4628865d0d0e0b44797468984ce36f401681f9004e099c1378eed11263be40ec8ef7049a09d4775868d1b7a02b405480a101c200bc00d8cfd19f60bc4168831f06422e3437f8ee1230a1474936843b23321e9c692848f12b907661268dbd04ce00b423493ab05a21a24778831f03b247ac77e82751dd6242c34e8d8903f547ae017865d0872146499e80fa8d130b441268dbd005e33f467d827b04e63bf4775865d0d123cbe5c6843883b3380c9d58dbd063e0b44017802703b23be48f58eeb06d24ce407d85192309076605493ab1b7a0c7c77082f101c20c3c936918b0eea32c419082d108d200b40ec8f2f1df907661268dbd003600b4353827504de30547758eed045615140ec9376a75736f413388af805a07e2126cdbd04ce00b40fc8dbd0da63bf413a8eeb188609ec7788369005e009c010801b1ec20c7c07d851d049a22bc77a424d805e009c010801b1b7a1b4c77e82751dd6310c7b0827b1de20da418f80fb0a3a0934256d2031ded093601780270042006c6de86d31dfa09d47758c431ec209ec7788369063e03ec28c851d005a452477082f104de3bb4256824d0152099c0708cfd19f611a42e78df122fa3be49d793ab0a763bec9d8c5df0e7d4eae9d58114a75f10ec21e91a31de54eae8c69036989b0b44078831f06dd1b4e6de8267005a1b4a32ac655189936f61338021004e3ba413c8efd017636f48a353a999fa33ec3204dbd9dd209c477582771de236f41b4802f004e008400d8f6104f23bf40168cfd19f61a249b385191ad6157407d5367a55614742ea4dbd9dd209ac776802704ce09dc7788021017609c4775802d12160abc6de51eba6ce09c477448438996134c77b8fef23d619dc1e18842a74f116c8c253a5899613442678ef91dea3bdc03e88928f9705a4070800323124cc43e553a3863e2eb296ac171256201549c693211dd61dbc004886504ee3ba43258f30a56b05c402a938d274215143b792b124664924089926d0a720024008939d1dfa4ad477a84c911124c8431a92d48a8b4e3467e8cfb1da63bcc1e98065087611142278ef51df61294328854508694e860b88055271a00040038003007649b477387a724ce3b7c418863511123bd432e8efd273b132c13d9294861b3bc40b58ee501b20c326b0c05703324e3410682f31ac21b2477192c7264205c477080f126464e3e6568efaa707015c77580731de21dbc91c8865061a3bbc10682f30d910c3677881711dc205bc77180f102d63b9400a83b3061a046c0c8836d0b9647228b7c76f24661dc421d8d4908b611847788ef51de609dc1e0936d1dd606644a480e122de0a0c77e84d10c72108a8b7d36d1dd6352477887750f761dbc3b18d350cb245bc1cf823d1dca26ac4f4816b06b63b8c9988178a6db09f49c14ff984163fe29b0c2131dcd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ed407092d90a7212b429d8efb10c600b432a8eeb025e0d6c1198c43047a19d436181111dea134407a8ee102da01c402a80a106fa0aa436a85d30bca3be2097c1111dea03d4770807102da038405092d90a763bec02a93050ee64b849008d85071604bc772839f0292063a32ac1111dea03d4770807102da038405092d90a763bec02a93050ee64b849008d1706ba25640a48d85073e063c77244ad82da09fc70b8eed26b63be2084c1111dea3bf426880f51dc205b403880550142038401782f102123bb49be910325c24e04775920110620d7409a859d0d0a480c77b83c5258a10a2088ce03095a18d408882f101ea3b84050802f0042009c67e8cfb0fb23ba417e82f71de23bbc3b4809f02d205b47728ee3075e03dc07c8f4b19ae3bac7768199041607ac91c876f0caa01aa3b4c0f51dc204443ec8ee905ee3bbc17e8ef11c061da4256863505e2028444088871dda226e1d6839a910f03d47708e030ed212b431a80a101c200bc9be820b0f92462c0878539230a10ec45d8a8691030a041438eed1dd64df4105928a8fb3194425647699c061da4256811101ea3b8432886491dd23bf417e820b09963bc477683c71df11da63b480a3015612b431a80f51dc20284070802f00d610ec8c28539021e462c3e493988ed312b43b48ef909961ec63248efc8ed300bc07080ab01ea3b843b79249021e14e49d34689a5d63bc22f5c0f51dc2008401385ea895b00bc21984ad267117ae68880dd1de22a3417e8ee8895b00bc219843b01ea3b84010802709a64e3470184ad015605a40b8816d1dca3bc47718cd71dda115c7798ed30ef2211c27684e5091e3e347f744ed8daa4d42274c03d271a2fbc2728ef7091e3e32256c02f087203d4701938d0a723b84070810f095a462c265877527263bf2256c02f086610ec21c853901ea3b8405080e1021e2bb48c580011f910a761b48eea8223380c14e8eed26fa00bc25684330c6a461405081112316473c9cc429d89d23be401784ad086646140108027053a037444990dd1bb6410a274c02f095a10cc31a918501424e342a48efb1c0613b4088844f1dda1e948c584e923fe1dd47748065000a07c2276c02f095a46142a48efb014204443d2918b23fe113c3ba868709da3ba2256c4ad23161dd470185eb1dd213a4776845b1df21a1e9be8ed320d63bca274c02d053a09fc27445eb9c0612b48c587750f4a47fc21d80a109da17ac77680a3053917ae22d845727223be2276c20b1ff200140f444ad887603d477084ad1de217ac04f80ab02da0a747718eed01ee03e470184ed1dd2082c08886872671044607a8ee101c214e40884687853a3bb4050802f19fa33ec21c86350ca607bc77e87cd0daa211c27386578bae174a276c28b09d917ae07a8ee101c249b2256c0f51dc203840b8926c853b03d477080550142038401785eb04fe0a0413e8ee91de23bac0b88073095a4a549c68ef908b6461421985390c6a0a7490e87dc8bd703d477080a101c200bc010802719fa33ec05d80bd01b2380c772816924da48bc8c5807100021dd4771806501ee03e432a44ed804e008405d80f51dc200b467e8cfb02d205b47728ee30b5a03dc32f81fa89d34e9477e865d03f5042613f802d021112b693392c7022a2fd43ee42f9a5b20a5617881fc84631ec43b987db0f5a4b1c0cc82fd13d207a414a895881eb00bc27680f505f23bd207ac23109d23bf41468ee9095a0a2477582831dda4ba436482f101ea047a1bac1911dc903d611884e91dfa0a3477482891dd6066400d82831dda4ba40788ee3051e3bc41ae80f306ea17ac07a80e1005a33f467d8abf0cae04d43d887db13d208f40ea855d19dd195e11884e91dfa0a3477482831dda4ba41448eeb095a066405081eb1c06015c9be85eb01e23b8c038859d0cae1dc497084cd0992107477b8ef91ff245649c446578b3a08c42748efd05060a3c07980f105120dd47718ef11dd60d7400d8eed051a3ba49748abf03320284701802f005a4a8441089e9044a08f433a81d52406185c3178ef71de60f142378441007a0fca256c23109d23bf41468ee900ae03c4771828f1de20a24775835d03320a0c776937d0bd601c405080e1005e1f1496392a124024a541128135099a19d425644ed89d23bf407a80f3275113a62f5823101e23b8c03880f501e6028467e8cfb09d23bb4140827d04fe3bc47758ee909da1f1432b86350fba0bcc7018eef0d0e461c77a46879dd2015c26892e1271a031c77c8ee50766221c9688efa8caf08c42748eed04fe3ba40788ee305023bc413e8eeb06ba03cc1ba86571dea18e44f54657846213a4776827f1dd2015c2f580f11dc601c405084ed0cae4b849c68ef9005e3f42276c0f11dc608c42748eed05023bc413e8eeb06ba09fc77481990bd60284070802f2542480411281350cea19dc256c59d095913a607a80f3005e00b467e8cfb09da3ba42748ef50cbe10e408b81fc89d303840788ee3046213b4774828b1de20a14775835d0bd64df403880a11c06014c26884e9247604d42ce802d01e603d4344837505261a1c77783a122462ba477c915b07751a1e07980f5005a0c4c34381fc8d1333f467d82151dde0c4c0fe864f228513b697484ec8cab10ec54d44ed805e195426584d11df213b477a4655a6fa380c2f5805701e23b8c03880a1252a) (q (ReplayFast.packedGroup 6 0x2bc77c81d91dca1e5470141d9822a0424776818f01ea3b8409e8ee90da602840888ef50c72334468a8ef08213044477a813d1dd218e408a86d3031e03d477080a10042009c974810902d23b946cb8e0325ba3be208ac18f027a3ba40888ef501ea3b8405081d9022a077c77e863919a23bc414082871dda3bac97492e7242e3be43e688311c8a3dec77b91591de504560c7813d1dd2044477a80f51dc2038404f938d26fa3be477685eb050609f408a8efd1dd61e9431c939683bf063c09e8ee901ea3b8405080e1051e0a247788eeb02e20bf449341d9831e04f477480611dc603d477080a101c216bc77b807503b2077c77e828f1de205c460c41df83b2018477185af1dee16740c7813d1dd2044477a80f51dc2028431c8cd11d3a3bc433b82871dd507660c780f51dc2038404f938d26fa3be477685eb050609f408a8efd1dd61e7c92f8200831f04f477481111dea03d477085390a763bec0c7938d26fa1b4c77c8eed0bca17ac141827d0b9a3bf477586390fba49c4100418f82223bd407a8ee10a763bec29c818f02d23a5c772418f827a3ba40888ef5052a3bc40c78281050e0a3c7768eeb1dfa01cc0cc863925d243ea0c7c539047603d4770813d1dd2063c17b8eef05e20a5477881111dea0184771805501424b8495081d9049a077c9748eed075a3d2c1ca8eeb06b626ac11e82b2849b04f477480611dc603d47708055014200b49458aa11dd606541b48f291e963b9c682823d073e47b477641d98c6a18e49a8418f8a7207641268efd025e063a14ac0f51dc214e409e8ee90142038417e81d9049a3bf4097922e831f03d40c78ee0849b076409e8ee900c23b8c0888ef501ea3b8402a80a1004218e411d92950fda4a4496392e903e23bb400980af0846220c77c423b80c208ec77141d980c23b8c0ec823b80ea3bdc118c5af0ba907660ec8eed027a3ba407a8ee100aa028494a92c704623bf41448eeb25d21b22118c1111dea028431c92e903dd076609e8ee902223bd407a8ee100aa0284141827d1dfa3bac31c807323ee1f7209ec1d901ea3b8409e827f1dda4df41458ef102e2018477180f901ee33f467d824d26b9076609e82851dd60a3477e8073014209fc776937d01ea3b8402a828b1de205c49c0846d040221943da80e1005a076477283a505f205c429c92de8403018477181111dea16742d788a31ded076609e82851dd601cc050827f1dda4df407a8ee100aa0a2c7788171270211b41468efd00c23b8c0888ef503b214e429d8efb0bce2d9c2e68ef70b3a228a0ecc13d04fe3bb49be80f51dc20a2c7788171050a3bac03980a101c200b417c413d80c23b8c07c802f00360084013802d19fa33ec0fc81fb0c8a2d6a09ac63503f504be0308ee3005e00b403980751dd63bdc345823b027a480a084cdab21d210a2030c12f1de2009c14a8eed03b2008405d80611dfa042477480f50242044477a8ee1005e006c09a84cd09923bdc1848e031dca222c1789013046104d60978ef1004e0a5477681d900424df407a8ee102da01c4090805501420384017801b25c2480410082f1073a0d6c7b0813501f616741be420180e2042477480f51dc205b414a8eed26fa080431a80a125d21fb2097c2951dda042477480f51dc20bf4097429580c23bf40848ee901ea3b840b6807102223bd405080e10042009c14186d3017603747018ef90eca1324777922f05e20bf49a08ef084033bb407a8ee102123ba410082fd1de20bc40ec80611dfa04846d38cfd19f6009c01080bb005e006c01686d11b720e747b08d6b26ce0dca118c39d1ec21c3a100ceed025e3bc40309350825f07649be80611dfa042477480f51dc205b403881111dea0154050802d04024b844508655025e497c29c8eeb06b608ec33a868b1dee0f14833847c8403044477a80f51dc2008401384c901760c2470192ad1dc907669be80611dfa042477480f50242369c770816d02223bd405080e1051e0a247788eeb05fa0d741188655026a13242ce8ef90baa174428c875880c3042477480f51dc205b40888ef5014218e4268806103b23bb49be82011c060bf44408ef083b301840888ef502123ba431c80f51dc205b4070827d05023bac7788ff506ba0bf429c853b113e080477d87c5271a480477c82c30269018636981111dea13440848ee901ea3b840b6807100aa028498291ff03b23bb497480611c06001492241d981ea3b840848ee904020bdc77782fd1de2076444d420182223bd426882a883b3044477a84d101ea3b840b680710142038417886d3245d0426016810903b24df42388eec83b304840848201005a0764142828b04fe3bac7788eed052a19520ecc10903b112b62f285cc8403044477a80f5005a134477e828d095a0802084c12101ea00b4084828b03f212b616880fb0a3a0df628c85d4855303d4770816d00e2063e05080e1245d042607a81211b4e00b4084938d26fa3be4776893f04fe34d4168832b1c060ecc0638ee4821318d477886450c9604240888ef51dfa134407a81211b4e3b840b6807100aa0284070802f00360084013802d19fa33ec9c0886525b220c43da85390a763bec256818f1dda37c449f8ef905a22d6c1958e0322921cbc9d685971dee118c260418f81ea3b8431a8ef10c963bf4322810900aa044477a84d102da0284038930510ca) (ReplayFast.packedGroup 6 0x2fbc77b8779108e1ddc3f7876f2492113c105826b26fa43d469985391de6156c77082a91de213b4155839f020e0ac408982f107350ac6055816d09d23b8a083c03d0ede48e43b8844f041609ac9be8053050e0a3c7758efd00e61b2426588650eaa041c4a442a99dc205c4684411189a23bec137937d088e0444775807303de3ba49748ba483df3bec2238cc312663bc41898ee10a7605c47c3411184de4df40888f31056107663028632824b00ec137937d174a019c774876f00ba1d8c092413d9dd605ac990412584de43c45d28eeb20723ba2088c447174a4e6a084c11b185a151c2a98b86802f049470181d91dda044400b81091dd2082c135937d027a18d43248ef503de3bec232872f0ce60aa43b384411de618bc773819503d648e43b790868553008401293231dc107be3248ef50c6a049470181d91dda044400b81091dd2082c1358ee526fa0aa403587c9122a1dbc3dd80ab24720f8c0f7839f074a0bc45d68ef0827b049470181d91dda044400b81091dd2082c772937d027a1f0c77d806b0eea1eec2388200827b10ec15486710e5e3bea092c13d02490df677582f99c0a3b8a09ec2f9027a3bea17cc11103b23bb417c8e0304d6015c00b8ee506664df4154806b0eea1eec1be84611de600f423e84711de222d405d84c100f2059c77144c181764bb4030924488fb4df41478ef108e305ac1d283e38bb605fa1bed37d09f623fc47e85d701760a3c778816b1d990be60ef82b1a5d23ba200bc0db1c06005c105812583be3ba200bc24d1df6036c9be801705623bac3b78763024a3ba414683e2849b036c9b74125804248e490b86c90c6a0bc46168ee105fa3bc414783af0d9619d45fd40179c06036c199807b0512479c68c805f002e3b8477a82f91df614ec035812504990be6232929c849b40dc77b88d50d1618d496b88d882230764776937d1dde044421d845b08ca11847018ef51df63bcc10a806b07820be43b78763246648e41be80db07c63ba42388eeb00f6479c68c824d1dc202ac825447181b60084364906305e23b8408e8d190a72018421043e380ba192c81c8ea50d963bac773867521e10df61be8ee90212077a1bec11108ca3b9477781d91dda380c10a937d1df610ec035876f247248cc17c84611de6116c77a83c1004211c4770805b185a046c17885390d92108477580ab00c209ac10a83a926fa0df4779803d19f214f21bec26b26fa0bc469f8ee703420854010804d193200cc77b83cd1dea13341be83e285870084616411183b23bb477784d302220c247728e0302123ba42388ee108da0b0a238c2f7111511b6010932285873bbc0888e0302123ba4776821500423bec2368eeb05861b2483182f1267d11b60888efb1dde380c0848ee91dda085405a86cf0c6a192477a8447122a133477b868b228d042605a810882233bbc776812f1df60be423880bb00f63bac236811088e33bec02f8e031dea111c463446d9dde082477d82f90586485c1bec6350d9d0b0e104937d05850be69be828f05120a347788eeb1dd20bcc10486c9058748e43b782b19c0601ac154c44d088e3bcc77a8295879a2dfa126c05b1c061dac77041df851a192c77f41d999fa33ec06e828322ca076427b818f01ba481a0ecc6491dea192c7748e030c6a10ec2308ef3007a07647778c571a923b9477880c717a609dc3b7916f2472442477341d9807a0f04106890900d23b843b7805b246603d40308422831f13dc2df84fa827b1194097c5e509f5045613f81151dea07ec31a864b1dfa4e946be938d018e3be46a18ee4822b09fc9bc40a18d3a099202ac3c5099e48cc21186391dd218d481b853900b2206c3b180750042015477588a30cee16740508eed04fe07ec0c9822506b60d7405cd1c91dc50286010937d10ca05c49844055878a133c9199269084500967728e03014602ac05680a100ba01547748eed0eca3bbc0128ef1078e4d04178921a804b017c77a84cd1dee028c056805d1dd202e40598cfd19f60bf469f8ee7056a095c0129163093a13e2050c061014203d61418df080c300ac03e8ef7099a3bd43248fd080ab015405180ab015a008402e805f1dd23bd43b2888b255a082c266801705e23bc477b806b175a1dd41cf8061073a1eec8c48ee306b605fc2eb80f481433b947018eed00aa0284088cee90213192c36740a180aa028c05580ad11164ab41788ef1175a0e741cf835b0142462477180f50bae05fc60787bb0c6a473a07ac0ab0ba6174429c859d05622242050c0bb004233f467d836700c23bdc2668ef50142174c2e885550ab2169c32986ff1aa21a0436840a1986a303c2fe865280c3140c61a819c80ab0a341478ee9255a3bc2010c027004200bc07a8ee102223bd40308ee300aa134426684c91dfa3bdc77c85af090a456c2818ee520a60a34141828f1dd23bb477892ad1c0501560308ee301ea3b8405080e10042009c0c7811502123bf409780bb00aa3be418480af1dca066c776405580aa0764772405582223bd409e8ee91106009c01081091dfa392c77681df1c06245431a80f51dc2028402a818f022a1b4c0978ca7047705c4100cc0f1de1077e0848efd027a3ba4010802703b23b947258d7883b304540848efd025e1b4c0c780f51dc202840708bce82130454369818f00c23b8c0888ef501ea3b8401081091dda))) (q (ReplayFast.packedGroup 6 0x77c00b8efd027a0dd4774876909ee063c1e387c9056a123c2688e0304fa3bac3ac849f095e3bdc7798677088211e494184228f930f141e08ef710863bca3b4c4611de60f0470184611de600f421d84d108461f24418820d0ef21da21e3c4f7031e45da1bac1df002e3bf402e827f1dfe2a346ed8bf700fa3bac77b867711b904f640981df1dea380c1ba8ef710863bcc2208ef503be0dd477b88431de60f0400b8efd09a20794701805308461f2494883c70f960adc7788ee504fa031c09e484388c2126c27b47cb83be380c67e8cfb040e0acc5a28ee686eb3bd40ef80171dfa13440f28e03078a0dd40638ee50f3e108c41492a1056e0acc13e823d1dd6066462447c989a22a947a681991dce4db4775479f9c0610ec22384fb0be23bea1bac1df002e3bf413c8ef509a2079470183750ece109e21d933509f50dd603a81df002e3bf413c8ef509a2380c029820d078e0adc1598eef04fa08f41868eeb260a19dc0cc8b6283bf3bd40f28ef9084e3bdc0ef8eeb00f6376c5468ee90f92016c7708e03275a20c43bc8445271a0dd407682771de20eb4777820d00d50dd60b4817106e9077e77a81e51c063be42138ef7275a20bc8ff879f03be3ba413887dd242e1f2c07682f1041a3b8400ac0151ddd077e3cf821b1dea07947018ef9084e3bdc9d6882924be0174252827f2016077c54686971bfe3bf403c82750cee228c77180ed025a24a23cfc4271dee3bd477c879f10274c3c774479f8436079470193ad105e47fc41492a1033209c490b80ed041a03bc7778efd061a3124140932e884f3bd477c84c91c0611149c681e500a6008403e8a8d1dd21e7c3e48eeb04e21d9c10682b701de3bbc1408efd1de20c349909291258e109c44f85390fb30bc417e93028f3f01f45468ee91dea07943cf8efd050602ec02d8ee10f96404c77547cb8992380c222938d00a6086c1388767041a3bbc1d68ef1061a0bf499092c70fb91e7e2648e03088a4e340f2805304f21e7c103820d1dce3bbc1d983ad1dca3bc40b584731dd64e0c9909291271511ce13e84728f3f380c9c692da8eb333f467d873e8da7111488743758da63bc20f2c7591dd218d40f280ef1dfa18e477a8375082a1e7c77c8df722be0acc0c78aba8f3f07943cf87c984fa0ada3cfc1e501de3bf43ac8ee90c723bd431a8375082a3bdc7018eeb0ed634cc779476b8cee134c267803d08963fbc85886170cd90dd621d87591dd207940778efd04f2116c22e84571de6017c6ed8eeb1c0600f477c938d1df61d6477484cb06ea01f405d8281270601921bacef91086175c2ec837483cb1d6477486351c06079469082b51dfa099c140827d0c723bac77a8d331de600f43b5866d0866105468083bf1dee1e7c77c8df7031e1a7c261479f899e380c9c6844b117e454a3b5ceeb1de2380c21d845b1df24e3426593831ac21da65e98eef07663b920f2c7591dd218d47018053055a1e7c77c938d0ed24e7c77a805f08ae3bcc01e876b1dd609c40cc80bb00f200ac03e8ee308723bdc2ad84c707860794770476b80be376a3b4c2ad0ed218d402f876b01751e7e31a80171dfa18e477a889308b61dae01584328eb318d43ac8769a73e3bd23acc27f07511d568e181fa8da70ec477246878ab63b82340c23f054d195613792948aa7154c09f46538042046a2f5cef50bb700842ad811a8b4f132421e8bea87534d349bc4325864a09fc2608efe864b33f467d8eed064a10e429c855b140a3b84343876f24920ea229ed38d05160a141468ef11dd63bf40b8807327390ea60fe81fb05e20a2c97f4325864a3bec227938d00620efc1e683d51de63bdc2638f3116ca3bac77e86d522a50c9622e8f5c815f4d5406382f100a600841928eed04fe02bc77783a326564e941d48efd1df214243a084c9098e3bec77a8ef70cba152487a450984263b9c3258ede815f0c94776827f26aa031c178805d062611f47708ef90752409c05791888753037413f93a5151a018477e432584e6086c0399355018e0bc402e805300420a4c19282110a123b9c9ab819f0752176c032853d1de601342d345db80ba008401a803d1de6169e64c906b1dee133477a43a9874a1dbc1d488110aa70d6c6c8453d887611042268ef51df619447ae43a980421dbc3ba88110f76256495f93311dc50c969aa82f11dda4df401083a91de20e9429e83250aa60c4c18a830b1dc24c643e58f068aa73bb41d485091de114f67788eeb00f23b8c749835d11f50ea69aa937d00420c7c187832106323b8477783a90a7a22e498c453d85e21dbc3ba92490f76044c0bf85390cad0c969aa82f126fa00841ad82cd1b22204c3b992b124ee4c641928ee08a133bb477783a9042a05cc1bb83bb130513065428edf1dce00ec06c8ee501ba3be402980bd016a4d5423e8eef0426018c95881fb1e624d1c775932126864d4a23ec2f106260c3c18a830b1dc24ad477843e3888e02d47528ee708e21dbc91983e3088e02d47528ee708e21dd43dd876f24921d8c95880171df2132402c80bd206e108477b801108fa142406c88d51dca3bac2ec889126aa4c840bf8ee11de20e7c9d1447d9dce02d477686cb11aa4bf2238c03b017a2f4c0338ee50422036477643e3804214e429d93088737008429c853b1dc20c7c08e42b184164df45b941079de600f4227820b09da) (q (ReplayFast.packedGroup 6 0x19c31a864f024a1af410a86771dde3bdc0ef8bb725263bca033ce0301de4df40768267051a3bf41428eeb05163bc402a8ef902123bd422281f31dce019c265807306ea24cc779803d022208547778ab103dd0446701844509964df40f2410980ce015477c80ed050a3bac1468efd1c0641ac3288ef3082a1dac77b406781da0a3477e80ef00aa3be41428eeb00e60a2c7788267016e4df4701843b03e63b9c033811102123bd2088c43b09964df470181250c6a24cc08881e58da641c43bb93170fde341a088c933033e01747018021006a00f40198ef307ee118c0eb81112381049636a81e504f9019e70180ef26fa03b4133828d1dfa0a14775828b1de210ec0f98ee7033e015477c80b700ba008467e8cfb042a3bbc0848ef500ce0a9c32781de8213380c328832480cf3bcc70180ef042a3bbc9be80ed04ce0a3477e82851dd60a2c778843b03e63b9c02a8ef90996014c20b83c108ce019c49980af06263b94770853d2522108429c8e9680cf380c029802119fa33ec31a864511120424948853d1dc10156076828b1de20a14775828d1dfa099c077937d1c06049421d81f31dce015410a8eef08b611942308ef51df63bcc4c8811080ab10ec1428eeb00e60a2c778828d1dfa099c9be8e0308b6118477a8ef309a20f0401e806720e21dbc0b7816b246601547718ee508423bdc2f4853916cd07de22d8ef483e701cc029803b042208fc0cb80670ede1ddc3b187ef21e226ac09e82a506f61ab4432412581da0a14775807305163bc41468efd04ce03bc7018cfd19f6049477a8651124a10cc20a83d91dee1a5c267867703e624cc17889b312720c747778ee102e249ea0f9ceeb0526380c773825d04220e12092c0ed050a3bac039828b1de20a3477e826701de4df4701805309a207dc0928ef725ae0f3c24d91590cea40142078d1f009a4c1477387db21e1049607682851dd60a3477e867703ee07cc1458ef1016e03bc9be82931c060a9c1ba8ee70fa604941d2879f1dc90dd60cf804d0c5e24cc337902f03ad0a9e02e8e03004233f467d8211042a3b9c777819f12660c540ef41f783e603b41468efd05163bc413380ef26fa380c779803d088207dc77b80550ede019c10882151dce3bbc3e1811083ef380c779844103e603b41428eeb01de0a4c0fb893315863b9a0fbce031de6110401e81f301da0a3477e84d1050a3bac039828b1de2099c07780af1dca07dc10882151dce3bbc088872f0be24aec27a41f7a6fa380c8388d1f22b507ce076828d1dfa13441428eeb00e60a2c7788267016e0174077937d1c0618d4327864503ee07cc1ba8ef710863bcc01e83c108820a9c6cc43759dfa134477580730526380c2348677078a1a5c1538ae5160e110477983751dce09741c2c23f15990dd69be8e0300a6008467e8cfb009a18bc8b381df03ae07541638eef047a2bbc1d0838523d90a9e31a84d126fa380c029802119fa33ec10882151dce3bbc0ef8ef3088226442118efb2522042494a81711dc1077e026862f19aa459a076c05d01de4df4701805319fa33ec0768ef924d63bdc03a82a71dea077c26683c50422085400b8ee71dde3bf47528cc316460c4c185831504de18d43228ef11dc21bfc0b892952522108c214843b088e110429c8efb1de64cd43978592854f03b477c805d017600ac3288fd083bf03b477c805d01de380c81c80bb1dd6005c77e867703be10ec0928ee71d4a2fdc48741df9c0613ec99a88fe81db03bc7018cfd19f6077c77a84c91dfe18d4325864f0c8a3bf413786d503ca09f410882151dce3bbc3f88cc316460c4c35e8ef106163b8433a86ff02e203b477b85ab203d09f69be8e030da600d4003803d007622247798ee7105e18bc0cf87ef03aa08f415341e59c061dbc9198c16827b09a434040ef9dda04f40778ee904fe077e32883a881df077c77c8eed027a017c07784cb098e3bf477b828324d503be24f83751dd609c40398e0304fa083477781df1df24e34776813d00be07940299295258e1f7417884731dfa0a0c07780bb1e460eb47b844739dda07941ba8eeb04e2077c77c938d1c06014c24f8073252a4b1c3ee82f1027a017c01084731dee01f405d82810eb33bc4361c2fd267d11ce77681e506ea3bac13881df1df24e347018053093e01cc94a92c70fba4c143ed938110320664239867705021b0c11283871de1127e1ba8e0304fa08347778eed1a360c32239c073260a1f6c9b88c4886eb380c13e820706ea3b9a13eceed027a017c6ed827d1dde077c77c8eed027a017c0f28eeb242e4b1c24f80bb1dd601f448684731ded127e7758073271a380c029828305023bf4778830d273909f60ef8ef91dda04f402f81e51c0609f477383751dd6485c91c876f093e3bdc03e80bb05060a0477e8ef10996358224fc27d1dce0dd47758eed03ca485c91c876f03be3be409e805f1c0611a42638d611de20a0405d890d08e7190c32486971dfa19dc487437588e63bb213ec1df1df23bb409e805f03ca380c13e876f24724d3c6ed8eea84fb380c9c6934883bf3bb409e827d03be3ba213ec27f0ca23bfa0efc13d08b633ec67e83c7002e3bf402f8ddb1dd609d40c78df7091e07940cc82b505021d64778849f095e3bdc77984cf0cee0f0c23c883910764b1c3ed88630fba08941c386c2827b079467e8cfb1dea) (ReplayFast.packedGroup 6 0x132409240ed80c23ba47018055040e3b9c00b80b984920aca02ac0611dd20b0c178805b2472005400b80d91dca037477c80bd1c06014c02a88b70d924ac477580b9073e03b40778ef102d6475413b939d0c6a219477e86d1098e1a2c77b40ef8ca6005400b80d91dca0c441b48eef196205741a28f6302ed03b60308ee900b648e416182f10d923bac00a80171a0a3b9c3d78b971de102e60308ee900b648e416182f10d923bac3298725002a005c06c8ee501ba3be405a8e0319fa33ec4c182af015e33d48bf81930a8e07a477d80a90e8102be0308ee905860bc402d8811002a005c06c8ee506b60e34778816b0a81018616182f100b6204400a801701b23b9470184c1063e0c4c9aa8ef11dde0e8c030835b071609ec3258efc80c3380c00a801701b23b94161831f1de202bc77583131dde0e8c26081f519ea34141578ee7263a260a02dc65300c2194c00a8e03002e016c77484c10e421dbc06e8ef9017a02cc058802119fa33ec22784711da63b9c779880b033e0c748b3405b90ae1dbc00a801701b23b9406e8ef90ca614e405e8e0300aa081c1068ee71dde11b477d844f0bb22f4c7698577006a3bcc28f87a30c5e3bac5d882711dea13244a683170619015600a801701ba3be432980bd1c0632b477d85511dea111403540178ca6049477680171dd209ac701820b0ca614e402a876f246648e405c80ed00b607ac009842481db194c29c80550ede48cc05c8eed002e3ba41358e03041648e40108ef9099210840098d2303d102e678b865280c3153477d40559c063bb400b8ee90416194c00a80bd0a9a3bec223806a802f3bb43298015017a02c47018021185a1c94189831d1dde085400b876f2631005e2ed8ef51dda0084616831d0ca61c9467e8cfb002e191464040179022008461683131dde0c7c7788015016a3a94773930d1c0600ec10a826d05e200541f187eb1dfa02949aa811106123b9200ac0151dea380c07780551dd2082c03080ed1dc205c4778805f233e3bac05c80170ede48e4364810b1311005e05c80171df2005477a8e0301de0154774820b26fa019c0358ef308761df205cc0171df2005477a805f1c0603bc02a8ee904164df405c8ef1233e3bac0838635242e48e43b781ef0aa24e3a0f7ce0301de0154774820b002e3be400a8ef500be02e4778919f1dd6041c31a921724721dbc0338ef3085a0184770816d1dc601e42aa854901764d64454410781723bc400b8ef9002a3bd470180ef00aa3ba4105937d0a923bec227806b1a66041a092c55b1de902e603080151dea05c43434061802e3be403080151dea017c07780551dd209ac701820b26fa00840928eeb01723bcc01e844b00ce41c43b7800b247207a4178919f0eb102e60928eeb00f6005c77c8061002a3bd402f80ef00aa3ba41358e0304164df402983cd01724a5403a8ef7233e02ec778828903de18d466f88bb087622920f7c01503cb34cc77a40b9824a3bac03d80171df2005477a805f01de02e4219919f01764614778828919bd049600b8ef900c2005477a80ef00aa3ba41358e0304164df4029807325164a5431a92b100ce3bcc1e684330173380c07780551dd210ec1584067807a112c8874017802e005477a8e0301de0154774820b26fa02e431a915f1de600f40338aa31071019e0f280151dea02e431a8433077e049477b8efd00be07bc033919f1dd619dc030894708f104b60b48ee48173049477b8efd002a3bd402f81e503de019c8cf8eeb0cee0154774819900c203bc1358e030416008490b87c52542497c112835b09ee123c23d859d025a02e20f7c1251dee01d400a8ef500c2017c07780551dd209ac701820b26fa07cc94581ef0d1107ce07780551dd209ac9be81251dee01d4701805300c2005477a820b0c6a457c9c28ef283df018407780551dd209ac701820b26fa00843f682f10d85019e778816b00cd079600a81f6824b005477a81ef002a3bd431a845b00aa005477a80ef024a3bc40308ee904d64df4452853919a21a1a092c0151dea017c70180ef00aa3ba4105919f1dd6116c20a86351086485c7799239007a1dbc7fc844d24963bea030c0151dea079477c8061024a3bf42678ef703df116c20a41e581de0154774826b26fa380c10580ed05523bc400a8ef500be132c2638efd1dee01f45d34125802a3bd402f80611dfa133c77b926b01de0154774826b26fa380c10580ed05523bc48cf904308b62292030c0ef00aa3ba4135937d1c06082c07682a91de2005477a805f00c22e9a084c649086d03b600a85ea80cf23cc772405b8c72017200ac0151df2016c02ec0171df9016e70180ef00aa3ba400a8ef904d6082c9be84271749005607780551dd209ac701820b26fa4b7422284c91dfa1d9c31a80151dd601ec14480bb00b63b8411d88ab00b9005602a8ee91c0603bc105826b09924df422287670c6a4b7477e8015040101760299344802b0154774819900e61324701844501de09ac105937d00a6008400a9295194e4b1c29c87d903d100562648e03088a03bc02a8ee904d6082c01081711dc200540f487cd24721dbc7fc8007023614e46a9401582e23b8402a8ee905e20bcc00a405581de4df47018053004233f467d805d01da02dc133828d050a0a2c77e8eeb1de201cc02a8ef909961b540848ef5088a07cc773819f0fe2)))) (q (q (ReplayFast.packedGroup 6 0x5405980b11c06008467e8cfb00120014774800700460c3c18c83211dde08541098eed1dce067c02ac0ed022a3bca011c0171dc2005405e80b51c0607e40ff91d71dce084477680dd01b2194477c8ee51dea008c3ca400b858e0bb2003c0171dc20154096805501de1ddc3f7876f24661d8c00b8ee102da3b8c00480051dd2001c0058eed002a0c2405283190642041c77a810d1dce044477581a706d23ca40508c428223005405e90f1027a19d436a91471df9043600a8309016a02cc058802119fa33ec0cf80ed1de604d42d34107802a0c2400b8ee102da3b8c7018cfd19f60c942d6865e814b005402a80ef0ede1d8c00b8ee102da3b8c00480051dd2001c0058eed017a02d47018021014a3bac03391d71dcd029670281831e95019e0cb8b7480ab00240028ee9000e005c7708015017a380c0299245000600ec9178ee705e2019a003c02119fa33ec039807500e23bac77b8ee3034e0da47948c4323921a742d4873e800b002400b8ee1002a02f405a8e030042001c0838ee7032a00143b787750ec648e43dd81e905e20bdc77780551dda2dd477580a5073e0ebc7728169257e27b40a4807105f1029670181071dce065400a80bd016a002400380050ede48e40f482f10ec601547768b751dd607ac00b8ee1014a3d2c0f3816d1dc5041e0038009002e3b8400a80bd00aa3bb4083839f000a1dbc3ba8777021a1eec3f78ee5055605a43c54005800e005405e8e0300c603bc0008004821b48e492480171dc200547018021075e060c77790631a060df2083c0551dda001c00480171dc2005405a8e03014a00140b681691dc63b9418480ef0ede1de491c8847020e3bd496e8efd175a0bc41cc86c90539041e00a80171dc205a4772830902da3b8c0038009016602c4701802119fa33ec2d68107021a3bcc27486d50f6213b2086c04d079a00cc0c981a503d6156431a8c04820f005400b8ee102d23b9418493951c0503be00a80171dc205a4772806b861202f47018ed300d63bcc441844f1dea2cc477d400580aa3bb400380171dc2005405e8e0300a6219494a924516ba1dbc96380050a7201ac0f5843b083e18d421b8ef4814b005c7708015017a380c0398071014a3bac771810d243501560038009002e3b8400a80bd1c06036477281690eca486c77782f1075a002c039807125e1002e00b8ee1002a0364772816901ba3be405e8e0300a62194922876f000600f40358cad15da3bcc2228efb0a72368c77a40078012005c7708015017a380c029820b040e08347768ee71dde037406c83ad1df23b940b4805510ca4a543b792911da6002c7798007000648bc57681e30a72222477a805b879a336202ac0171dc2005406c8ee502d201cc03892f700a9002e00a80bd016602c4701802119fa33ec76980651de6113c222862f009a3bec77a8bb10e5e34cc6d183cd06b20b3c3c44009802e3b8400a80bd1c06014c778817100163bb406e8ef900123ba417e8d3f00b63b9a004c00b1dda002477880af9c06202c773803b002a130400b8ee101ba3be40b880bd00a624fc88181a91dd6193c99092b10a89002e0048e030016084410580af1dce067c774400b802a02f470180171dc23bc40b8800b24de3ba2005c0091c06002c01d8ee700cf067c00a80b503f1002e00b8ee11de205c47018053002a02f4005924480c3380c01e80668017002477880171dc2005405a80730002002c77580611dce068405780670ede48e40778b231dd103be17e81e8815f005405a8e03041607e47744067802a02f40318e0280c3002400b8ee11de2380c10880611dd20bf447c4061a6d6002600b8ee11de205c400a80bd0166380c01082f100c23ba4057807300ea00247758ef7034e019c77990751dce03bc77c80dd020d03be01080731dd6069c03a8ef7002a02cc83a8ee700120bc400b8ee102e202f470180ef020f041c776410b8bce2d9a083d26d2432421a077ce0308fa3bbc10988b680cf02bc004800105e2005c7708171002a02f470180671dda037477c844b1e0e0192033c0af00e23b8c03a8ef700e63bac00482f1002e3b840b880151c06008403383091dca0e94936931b0f4a05243b9855280cf019c91981a7002a02d479893790215019e701844b19fa33ec3b7884100ce08547988eef0c961914391830b1dfa1bfc83985b1091e30ea057c2f1002e3b840b88015017a02d4701805310ca4a543b787b52522499c08380af01de3bb4779806704223b9c8568ea502173bd431a85a6820f005c7708171002a02f4701805300423be418480dd1dca3bb44a083a51b0a3b8c99992be81df005c77081711c06014c00a80bd10ca1dbc17880b30162008467e8cfb09a602bc77680df24f63bbc185831501da3b9c983906b1de903b60cf9166815f005405e8e0300a6005c7708171252a499c178802101b21304772872308fa250495a8eef1dc60b34998903c80c30bc400b8ee11de205c400a80bd1c06014c9378d3f04163b9c77680dd1df2016e02a8865252a48bc3b792c70006003c769806503e23bcc222863503c9015600a80dd1df2005c77080bd1c0601cc0048eeb24da1e8c8c58ef30eea3b4a00bc0611dd20b0c077805b002a005c06c8ee5017a380c0298055040e08347738eef06223bc40b5827710ca01cc7758d0501da0e7c05740ef802a005c06e8ef90ca6) (q (ReplayFast.packedGroup 6 0x14a62948fc306110b8e7e182e28ad3263419f89bc8aa71bc437486f70dfa4dfa2a2c0f30239150609f85b28a7b1c343848bd08747059c1d1450982ce3602276c169022513a6382891883b71cdc0ed44e582d24afa262c4cb20e5024630b8090898705bc69544c1899a4932252c49126bd0d562de8354893f1ccc0bb447f89924e1a23ec5e11eb111ee2e18dee83bb361c0ee447980ee2cca239c733220d11c605f912488db00dc818442d81ae4a1a180c1a1060110a60718b4c884f031c5bd442585a22e8a1ffc71b1a9d0fde16c8ad287c716d4730429780ae0a5a1a0c34111c90c4e189863a87b30f341eb85348757034c6d043a981a60eaa1d1c0c11cd50e860b691aa873709048d6438b80960f3c253840e870b16bc901437d8dde2402083c1070aea111c221843f1d8d041e083837d089a1124767437da26e113c7614107820e44e21bdd24722410dd614581fe86b317f42af43558b1a14c2192c5c11bf636fa190c5c123690c7e3518d50863b17dc8064107820e44f218cc7350a1e3a6465543178b721a7c23f83fb09850c5634a868f05121b3a189c3130ada2d2a189ca0b0ace2832187c569147e28ba186c07316d90c2e9528d5486130afc17142f9837638d417242e986560cb41458754858742a41ae90bc85630d4c17486f10e610aae37e85110a26455c17642a98d3639620ecc69903b10a9e3328ea4853b13242724285986e30f41f48c6284fb1d0c59c426b8e4e32ea11dc23b02c908fe2648794847716ec2e085d0840317dc38a86e083ef0afc36c41ef8c96436a02fc05f16f107b60f681ef162107d64e4833b13e507ce6aa918483e302d40c541ef960207b41f38b0483db22c458041eb92e628cc07e89be83cf034c04d41e5898a16e490184bc814720a43b88421014601920dfc379070e30820d4ccdb241e302a0d3c0e5202d067e915876d201905de34e8ca4827b0b145da860e826b1cf45be895505d904b60dd82e51fda1872092c3cf240504562508dae82231bbc37e832a821b1c0c91041078aea112c76840ef8c16181433540ed8e021c7c8df8e4906560ed42528b5721f902e635184f68167037427d40af81fa46ec29440ad87fe3c92052c6a10c65028610e91dc80d71a74115869480cf035c04a405d8d4629ea02ac6a90bf61f7a011c0cd0ca9008625e86a3232e16e426240178096326200ac0d5049634c2004c4a10135001e34d8d88800b001c17880231dd2005c7708005002a00244058ee726d24b2a004c009000a008400a40078012001400a800700433bb406f826f00b9001e0118ee9000a005c7708015016602c4701802119fa33ec26080671de2001c775936904ea3b9c77e880b033e196c18c8054800f019c77880231dd2001c00b8ee11c06002400a80bd0042069c0308ee315f200d401d8ee7198609248344067802a037477c80231dd2001c00b8ee11c06001405680a9017a09ec9d08efd00c61dbc96a925880c30da47028f29239216ec4904023800e005c7708e03000a02a400a80bd04d609e413b82711dda3bf47788eeb00463bbc17b927723fe018477183691a0a3b9c0f68635181d018600b8ee100463bbc17b800504e23bac00a826b1dda001c70180bd15f200f401d8ef30f463b9a011c0171dc2380c0048015017a008c77393490ee21f0401d800504ee3bc41358eed075a09c4775800700420acc11e81bf05b20d541788af91dc60da47028025a1de4722011c00504ee3bc41358eed075a09c405c8eea800f001470180071dd209ac13b8271040e08347768ef11dd63b9c77783ad0171001e00280ad002a02c470180071de209b49b1827b1dda3be477e80af08fa14247774007800a02b47018023061e001c9b08eee8013001405680151c060364776826b04da3ba47788009004608440038ee68013001400a80d91dda09b477882691dd609bc77e826b1dd202a40048ef5004a1dbc99d853907363a5c77d402580d60052004c00504da3bc41348eeb04de3bf41358ee90152005405e80b11c06008467e8cfb0cba23c418c8321201214e498c933b0edd001600b8ee1002a02f47018005015603b400480250612132c0528efd1dd21d941548eef167e3bc2004c0ef1dda380c10580091dd1009600280ef002a037c0128ef71dca028477a80171dc2380c0338ee900c21dbc924923908b6229420a85390c6a4cdc4484025802e3b84267802480c33b940338ee9002e3b8470180ef002a037c776800501423bd405e806300c2116c0018ef322be1df431a8539239e462c448406781da005405a92f91c0603bc77680ed002a02f405a90870ede1ddc3b187ef020e3bac3cc80671de1041e076800501423bd4328888e801303bc77680051c06002496640ef800a028477a8015016a4e9477e864922c903b600280a11dea02ac00b8ee1002a02f470182f101da3ba407784cb098e3bf477b83d50c922dfc21c8ef30a72444c76940ef802e3b8400a8e031df20c2406e8ee511163bb2076c2f101423bd405580171dc2005405e8e0300123b9c0528ef901ba3bb4843876f2492044c29c8924814b028477a8e0309963bf432e83248143005c77080150992134477c8309004b009477e4009833e005405a81fb215a192c9ba8ef4800f005405a819f03f61c8c05980b11c06008467e8cfb061e0c647779167042a3bcc08a8eec800b) (ReplayFast.packedGroup 6 0x29dc1a98cdc966732ec2ca8ad89647490421e8eae9633107c5fc419f8bf61aa40cf4b11a4f240aa27cc0db09f12c1e1f590071ab12c16625875118a52c0684c8eb5040e431257dc44120992be6316866c95df072c1774aed8ea22ea256cc7310de20baa538cad914e124b626e892c95d30ef499283b695cb0f9c2284ad98e8a29d2496c3e7083e114236dc73515b1149e36d85269183072c35182ed11821bec49648c18396230417688a90df62e2256ec5fb0d6a403256cc6a10e06473256bc73523991f266b187c9081222a2569ceb31d7219dc7484ad18d3e49d2202c40505d5159e4b5856712d92b060dd8e1c91631e7c48383fd116127d66ad89f48d2b475c8818c4e80bb32a445a805c8aa70bbc34a879e84bf154c12f48c795822b5c0dc8b3c8cbf197c51b41859ea6289c0c28a248d87033c79e4043817e010a202c6fd0809181e30186068123171c04840d181a21b0a1cdc0bf073508fe063823e915722ac389c9070e25144e48385128fcb1ccc3f24139805e04e23b5c73b02c915161b2876a8a230c6c2a2447b8a2211ea076c35101d9067e38b819e9177014c92247058dfa231a32ec737117504f6383813c846f09bc32e4043808608da214c03908510c663828318959b03349964ac981a64852561d20922d10aae95182aa845b3dc411641858e2a0612458c8b105dd279e732811c9157241c45549e593ca159c4f34abb8e421bec55d88ae957f0fac1f48a1c8e1302dc3844abb885e1982558c08d083529ee017842f14f5101620288ae8b0316f42c047dd838e27f2389c7dd1eae073c3894aa593220ae612a82b88ae715cc37f45238bf2148a551c4010a6d2a867878f0b1c2240a254fc66f05d52a1e0178a7b8a2e234a536c6fd0596234a51fc8af05d5283670089ca93fb0b2417649ed803e02524aac95504bd215e07e8e4e8e27071c42145138b8a358c38985310a26215a4f4c12102a527160ee83b893871a7c84442e3857e0b8a4d9c5b50a8126ae0c38ffe92f33cc44bc4991809205924c1c9970e8a264a13ec74b04f91fae35087ea92f307ec13f825e92bb02d427c4959816a025a4aacccd04c125366968a7c8c0f181c2e1432b82360caa4a4c5b50e7d1a4e01881d5803e07520d7c1af0d25251e879908a928b0b141a6832a86230c4419649298e0a1bfc39d8530924f334c0ee4393872602ea471d0fd11c50c46162831105d5248612f892104c1243e4879172924b109461542e389fe03f41718524859f0b3c37f460d8a2e18322f5c339045915d68ef818c870315fc2ba43798126171c0b04325830e3f5419241bf86f22ee41bc81bf17d10de62f5837907022f1a490c04903ad246676a8238922b0cfc4da490f82563f82484c0fb080a00ca480c5350f92144c28881c9038600ca47ec3bd1a5e0eda0b1d1c902c523ee173869491f3184c4b448f1812a12f2473cbc30e962f123d8c0d5013514763d8851c8d031ec434047598f621d6228dc7b10a350aae3d882aa864b1ec4192460d8f62183209ac7b1026904f63d8813c91bf1ec493540178f62005a46ec7b122cd077e3d881de91b31ec483a40f58f6203d246ac7b11b75231e3d88c1c91771ec46b5422d8f6208b245bc7b11d6d22d63d88c9891631ec460f43398f620ce2457c7b1171522ae3d88b7c91531ec44a242cf8f620b3a451c7b11ec1226e3d88dda91271ec46b9488b8f62467a444c7b119ad221e3d88da891071ec45d348818f623442431c7b11be1215e3d8915681771ec405d40338f6200ca421c7b12291184e07e89b48553184c6da4091863e0aa4048483b914a1982419c311023d20be3518ca49053182c6e448198b8e42d2409c21b0d21091e79b824710e1204607991f48fe30274498804903b1184e3d886128d131ec434e8689045603d434947ed8882433a0c2c5fb03091fae0e582648fbf1a7c3ef47e58d361f7e2df8fbc8f931f2417647dd85da1bf47ab47138e260bb23edcfb31c56081c7d047d98b2246fa2dbc5b71ba91f4e10390008f9b132421047cb8b3a04c23e4c6fd0a691f163508d568f63237c3a288e68f5f1a8443047a5813e01923d1c47124320e823cfcf570f331bf41754795841239b23c5c66d0f131c6c398477384223a2a3b6c6ff06d645fa34ac04d1ad10a263478695051245fa3b5c2870aa51da62e285368ecf2c6456c470d8e1a3c723b2c67721fd1d6603c80ba8e1b3c6c0a8814b1e111c2e0a684c2897f1a3c6f542478fca091a006cf87001a12fa2d5c5ab18751c266eb83988dd31aac63a453d8e1614f2370c5bd0a6d14768a485348a371cd437f851d0a3600ca364c7391afe0982361c4cb0daa139a094c129008908060dd8dc104011af625b8da08d5b38fc72a81691c791a261158b608d0f11fc6ce8d648d0301ec5a3466f86ce2bea30ec5f7037618721fbc3f715ba06e40dd8b428cd72b243a68ad08cbf25dc07e89c28cbb132c69c465b9ed6001232ac02502b9194e03982692529193e2609283206d19166e182188c77472c017918288a315948d2883308a1183e3a882768bd70e045ff45db803246da2e1c43324f916c63628d888b5b06ec0fb428b82220a2c1be459397062a7c07e8c028aef02fc67545758a1a37b22b6ca3912f203f44e242e98df60ba22b4c56913f909de5018993067e270a139c27704e642a2184c7fb0611))) (q (ReplayFast.packedGroup 6 0x6141a982ee8a37430422290c4893b1b3c348418581421ccc383851b0c5e18b42d883530ce2165c0ee8185113a28620c2c0a10a3616c41a9867103ba06147cc41dd914a192460a4185830a16c424e83530626165c1a686950a3618b431780a1020e23ec0ee449d9066238a0eec10706a619c4163839f0e0e0b6435683b90e661cfc1b48d0103ba16a424e84848d5b250c35689690882257c83b904f02963faa356c6ad1ca238e47548e671cbe038c02380cd0296484a2d8ccb10309146e0c28ff30ce50f6e01e82f71e05075606c8d0c830b028439981d50ce619c407781c7039618bc3168597030a0b9c7de83db046602d42d8818f14e10f6e0e781c725461c1c80286470a3617520c2c6c503aa165c339862d0396071c05080ef0ce2061418983db0d22242c1da43db8c961fb413e41dd8e66340480283db0c810756362818501421c1c1a983b503aa46fc39886ed0e360e748b88c0f050e18b434841d58d8a06141a983b50e0e07540e581cf0c5a07720eac18506a60ed4050866d0b2a17b40c4849f03a9061605083b301b234143ee86730cda1c6c0c289450e611f760e587dc928b0ec406c87330e0e165439585ed128a1cfc24f880b0d323484336860b197a229434b47dd9a424012362c0a114ce2a7c33986710fba072c84b83b912164014362839c953f0d4c1de4a678142341453385970ce623ec3178d0114e3229450c4a6786a6425c5744a5383c62a82509cd2d12f9278649f914107711dce3b992051cf2082c8494773a1721dcc84249479cf2429422290a284fb09f44ca489d8bde2d2244ac1032231212e88691148ecb1d94745466b9a5a19aa3a1cb0d0e862c2a3b2d0d10896437a1a3c20d17760d1c40487750aee3d042258f44848741fc799824321510a7e14f820904162b4a14fc29f21ca1d94882429f841a0a7a41fc83f1d12110c742483f888e113c86b47ed98521fb4104820d1d511fb6745821521711ca64a38e8a8a7b3a2c86c844521bd0c463f68310814302845384523837239c2135c80b23ae0ed212fc6ab14cd079e05286a104be1cfa050ca13001602843938313107e0ccc1a6853d0e52227442588950b2e20f413587df14261f7438389e10472079c1f0862b1f7a16d4393874b0a4632420f3c7270626165c93a873d14a60ecc0f38d2d238d294e2f98ce3229a0ee24f0c6a113c21cfa12fcdeb009612dc35e8dc71a8e02d412f4a19820e3e62509c26b0142225431687270b2e0c4c41e8fbd13c316d42ea426b84d60282326c64d03e525a66bb820b128f434422090d8907f0bbc05088950e4e165c189883d0c5a251c41f85e31f7920fe41f89690769267e05a818c92d3251c65890970ae9251e1de883f81422254316862f0e4e165c189883d254e23ec4a38fbd0bc620fa4a3c8010e4e165c189883fa12e20fc1db8a9f020520fe4b2896919160cf44af419f892e3da20c2d1c113cd0286050833305de061433980a1066618b40cf8597062620f441f8fbd0bc60ef20cfc1850ce618b431792a711f6165c189883d197645e47de85b51432067c53b48fb8ce6338c05987df0b2e0c4c41e418581420ccc0c282ee90770854109820d20f90c464f08e8884ff0a3c1ce418581420ccc188871b0e6216540c285e7077907564a382eb0df60b1c4cf418581420ccc188871b0e620614050831124f24a9c199871b0e62165433181d520da03642f885ed24223ef412b82b505d61a9413f86fb11f620ec25e41d58cc60ccc5098a5305d61bec16481d507fd294e199871b0e62165412b82eb0dee177e2ef8fbc9427425c8eb49e19d0610f4742429f853e3aac33b8e8e933f475c6b482f5003e220c1ff43118366028419987070cda18bc0e5862d039e32c45298293254e0c4483680d9031a10dc56287310dd617bc0838a171426267c02a89e0958b17c42f6873f0e6a367c022431186220ec45744a53866632c438383bd076a0c440ee87310dd615d42f784371493041c56341dd8b2a06242f6809503ba1cfa51dc20d0fdb1fb4225844521991fb63f690d6947300e401b80049453384c70c843d1c2927ae584874516191b3685386cd216d278e73e8e869353031c0bf4063869620243ba80630aee032c7af84411eb524b62258441204122fe02682ee90ef0ef42ba83b488070d342de8673080618ac7de920d1dae01141d791e109ee17ca43ac34d1bae3c8a426c5bd0c5a14d437a8fbc901f20dc413843d105510161fe84090c5e20321bdc37b164640cc75a43f987f21012406c34d1152002c7914499917e285a237c3531962451c0c6906d077a425c992433190020ed2188c35321160b1438f83911d4a0c420c2c35320da0ed406c8786814302842b0831306a62b62050cb3301420cc40c2419f947229245148a5309ba0f9c7a9846f093106165998a770143061456280a0830b028438881850cc6067c27f8e630bf71d14533418581421c441a990970cda2bbc658881f0fbe0b040c2819f8e8a292a0c2c185033d0b063a289de830b13fc38c82c1030a0e1c53785fb0d522c62388c74514750d7e3a28bdc833f278c49689ea830b0b040cf821d06be0614407419f92fa067c4d44185909a21dc0c240a1942e291c84b8a3709fe0d4c53c89db1cc61c44532887515de203465889ad014227ba388c71109fe398c7198a650cc629aa599cb3306a6) (q (ReplayFast.packedGroup 6 0x12ee30183fa890307b4203c1cf038e189c203446f81020b9c43a835300c61c1c0f681cf038e189c237859b0ae220f4203447583c625ca237c08103da073c3178627038e0b9c43a835300c6147439d84e90ce104f67078e0908823c4c002813d029a3dfa203c67107f73574306803287970d4c33842b1a47a3f942208fe883cf48b471b41dd9fde11d47f1413d9f2611047ca40818e0e07740f680810b7e1f943ef869f1386354437989fd0c6604940228c5b03b502060f681dd10ea0d4c1a680630e0e02042bf89fd0ce21c8430182ed00161bf437b82cb027a079c11c82b1075e06246168b1f0c9219441e542b180c607740f6808106a619c417686fd0dee04f438386030772152415843819c4a080c71342b18e422c4209ec6990bbd02060f681dd10ea0d4c1a680630ce21c84301813d13fa0bb400586f714da1924328842f01020ebc0c480bb0b960a442f18485021a305411c408183ba018c17686f7001627f40f68353069a1c1c1dc866f0b9612141ce8c15016a0a1c0f3809b05620e046708080870329cc65742b18ee60ac209ec0630b7a04f41c043f988962bea1e5c2910175077643a835303ba07b4192cad107f6101c45442fb805e10420eec35310ea07742cd81ed026b04d43e441ed86a619ca0eec2ed05920b2c0058353069a1c1c192857103da0bec4cf81dd0ee6221c3f582330cd50bee383835305da0c942b883b901431bc437b86fd246202820f6c57108160f2c0ee83b90ee630b40f68ab71d9244ec897901d21a2032c17d43cb88161bc437b86fd073e0ebc337923112861dcc0f6432585da1bf443a83530a6204d433942b182062532031c06305620c941a983cb07f2165494f8dbf212e32c499244058bf629921fcc90707f21e7a1e5c063064a0d4c1e5929f0b82061c1778aa518690f2e031832506a60ac42ca879f0a561cac2e2835305d61bdc7de879f117e241c02f86fb11620bbc38385530cda127c12b8b1107690c9615880630e0e0c942cc81871faa170494f8dbf0b2e1e7c8e08165117e4c9c11a83f91db10c9603182b10b2e171443a86730e261f24318920d0ba90ac603183cb06a60ac439883250dd610143168ca50b764602202c3cb06a61e2a1e5c3cb080a19cc31782ee880b018c3398513062620f454e8f9900c60d3433985130796468c08e862b0e0e0c4c41e823509e618bc0a482d908070e7c0778edb204a42947f8803b01c603fc3cb86b30f721dd4272937b20f20ecc88a43cb80c60f2c19085d281431dcc05043cb8ce6018c3b483cb062620f43ef83df89ee035c61a43cb80c61da42b1883d09e6171c339869f1f7907764f0899f03f102865cd899480c7018c050835303ba071c33941dd80c60284018801d101904f61a986730c563ef439984028143018c05081dd02790d2e50b8a0909be283a155c70d040e2a820eec353080a19ca09ec0a1027a018c43a83530ce649d439e87c881032c2c62a8b5518722ab462e8c59053202043558f4e82ef3af421e8ebe827b018c43a8353014219cc0e7884d1086166429940ef89b6296c26e8a2080c70bbc84b813d0e660284031862f0ce619b43c483cb0a5a05da031c0a1212e04f4399834b05ea018c33980ef0ce20aac34c81cf03ba28fc1ef848111d619cc33881dd0b320bde27981071d35072688181ef2009018e09e80a1212e0d2c1e5866d038e1ccc34c8ca50b7a10dc93084f30fe209ac39389e7073e0b6465881c9076a242c03141c989e63414031ce9b06f60724188806305ee283451443cb84d6182c3c486631962163434983ff15d215d41da80d91a410d2e050813d0e661c1c34e834b24a504f609e82ee8633146c74041c9940224b418c413d814204f40e483cb009a16f484b82eb05ea1bdc45783f91f7a0ff435242f59bae0bd21edd1d31dbe0ed21e5c0a1039216f429a4347850219620e4c1c905dd0c669578e4c83c301342074063862228ec03141c9839202843169252839319b40e481e10c5e192a0f0c1c907b602820e4c13d0142166438d8663063217320e1c311041228ec7518c23087a3a8209ec2ef027a072c336413d827a02840e4807d147e0f3c0e181c900fa210c2db83cb1b5d04f60e580a1027a0784325413d8396192c1a384bb0b621a8c05087390392072c88f81c30bb6210c09e826b081e0f3492a859908de32f226dc4db09c2289a2d8c0a10e0e16c4908834a89770d1c0e580a109761cf41de86950d5a2a4433946ad83c2028229ac7990a691a560c680b1120112ee1a381c301421c1c34a85bd06960ef41da8d510dea46444428c5b1bda25542f884ba8d2b0d1c2d8c1c30b62072c325c7890ce516c62cc8a9f076a267c44382611962316a1edc7990a650d2e2de873e868f028412b81cb0ce61c6c398858d24a5018e1a588090eea0d1c031857707b5128e3a28c7885133a1421f8e82830b0614744844d219d061622784491d0502862d883130b2e061405087330e0e19cc33880ef0d3207640ee82ef0016128c1d982ed0dfa1bc434a828910523784325469591820eac3f544a389461a52325c64b20261dcc50944a3830a02842d8867303b237841e786990626165c39987070e7e128c24285a911291a560c280a10b6219cc33883130b2e305432586950ee609f234ac5b10b2e1c1c05087330ce60c4c68086990e7e00547c188948b63) (ReplayFast.packedGroup 6 0xd220f6c34b03d90e362a3881c869325f40dd899885630ac40f342c78692201c4a040ed859a0e340768cce84fb09f452b41af8d9e06bc24280310c220b1a382c86f1f2d1be62c691be8dd31c7c38086d38df21bf449246cd90d237e2362cce5081e14ca359c4ff0aca398a356cc7b05d70b1419982ea8d2b06f480a4691960e2ffc1718aae8cd72c3458b8b071639199630b88c68cb34af43a2865e8c972c241f58b1486570b140138709065504461cc81108c7712bc258876b046918c66d689368c53024c61a460d8062364a301cab902c9135e26b815e8c033684233458b944628c41f38a1081b32afc06c454b8b1616f41d785531516152a2efc33715811236914848c8bb711ec48445c5a5ea1db22d8c5b50be516a612c81648b4730d412c82348b371cf40b245999faa02ea2cbc48500d515fe0dd8b408aeb1d2c32f45718a7e146c73942e98df21bcc174456ba5e6057a2b1c5a31f2d154e23191a88a9f1a84132454b9bd217522a1c6492332305229acfb71c5e081c7d2452d8cfe32ba28ec7071955146e29f8e8504063a8a289c1a51abd13a654283b88573012415c44e58cca002a056c58b0159130e45c82e71165015614c8054897f0f9c51144bb9e263e04002434b81de0d2a01dc03b0da5120632d8f9e88f317dc31e446f8dd231ba203d1c91f8d0f2e1e58c89190d100e05a86ce8797324c5ca8c8e87131d144d7435794be1d4453c434d8e661eaa192c73512910bd689a8ec1088a44ca164c96f0e8e25ea163c233093909f63a38a6e84d71d1c5ec40638e8a276a02fcd550abd002e84b805f00163ffc0c38dbf243e017c0318fff00163d8c2e081cf021a19ca0e7d29f1b7e0a0415a80d51869072e0e781cb173d073e52c81cb853e260a0c2c9d30ea2276a06cca0b14120fbc508405fa12e0b1c00580631ec60b240c282c9058e002c0318f6305ea03641da83bd0312017c17586fd0de21bec58f826b1106073c1358693086606247b188831929036600582eb05920b1c03192a710163d8c06c866f076209f4173911881b30bd400582eb0df61bc437e82c9058e018c4058f63076e036415a805f05062c7c0e581cf839e2aec33841cb992a072a165cf630ce10b1e84b800b05d60b1c165887685db01dc2b5807d0162063c25e429f853e1b34470821513c50b9e148854e83db07b4109820d21050b2e4008ae88593002c17742919c12083455041ed9cee081474441cb8d2610ca0e1c1c306f506160e58672813b272c0f18a24810306143b2405f9cca30b2012c02500be1134227910a80bf3a9c2248ea0804b212c754400b80c614e41a6808100161ccc39c8735004a017c0c3809d02520eb4022843108d2236c2f288370712301c5a7863b09921f9c23c84891142205a094c1870d76049439b93010d6e09fc6e8412582ce05a424491ef0fcd027635d873b0e6a1bac39986f50be60aac2778129008a05f44459279075a0a6c35b86771ba2059c1ab405f804a002c040835300c6017c2cd8dd31991017e61785711079009600587350e661cdc040834d1b5e01141d783ad23c21aec35b932904fe13dc6e8832102d2301c3f3400b8016020454e81ec801702040318707013a0ecc1d681ed024a00948d18f7d0016170411a810d0d323d2462785cb1849002e04081ed024a00941a9859b0015009645586311aad002e0318875010207b404e812507660d3461791a30c5e002c17686f114da017c02580251b9504960318081013a0ecc38382910b8208d461a815f1db22644092429180c60d341a98875010202741d981ed09e61c4c2b8859b02920b64148873d02ca057c76c8bfd1322100c7cc429185221bec173863285231c1c20382ec8143338c2f9409d81021c1c0f6809d014218ac11a40a1810207b404e85d10b7618ac7de409d83da020403187070142061c2e0823502be043409282e7013a18a419085430a961bfa092c00b05da172c8ba40a183da21d41a980630e0e02841738406814307b4040871306a615c42cd8875069a018c38381d900160bb433886fd0de20b2c1648c3f14da2464328842f0c0200cc02780a107720a44443409da3fa30d2040c353069a02041d6809d0e661cd402291970ce6049437986eb0e7218cc40593cf196d0aae8cb8d9511a5071e53283eb146d04d62238e0e813b21d41a980630e0e02741738480813b21d41a981ed064a0d4c031808103da21d409a82ed038e166c04e87070c564ec204ec6fb03b218cc04e8ed90b9615246d78704838f02041a683b305da0b244f086fb0de221d40f6813500160eb41a980630e0e29b43388649085e2aec04e862b00961cfc0e384bf090a16a42da85711129071e3788a6d05921bec0058cf50d22330465d85cb1ace3e0c44a81c70e86239c0528aa9154e2a645558a8e838f29cc4ca88d1014b0aac704409d814a1ec40274081813a02041a9834d00c607b40e781cb0c5e071c37a87330dd61cd41e583af008a465c237802f188111be61688d3163e4aea1e5c3b9138a478404a409d810211bc04e8189199a0ebc0f681cb038e1cdc399922909121adc3f184310faa32cc0a784c30535071e04081ed038e073c03182e710ea0d4c38384bb0ce105de1e581770882112c89843cba25a3aec222912a813b1c1c031887501020b9c0f681cf038e072c04e89c509760f2a26dc44d1c11))))) (q (q (q (ReplayFast.packedGroup 6 0x706058807700f2063426141af801630c202ac2eb00a9065637682e880ab01540ca81650ad219a41a241959ffe01543ec8c7b195d015602a852d02ca049e331840480ab3ffc19982cb0ce201543368fff06661c7c0d7819508e61ebc36386f30dee07040e781cb04ee045c2c2841f0d5e049a0e0c7030d4217046a886db253e061c1568d83056637f412a832d0c663df40fd41958c960ccc7ff81af0e3e1cc433680550d421c0c0a281c503ca1c1417f93b0828b1a84381832501da0ccc0d7871f0e6208f40b282f10c5e07047be91a303ca051438282ff0e7e17b41de82af1b4206548cd41c1835e16fc41781ed05fe0994131870482ef283c279839f05e20d2c41b8177103a288451783e71d8e433c824901b041a0b1a0bbc39f06660bc419383b50aa20924188817717da07a40e087610f06079e51d81e683d33f943c1904883830fe472e41959c1228e41738e0915421c340ca81c10f7e1f0491c8771120607a2109c5750ad907b625384b7105e0bfc02241e587b625e20e2c6a10c12071431941d98e6a16e441741118516044202acc7b00a9073e4c489b9067e27da02ac0550c95072e4c789ff067e26fa02accaf00aa0ccc0e780550386072c0ec86f90fb2198c07691bf06663d8c0f287b1076e10dc1c882ff03da188c315865b027e084c3a2897b027a286a109c977027a285a0f6c2ff0e064ec20f2c3330779076602a85e7237d075632c8212839701540e183330e061a7c7b183250ba9070e0b2840483731d1459641af8e3e2a4a02ac1af037201520d7c74d00ab015452e8751035d06e64dd8343131506be02a8a7682330134019405580aa183a08bc2851309015602a86630371015602a833301da327c08b83bd076e0f6c1c880bb01aa195409f8d710522466a08bc05503a619a4317862d0c4e327c8e880ed0e020ccc17883db035e045c56b91c903860e446898cf3093a1b3c08c848b039504664a7843312b6209c14d928d102e12244a9882b0fc60f2c24c889f07da0f940cc80e50231070e076870115ae19a419983b51c92075437b894f0629045e02a81d30cd20ccc1ed862f0c5a47440768331133e20046798c0f1aea221c219900503ca121c08b41af83a618b48df858324a5045e6b881c3053e2c1202ac33300aa46fc38f870101da045c0dc86690b2a07641db83bd072202cc15a80d508360b240f687350a2a06ba0f6cd71016607b460d90e7003a00b439e84068593468c32a41d980aa06e43348701030607640598d41151a392437b894f05c5076602a818306660ed41c880ba835f1d541714117a37e163c33681170e6a0b3c2db4117a37e160c2e74055837219a419991bf0e3e1c040768331072202ec0ec880101aa0ff42ca82ff022e0ba45928055027e14543aa8d71014a0b2202ac1af00aa35c218acf2707ed01567938a7900aa271a17fc7e312b64af432f86ab091907661fe8d710612084a0d7c69903b20c5417f81ae822f045c1c68625009e23521fed1bf0b06174a198c331076d0ace8f8815e842b2ad41598ba08427084c10a43f787ee2e7464180550ade32fa02acaed0ea22da46068cb9036e01521fbc76516550c2679392bc85c707b46b842cfa37e189438f8701081214ac1fe82ce856703f464241b982ca32d20b9c1731bcd05963568caf0e3e0ccc7ff87310b2205940058b5082cb192c7ff83330e3e1cc42c882b3037216d42c685611ec603b40b2849f05c636fc94f8391055e1662171c92f05c626e44da86b313810b8e0dd82e282cb0ccc7ff871f0e62164407682b3037216d42c68f630612061c6df8165253d0c26497856106920b8c4dc8b0713690b8e17187450d22292a159c3330e3e3ffc39885910566002c3a442b386123ffc199871f0e6216440dc85b50b1a3d8c24f82b313d60fdc3a28b1d0d662cda1fbcb1b0d662cd2184c5291ffd0ace3b48b14850b24544f941b9866647047ff898303720ccc38f87310b1a16442b08f630e02185c159830904ee03b41fb929f186a168c049840b050a209a1fbc3f70cbe1494424885d05c614045cc42e383760b8a280cb810b422a52184cfff13060c2415943f78a0213fc51e430986661c7c39885910ac21d1450d874506663d8c34a81bb138d0ace7ff83330e3e1cc42c6892e83730bac19981b9039e192a0dcc61703a60ccc38f87310b1a16447b183090e4209dc159870703720a647d083f7136e26e4583861287ef0cfc4fa430986661c7c39885910b1a15847b180ed061215fc32f8a370bf21494427886d208e1882184c7110e8a29546b683f723721a544298bff06122e3a325c2770e8a1612294c3330e3e1cc42c685911ec614a40e7864a8a530ccc38f87310b1a16447b185290c9709dc4c387450ea6308433287428a531c7c39885910b1a15847b180ed0cd615fc56d8b1515e2192c32f85288cd71d141fb866a8ed31d1458b42e3948e27bc171897681db1cdc07647658ea22ce22c2c9970b0a271a3a5c7450ea2297a3a1cb0715ed15fe3a1857f159d1d0e0dc81bd15b51c864ce833f1331183e3078713931627ec19f89ba8e0f259c19f89628d2b0fac5838621198a326a32dc71f0e0200b40fd842482cb0e4415a80d502c91846002865b048a3f1210acfa1042a3892109c20f042638aa102c20510761e5473445478b76173a102c20f040a084c73f43498d2a) (q (ReplayFast.packedGroup 6 0x4ae426884cf2182430c1488f8c82471dc495c90b320fe10647da411981ba42cc1378e8100a6035c799803700de036c82c80bd1b1a363c08c90c109a20a74863844717a61dbc3b88777159a219495c87ef217a059c0b4903f2006079483f8123048a05d40f482a483cb03c40588c2d21fa1c9418d81e511b90a7608c90c109a20374859826f1d02014c06b8f3300de036c82c80bd08be0a7497092b9053e0a5e026862f052e1a4c11e8ccb1f690a7e0378e81006e07a445d429d81b641640b38169207e4c44801429b8a9a400a14bc40f0523123c0cdc4d91f690466893845301ba42cc1378e8101ae3ccc01b806f01b641646c68d8f1ace400c08c84cf2186126c8ac85cb09e504660b48539079a02f405888bb033607a407081d50231091e42087b5019217640bf82a11159087615f81bd1e6e087412388d710ce0a4c19992d3247e0ed20f8c1c50cd23df207dc1f10eb2346407d4163808a249c8eb8cc30032207a02ec0930836171c381834d0126171c35087031ffe0a44018802f003e0c5c02e85ef0e6e058a148cfff01261a8438182910bde4644620429181261a847e78fff0d421c0c56b8d9e851b187c145c8510a4d09e624d915909e63794205424d818e309a0c0c0c70301083e38186330e721bfa0cac991032a15ac0eb41958c06074a0a1c2f502860652104c8f9141507e6317840a80f301e43b941ef8b5e12120dfc52b08210646308848080e701cc68e4143889e111c8984133907e14f2092c1bf003e1cd43998737005e00c4092881f026607f48a0893f086201141da86b7232e22d43a7819113f2083c4078663102a4a3c36486e28267007c092881f037e1cd437986eb0e6600bc0188817026619e40f78cd30286465c45a88db0cc2209c4078639087e037427d883d0ce2161c08e86d713ad07be092881f102e04cc33c87330e6e00c435b820903de01140be8c5b24fe0a6a0f7c679102e1cd437986eb0e6611a48cb88db0cc218e459741338e6a1ccc39b802f006209fc7cd91470862011414d91cb203e0bcc244828306ba1adc1048ade824b06fc00f87350e661cdc0178031024a1b1c13f8f9b228e192421880450536472c80f882b116a12241418827101e1adc21f928f107a1f54126870b0d75049609981bf003e1cd437986eb0e6600bc018812519a6050c0f741258266205c33c827900ae06fc399873700621adc0fc804502fa0e5c62d83af099e002c14d81db0d764b240cc867723a2049411e830c83f31cd437986eb0e66007c017803108d207be8cb88b511b619844078827087e1f0c41e4133837e007c39a8733005e00c46bf893f228207e414d86b70a0a10c4022828d259e11a48cb88b5239636bc33c88db101e209c244848f00b21344947816f02661f520dfc7350e6e00c450b828b03de24fc8a086790d6e10c436a81bf106e456c4f0428b8e661cdc0178031102e0a2c13f8f9b08620a6c8e5848906ba30b45d582fd0fcd0a2e40b81f5103e1cd437986eb0e661cdc01780310cf2126431a8661082e10bc1ea88db008a334c1cb8c5b23920ebc08e86b7053647cc14b41f583ea002c4da891d003227220fac361003207d457a4285a602061c05042778532078c5df8e5a84e306ec63b87e10fea21ac78c82658dba2bfa124c445040908364a390a1089e110c739420594720192101c6ff034a03dc46c41fb81a633320f6c55f0a2a17420f4c205140d02de38180b683cf403c92e8fd683cb155c2ae81a483ab15642aa81a483a3131c2488980839f10f414e41cb807a019494080c720b901e603c81cb039e080c28d853b1c85073e739853b1c81072e29f821104163fea03cc0790a763ff43e98e4683871d1452341c18e8a2c720cacebd08863afa0c8cae115fa1d4c59c41778d4a16ac34b416588ea25920aed103150a09720a2c01b05f5045e56b85ce822302d427a40b78d3e453a03cc51b211d01b616891b080ab1bbc36940299e7e14c2013c65f257a1abc0f5401980aa02dc00c873700fa01141cc802700160ccc69d807703860a9c493402780aa070c0a28055003201f40228077124e015405b80290cc607ea00cc055038600640368027058a0ccc391832b126a375c2ab8110804f0b1402a80b70162009c1998eff0e120cba036c01900aa070c1a08663003201541a081c3254602dc058807700da00ac03d807906661b2c77f81cb056e09dc0ae8f630cd21c4c0c884fb022e10cc27088e9227e438487c8edd20a2445c7b3907b00b21074138820d02ce0904932415d803201541a080b1016e3bfc0e1870306663c0438286e9032a3a541cc401980aa070c00c866309ca051200cd09700aa00640a2c8b911ca0d0c45e4019828a015405880b71dfe01e466781c325461c0c03b802902ca0ccc3938669237e3d8c48f80190d4237ac78a86270c5e0bb40e0814902ba0ec41948fd302ed070602a83330381006605884fb016e1b2c77f801900f600a40e881cf056a231448689111226241447f88f70d6a138487c414580aa02c400c80b71dfe070c03e802900f20ccc780832706fa174c95481451172073c45c8fd525461c0c3508f150e7e344c2df8791068623920e7c2b503a208120a2c0550ba63f5405880b71dfe0ccc780837d005610e40e187030cd20d5446788b9039e05141e381e71191073e0588019016e00a415a81d103a9) (ReplayFast.packedGroup 6 0xe8481f866f06ce060c1cc4113818601be18d803b81e630b2000c53901861bec37886fd0152010c86280b5016236346c790bd00023ccc089905911263a04859826d00de05bc0b8903f2006156c86084710ede48cc3e69037077e430c0f78203091e00ea037ce8100a601bc05480bd10ca0532089d0bd1d0205ac0008f3300de14e406180a90086431405e8053006e042486385d901a22f4c3b78775249221943dd827306fe0e8c67f8113207e0524801836b1add00060548043218a02f406a80d31d0242cc82c83a502d60424863874101a200040f241098a920a5c86040d18bb23d0a061c0a90086431405e80c3218e3a040688f3301aa034c85990590bb2042485f81cf04de091c1348bd3217a1dd41d2816b225109be6c68d8f0996132426390c92182430c2aa8559094e3dda134c1cf01a23ccc08490bf0096030c8638e8101a6416402190c50bb2035485980a9017a36346c7824717a640d43bc86d5108e43242718c0f091e0f44320424785223a020f2c05302d62b3412341cf8086034479980c301a617542d885d28213030c8638e8101a23ccc0699059008643142ec80d5216602a404381cb0ef2211c08440d183ca42fc0e780b1016a034482c889321663a0406190c70152010c86284711ed21dbc3bc823d048a090440d884720fe42a45758db1219219d434584a5218507960e780b1016a034482c889321663a040d0c0a903423da20f0c4c72185073e05880b501a2416444990b31d0200dc06190c70152010c862848f0926125c86190bf1e5619d40e790c9099609bc36a84710ede20d435f87472069073e2478043218a124c8618497217e3cac48d8683033736346c7873e81a33a0401b80c3218e02a402190c50bb22f4c3b8877525721eec1d1903f01a242fc0cd81bf891e124c15240d19d0200dc0548bd30ee24ae402190c5092e066a061c2691e66010c86281e5218202a405a80b11b1a363c740817920b2179c44980d10076030c85f81bf21863a5c2e885390b3a193a061c1b3016202d482c88932166010c86284c9006e02a405e83c1018611b40e7877f0f0a4a44411884708fe169c1f984c50e2a11e46fa8df8839f02c405a88932166010c86280bd0f1e0a640e7884525223a5c29c847e818748943bc403ba16641fc01d8b85018506fe1e784630bce01343178e57037e103c74b85030a9a2e4c2ed40d1816202d40f290c104d205e482c88931e66010c862848f0926125c86190bf079e034495881e1007503461348f330086431424b90bf016202d40f290c102f2416444990b301522114068827989be09e2068c48f04d23ccc02190c50926430c2d580a9016a36346c780d1079243220bccf331d02010c86284c9015202f40bc87b9108a0a7c85f82a109c60e8c2478493054f40fc152d17b21850a8602185dd21890a7e2648497244509a605480bd1d0209a414ec065052300e47da426983ca021c85f876f04d20a4214bc5390a9a08fc8014291815209e62318a1684d348cc0f280d3010e42fc82c80d521663a0402190c52182132402c80a91b1a363c36a90c908c609a485e8c0f0c6a19049d6852b1bc2430a134c377074a2b341dd892a810f034c82c80d521663a0402190c52182132402c80a9017a02d401e8d7d00ca18d43b787792562206c42380870daa432460786cb217a19d40b59321094a42a434590c2810f010c862923308fe14e4069905901aa42cc2648059015202f46c68d8f2196139c86185d716ce40fc0388167159a008c32990bd2192021c85441e59b1a363c2a4845d0c9a10da0f0c62f08c607820d0c23d048a090483f90a9009a1e820bcc0a902eb4ac4238414d8ede11c201dce8103d200ec83f41098152010c86280d12192192420140a98086431405490c7089e3a02054c043218a02a459890bf08963a02054c0430631021e3458545248619043684043817a36346c780dd01ae036c8598f3320b23a04037803700a6010c864808726f601942bb907f087602a409187ed0212430447a82970c5e0c0495c8673215209e413490c3099a4b82084c04321923a0406b8f33010e00dc05e80650246431c21d81088247113422390bf02330a5486040a982d2046480190c7089a111c0a690be810f1dc495c876f0ec63a0406b8f33006e036c82c80dd216602f46c68d8f024602a40b5816702d242f481f9003047635bc97780f120320d6c85480872186454424a907f03ca42fa0a6cd292181048e3ba87bb0ee24ae43b781471d02036c82c80d71e66037485980bd016a3ed40a88419199605e41cd907f047a0e948548cf3034242f41ad8f290f8e40fa084c549021104660b490030a9a4c7a021ce8101ae3ccc01b80bd0232010c47a80650086430426880dd216609bc740805301ae3ccc03780db20b202f43b7817510ca059c81f40438086431c2f285490ba5010e05e80dd01ae3ccc06d9059023242fc7408037089a2f4c09187750f761dc495c92b100a642cc05a8d8d1b1e05d481f814d02ce010c1cd8085010605e468790c32152123c11e83a509a216ac67990bd21820d941ea845b153505d63b892b90ede046485f80dd216609bc740805301ae3ccc01b806f01b6416405e8175159a219485e8169200603c40438495218616bc80c91f102920e6c1b490a8810f021c042824102923814854417581ae3ccc06d90590ee2))) (q (ReplayFast.packedGroup 6 0x1f41ea81ad207e16bc6cd81bf006e05244768141244e006c07b822f0bd603ea0dfc5e90a0506b61ea80bf1f6a053c0d3828f048a42fa08ccd8d0b5e06742f1802f090a0d34901411388b64a3a080c44d0a42282a062d29700c900de7da803701c6400c14b80c508760c64089877c818b3a0414b8fb5006e039481f90c5007e06fc0424037852e43147da803f006e431c06281191d0202142388897091e1dc411e91d9020203fc28f82d9035a18bc35c41ad847a01fc000826d1a62090a08cc443048a4302062c037218e43147da803f2186124c740844f010900de14b90c51f6a00fc74080372186124c08c8084806f3a0414b90c51f6a00fc123826f0632021401b905904f2031403f824704de43041248779108e13241e7807d0bce06b45b38282806f431414b85dd006d0a5e86290bf198e3a02148c1cb0b290a3e03e8fb5007e11c4042848f233207bc141c59d02f240fa137c455114909b6740907f216607a42cf424788c6492c12390c504d3126c10142479d02031412390c11f6a00fc1e7853900ca1de4423829b0906462c264807d1f6a00041d09285207e42f446f81ef11060a0424790c9074e42ca123c4d306310916740843b114a000492590c7089e43148ac849b0b9613d20bccfb5029e03943b78771028e4ae40bc813084833ed481f814f1d0202fc85f8cc7034e4314863823f88ca352a0bccfb5029e00040b790bd111622240bc421f883635ea0bdc4a102f63ccc3bf878124ce1eec11f821f207d08fe0608fb502a2059c67383a2843f3ed42d784ad0a7215347829002840700042f2846509e907867da814b218e087c740417b9f6a123c25080cd89b23cca011c00111be3ed43d687c7004642cc44d82810585008e7da80e502ce1eb4098859d0002237c11990c9019a07840bd90bd050e080c863802321820f5422c9197232a182c219402382ce01c402c84d10045080e2eb9159217e3ed4072820318161e4c91985cd231e14e486084d121d508ce141828f2166078485e421f9f6a059c66d90c50406031c0d390bf1a524564860859d088e1422101c1671f6a03948018e81018e10a40d387ad217e04c40f2c59d22b1078606686c08397016c0e541d1891e124c206804b1e65072e0e590bf0bae431474081cf2186117445241cfa5024d940e841cb9f6a42fc86290c7089214842eb8e8125021dd442c8c330af900f601e8bd2835b1214855848f1e66031427141a1891e129c0f084e282f342a41cd90b2829b114c27b411996620c62089d0c51d02113c18c8551218d043e0b69249028e21944a091a704ce0e0c178835b072a42f2042c471017e349a008d23324921084008810e806f033c01b84710ee21dd495c87bb010a47141d1848f054d0426333843881d7238450a40c38a724612046d28109220f0c04640a986964312046d1e50ee1022e7a88a3c810f1194863406fa53615e2030c4470a76010e94b8470802f15342e94003873e3a040658d8d1b1e1cfc0258001164212e483f8b131db2094c85981e9222242a2000c0c30152010c86280bd0002000c82c80b1002e42fc74081cb007a1dbc3b88775028e4ae43dd806f207e021c6748f4702f63ccc2eb80d50b9a42cc2ce83a5026242f40758060810f000c82c806f207e052c7da406f802e42fc054804300063a040e5876f1036021c06190c501ee05040ce806e810f021c81f8149002e42fc06180010006416405880a90086431405e8e81039600f4663876f0eea3d1c79981470f7603540bd90b30bae0e942e690bd0b3a144409880eb2005021e0a48017217e030c000800320b202c437d86f10dfa02a402190c5017a02d46c68e8100a6072c66392b11e660354043808b011a42cc2e28f8d2152430c2638652802f005c74040b182d605a485e80618a22400a00bc00320b2000402190c50162400c00b90c700c2016c86040618a7608fa00bc00320b202c4801816900a6030c02190c5017a2cc486084c902f2035485981132562194c85481ad00c201d403890c3207e03dc00b40618186000c82c8b31218205e406a90b300a602c480181690086431426480bd02264ac432990a9035a000437e8109217a008c8648545255603dc0304113815202f414e41098006416459890c102f203548598043218a1324058900302d2014c00083a5159a1ed432b89a88163000406180f30235000e00190bf016202d444990b3110e3ccc74080a9008643140d0848f0926430c1e781ef207e044c08488968227030c05a80b1047a0914120907f2152068c02688a30465000e05a88871e663a0402190c5000640fc6638109829e3ed2001c0b5110e3ccc02190c5092e02c444990b31d0202a40018f6880df1674084400381861bec37886fd016a363411e824100dd000602190c50a72000485f8e8125021dbc919924908fe43042a4855b218e400c00190bd250a3ed2084c75d2185000602190c50002132c2648119219101be2e290a8800314e40618043218a000403790c70a92153486090031d02042424190592316179c1d0903f0cde0d9c0c18d3c80df00040618e81022601bc80141138086431408990590bb202f40b480030f4e499c42387b9043e22b2001c11320b205a429c80c30152010c86280bd09da22441d082f1000640fc8c9839f01a1044e29c80c3015202d44438f3308e21dbc92481132006) (q (ReplayFast.packedGroup 6 0x431c01e90c9001e00fe0918e80801f00f4864800f217a05ac00990c300ea3ed40008e810072031c029868104e500f600790bd02d6004c86180751f6a09ec0418f33007e030401e8e8100a7014c039403d9f6a020c7998151018200f485f800f217a09ec0b5807d218e004c861807508763a040298447252a43042148d672005020e01e90bf00fa431c0418e810002113c22390c5218212c40a64083801e42f413d816b0026430c03a8fb51d02014c01c80c700e747a45e9403d801e42f413d816b00fa431c00990c300ea3a04029844d018e47a401e400f80fa431c00990c31f6a000444590a9001e42fc023852107863a04029844d018e00f43b787712562206c41083f1092a3ccc03b8883219201cc453816702d2167481f900323e203c41c98c2c801f3a040008085111642a403e90c70026430c03a8fb5018e003c2238123218243248938d2904ea14e45f99002801f031c7da80390002021444590a917a61dc495c800f1e660544041839b047a0d1c859400f8ee247643b787632562031c7da803900a6000444590a906ee004c861807716e210b444180bb110208f40a490c911c2099c8598c4900e6088c878800f02ce311a042c07d218e004c8618fb50002431405f80cf0bb23ccc03b888321923a0401c81cf089e2f4c81a90bf0ede1de436a804b0ec6211c85981a10132383415c823d215241fc0cb8c4880fb021403e8319013e0004097407d813e3ed400080a91d0200e406380650ee24ae403e85e509ea123c25880cc80fb3ed47408039018e01943b78085218202fc799807d200605a4071407d815202fc799804b00ee027c03e8a4f010a430400990c3099a0f147da8e810072031c032876f2466108c38a80590ac201d40008d8d1b1e038c0b380b102d640fc85e80f11eca220c19190c907a618dc01981930eae039c07488550a15038e03b80132186133402c80750002219413380ba817f3ed40a88036815302a40638e80815301f47da90bf008e004c8618085218213341e2809f015202fc3b880651d0102fe92f80132186000404d90c509ea123c12784768137497c04d407d810a430400990c300fa3ed204fc0852182004c8618fb50876118c05f809f00fb14e42a6903700fa400a05fc463015342fc00990c30bae179486281cf1d01027e23290bf0026430c8628e8125021dbc40d809b849e1d72042c45d000201c42a48b31230a0f5c042937303950216042800100e202a2042c549230a0004038847b052101c62f2934a802701c4799808520b23ed40a88037002605ec1014071813602fc862808520b2027c85f80131f6a01c429c85490a9a430480184c9087a342c03ed18d1e0901c605f90c5010a41647da80e300e243048cc8f8d0b3a40fc2848e8080e33a0405f90c50992027c85f83c100b2038c0429059019e3ed40238469250235f43b79233028e11fc38a807d0bae2d9c81f807101ca059c0a5889902621f1c3ab91450a0e0afc2ff91b280fb02fc86284c900b2021482c807d1f6a000405d826701f608c481f40fb80e2059c0a5824c81c7027c85f843b087a229486040bf8406004a042c013010a3ccc05f84a1047d02fe86280bf1d2e004a05fc09f217e02fc3b792811d0102fe29c809f217e004c919847f0a924302042c08500fe004c74080bf0a923a0429c809f217e004c7da90c111ea08143b792332492342c0558c970535021604f80850876229447a4085813e3ed4071903f029e3a0485f8047010a123c12040e38216004a04fc0131f6a027c799824701c600dc0a8814f20b2042c81f40e384d2004a04fc01308c6012c00084a7012e2c4c1e78d8f081a1f141c54013802603ec799809b895612a40cd4023837a0cd2009cfb5002640fc07280fb1e66431c00080e3217e008c04d80990292007c7408c0b034e12143c9809f0b3a33c2011cfb501c642fc0238013207e039403880fb1e66000411e8023003e01242438e8120fe19d402988df04ce08a4854819704421f5c958875f25020f0486281132181008e07190bf0b563ed4009903f01ca03ec79990c7000236346c780970292302c3c98147004641640ad81151b5e04e47aa859d026205b40b79003217a207461640239f6a431c009903f01ca302c3cb81670352008c86241159b1a217a071c0fb1e6600046c68b131236217c795401381f63ccc03e80010b5e02ec0098149033a489c016801b005e03dc6588097012a0e146d984ab044e220c14089511241004e08a90c5218e03ec79985af215642fc2248fb50a42011c000807d017605e480180e318161e4c3cd87632466209483090c12332366c24783f1002606b4913815720b2176436141ad8cea099c1ad822f044a42a20bcc5af00fa000407891f1185a0b341c9832e822b03ec79980011b1a363c25085af03de045400f80990d3a04668b185d081f7431c7da800100fe00fc07d90590182054401b8119207e16bc8ac88df217e14840bc90031e7a175c28141798b5e406410f8d8312b9046607d90591f6a054401b90c701ca059c01187971816078485f87b722b248043e540238f72008a07dd0c700fa3ed474080bf01f643042238471023240fc0a781a702f200dc0f290be82333a0486380fb2182111c238877510b23ed42d7811922b21e3485f85390a424a2208cc5af006e052408c85d081f7000446f8e81218e) (ReplayFast.packedGroup 6 0x4ae7b88f228027004c8df835e802718d48df85f715fe219c43e87450256172c314847313b22f545e580130cf504ae8df8122825319a421d81c3148e043c07d8333237e2f44651800d83c60af438b85f703762bfc43388710ffa21cc3e88305060e18f4960821702e209ec35882a30019048e3a889d2823700b400d91af0cb9022e8df87330e6a0494245808b02f9045607d91bf024a1bac1558045075e135c622411388ae234a087c0fb06a6216a07dcad910b603ec08791bf13b5043e07d91bf058104062b28dcc81f746fc3c480fb0201042e3948289089a111c86641018f1229bc3c4874514d503fe2518c7c81f7260c0f18337000203d61ba8a85076903c607e896c81d70f648c240e9836e2d7a073c7db070208441058f9c81cb3dd4710820b1ef1038e4ed833b1405033e49d8eb4819b298452089d503c63fdc82f853b20b50326530897114a62752062c25911f9030e15e8aca81830f9c56340bf93e21d144f740b98156260c0dd85bf01621c0418f861705b22d443518ca50de62054336860d0172310413f91d707fd02e600c8351103d02c638085bf063e1a8c7b1885f1b160c9430b82d9130606ec40a860d14fe480c022816323ea472412a87e709121adc93c816d1ba102ae1c489ac8153219c43992c0814706ec172812d05161fe204fc751145d026e788843b01b1026619b8276811b24cc0ae40858dda0212004c0d70011021e094929e80bf145c02f40858dca0ba2041c5c10b0e0a1203ec7330e6a04945f340758d42043423e826080e7191497d4071853206dc3228f1880d306ec3108fed05c101967ee872f1fe101861f481bb246e177a02dc1bb0d990166397881e80ab0c8411a8bbd2601014e53a86a914dd012e18e8df50c31011e59d8ad5157a06f457140078692001a021c0190cfe277201fc74514dd00f65ef874517c100de06b803c8053089c1c78370802f03f4559401397ca2f843548be2801f1134227908d22be4242003c9a7137a06dc4c6400383062ac2000c0010006001c22b90be800f001c863800108763ed474080390006004c8618521011a116c86240078002117400140018002001c85f8e8100063ed42a48555218e14cc08040018006003c82c8001230a0f5c00b90c50bd201c4029818c802f004c8618007217e3a0494081cf0ee2175c04d400780062cc402390c51d02431c22780070052005c00183cd001e416400990c300021554504818d208a0742003ce81008e4314065801300060a5486483cd1f6a00e4000848f006e431c22780650ef2211c26290b30866226c00380ea806f2cc400140298efa000a00bc00300b6005c02380131f6a172c60080291e6645f401b862b0292053c0a28141207d00a660080170b7e000c00790591b1a363c02584b916de2c9c00790591b1e04347294017808e4314001829521920f3400990c3230a34cc2e58c011ec60744205867f0a8611bc6384003807e003c82c800321823a040148447218e17c400b40299f6a00e401f8055029200a400990c321820f1402c800f20b201d46c68d8f008640dc0518f33106247640ab8779207e01a460480e501921d6c07f90b3036a2c9c83f8049177900fe18c90c5007e004c8618029218240dc41887791f6a302474040558052430400990c31f6a01548628e81063200e406580c480ab003c82c85e9001e4164000818c8053003c82c80010052063403080290a72000c6c68d8f023e015446690c7001e41640098fb50002062c08f90fd199e46fc84b903f255215b42b3813702562792030c029001e41640008786805314e400790591d2e14e400180290036046a014d0c70a72000c6c68d8f0052047c02a91e3208a0c4a029d0c7208a0c3a014c5390ba605240079059000636346c785c10bd2047c08d803708ce01540178f3300522b2459384b90825000e80190c10026430c7da8e810072000c0298061206d014e21d8319008f003c47990588007011c74080032006430400790590a7214ec8638053087623cc18c4053801e41642f38fb50072004c86190c100a6431406580650ede206c12784c080a7430400790590026430c3c682030b3a12c42608f3302ea20e2023cfb51d02400c00990c3218213340079059217e23d402385390a763a5c86340039f6a400c00990c32182133400790590002123c00190c500a642fc74088f500e6011c29d8086808f011c6858061905a20c48c587790f4a325a029d0030006431424790c100a63ccc0308e8080e717a427a40618026430c0398061218d01ce007807320b1014e8018003218a123c00990c32182133400790591f6a36346c7842d02ae40fc0b6805321663a0401c80c90022431c039c45f1a950046223853b00ca00443b74053885a012c5de8b268007123c00990c3001e416424984911e6642fc02583ab075205240ad903f000600fe0658e80800705b42698fb50026430c86084cd00b201d4740831900720194001810f0edd00f625a80b91bc5003e00990c31f6a01f400784cd098e133c86090c5219200f4740803917a61dbc924803f217e114c6b383cd2006030c782403f80fa004c861800f098e431426790c9007a431c7da8e8100722f4c3ba87bb0ee220843b787630156000429083c307e2123c24a846b1e6601dc34080bb01ea42a411990b3029243c4666907e807b00fc863400f80fa)))) (q (q (ReplayFast.packedGroup 6 0x1c0437e850d00fa1f8c03b8ca4812747d41dc407788fa0ac4563405d80ea46fc07d871d06a60ccc07383ad00ee234c27e86fd0a2a17f442d816506de02fc487805c81171af4319407781aa01dc3f187010036371c04a86a3055a218c92b8a4880eb19b48df80fb0e3a1f8c03a808b07661c0404e85192136024c5fe86250c46029439f80db0b4a172c6d280b30185036e30287e307ba174405b85e10187041c0ee8aa6813b234c28a88ed014a0592045d1bf01f60ecc38e87010cda18bc313808b012714642b94075a37e03ec1a9871d0fc61c04073807515f2024c07d83530e3a2be48df866d0c5e027464f808b91a617f4045409d8e3a189c31780fb237e2a1c1a987011e2a07140e6826107721974143839c81271c048b0408b958e024c0b240838106234a03ac0e70fc601d4616851901e6020e6778a7e80eb039c3f1855f0dfa145428688ed00fa2b1c03a816480fb18bc5a940758562036c09e4025807e156c3f180131a66105402a80fb06a60ccc8df870110b6059401283b301ce06cc17287f90f6605cc045843301b60f1c8e8402581f60d4c42d91bf002601540b28ac70fc600fc69984150e3a0ccc380839f00fa10cc015802f003e145c6aa82bb05be1fe43d9809d00fe27a4061815302aa059c04180e70772174430691d125ca0ce42eb8075017a05fc01287b90416499c1d08e1e81070eb404140c3958e172c2d98da508fa371c012820b01de38da04ed1bf02ca2b1c045809306ce0ee40a080dd17e1024e25d84db0205022e0ee84bd0139020e06a83710866092c4f6407d861610ca02eca4d03c6274202ac05500ba457c7138fc11f7e113c563405d9c4e3f047dd8447158d01565638fb91c4e11347e0403f886e46fc07d8333139e290c38b835310b6078c01f80c300ba293c02a810a80bb0ddc4e7888f1272292c1b6805c80ab03ec199835310b646fc4e7803f1fae1fdc43c886d1486078c1f0861d148201540e48a4b15ba291202aca4f1f82389c2238fba807f290c8df80fb139e078c009896d06a6216c52780fd1456022c041805500fa10b40498f39029e00fc8204093911e24cc542808d1a5a268a045c4350dce42ea02ac0fb002625b41a9885b01fa28ac6ec8a43237e273c0f180830f1a0152041d1bf01f6273c5278133111e24e41ba8a4b06da050c02ec387017d015607d8a4f12da0d4c42d80fd145646fc02e8055085a01f608586e11e4a04440ff405d81f625b41a9885b01fa00fc5154055826a381a01fcdd911da33941aa84f2806f24a431286c4806706ec1f782e10fee1fe4436828c802703ec8df805d021e004c01b8033075e0eb401f863106f100fe07d8353075e198c5d981211f220ddc19980070fd202fc7ff833909de0c82019c9ab0e3a00dc07d91bf025629ec01f8701188200cc00e841b00aa1d2a019c71d14f61c042e3807d204600ca03ec02d003600bc28c90f718820fec8c3815f17fa49f201bc6630cce03ec1a989230816022c4d5807d025229fc01b8083022e024a01bc01b005e00b407d83531f221c74380909b0c86197409c92030cce198c53f892308160eb462d81db07f643dc01b81150e7a2482094c9ab0116198c33381291ffe03ec1d68353237e1c042e083210b9606540af91c909ee36b46ef80d704ba1a92094c6670106045c33380830cc6248c205809301f60d4c33189ab07723e4445b81d2812713cc56380ef0125045e331812e80fb26ac07d8701025a045c03e83b8822f135c8fa873b022d01f607d91bf025a199c38083ad00fa04a2097c1bb196904b633186671246102c3798643006e0bda094cc2d022f03cc6ae408b8cce198c491808b09e6102c07d8353022e04560e98114822f198c333892308161c0442f869d0b762924305864923321a3a08ac4f3158e03bc00380939cee427422690a481171ccc01b403f8cc6199c7ff832107be03ec1908187142e0ccc380863b0a5e29940488a65038e16b405f4013802600fc535406980d20fbc5124087830e33da02ec05d0026199c521405d81f60d4c19991bf00ba2064043808b012503a60dd80e881271c0408b408781f601748df80931b16049404383ad1881024e02e91bf01f620641a9833301171a8c34f885b139e268c52081b114890176527801301f60d4c8df8a430cc6216c4e78a1f00c22902009d1bf0e0218d40098115012619b402e86a10116355c11a81f10251024e08a810f237e024a08ac0130c6a19b4098812d153a20642e38735022904b607d86350e3a19b41a991bf0e0204b456b862d0c56188c34c820f0272234c20a8433111a4a92096c635025a04ba098c013026104a60fe8128826318d433686f5153a04be01b8ffe81130dd427440378b820c846528c3509ee022401b412d8dea1ccc39d811482532b1c27980ef0252078c0c24129958e18d40998081082a0a548708c1500a7493c35780528027043c0098669025226b4087866901f6004c8df8333087604a44cd800d134d04a68df812901320b02094c9db1cb61fdc4368f3b14c9024e52389cf0132268a009c10f01f60ccc8df87010e5a19a40948c2f002629940dd812d1e4220648aa81d9012620541558162825b04b41bb89db03761c5c15e81e3060a232c74f87fe825b276c0dd8635119607dc02589ef0d4e3ab4927401381f604a4334843b021e0ccc009800d0bf5) (q (ReplayFast.packedGroup 6 0x7fc046879d003a256201cc027185900a607d83b306a619a438e91bf00522a1c2af927d0a2a00e40e9803b01ce436c4478684807703ec1a981d309fa0ecc8df80e7111e07f48ad801d08ce0f847298a6103222d6443f8b6a807300a438e855f0a2a46fc07d83b30072039c44781ff011a456c3ce80b50c0100e638e91bf150e19a401c92b308ce17a427c40398e3a157c37a86a31b1607b2014c701237e03ec1a9871d0cd20ecc22b845b08561f8c013802903a600e40eb82d70092155428986ff16c21a3401f40398e020752014c7e30e02039c50281fc804f00b453f81fd01cd008607d83530026009400786690e3a0ccc8df87010e6e009c01c803b009e115c22d842b00a60ebc1d98f71205a039c08d8021028214540ec85af0a2607ec0ee82bb00a90086014836f110e0aec0108cc103ba015662f8b9100d231a2029c03b009e116c33480531ee222dc1dc4053a37e03ec0138353075a0e3c6078f1501ce02ec0d98a7f01be012404782a910b625cc5198a61144a1b7c534404fa37e03ec01386690e3a0d4c380804b0052013c1d68f1500a6039a027c71d237e1c047b8902d00bd00ee8df80fb004e0d4c33481d3009e00ea01fc4bd03ba289201dc0fb0cd20d4c0e991bf004e10ec01d836f007e0db201dcf7101f619a41a981d3237e009c38e870105aa00ec1b881410b9609f201cd1bf01f6009c0098025001e00e408780551ee2016c45b80e680bf2a1c08d805e80b719a438e80fb06a646fc53f805b00bf234c37e85fd06dd016e81687370cd21c7407d8353066646fc380845708b6155430681b3034a144c0eb82bb00920b8401087f7198221b40ee8df918da31ac0f38bc880ab004c0078669004a03ec1a98039237e009c39b871d0e020ebc1d6838f1e2a039c53f860d00a6116c19c80df00924b9455c808f03ae228c1f181a50a2a1722029ca7f0e6e234c37e85150bfa468438781df04a204642334039a37e03ec013866906a6074c01c804f875a039a025cbfd06b100e607d866906a6074c8df80270e3a10ec3808f71007200ec1b7803f97fa039c07d835303a60e7c1d98015113602f406e80071f5a3db47128fab1f1205a451c80d080771bf437d82d505a6234c22b842b01ce197400a804e807303ec334835303a646fc013837106da03dc37d819d01ce459434b800700a63eba013c88f12720dd41b64025801e19a421d801301f60d4c19991bf004a373c0f589b10cbe3c44006810e804b003c334801301f60d4c8df83e1004a07ac4d88f11004e012a012c0fb237e1c74007845708c20d4c0098669004a10ec380851f0b0214348de855f0e7a1cec48d8bfd20de00e4097885a8073004c07d91bf00721dcc73c903b0766109c82b40398e021c9c01c8e731cea01bc81b4039807215e442c877518122f4c05e80cb22c24152012c43b14fe009428681131b9d009619981eb1362197c788800d10b5003e00980fb06a646fc380803f0e3a009403a800f007601546e781eb119e08244d881e3102e0204085841508660c2c8e8868912ea197c1e386a90806438c746844d21a50156317866c8077003c07d8353009200ec317860d127900ee07d8353001e2be403a91bf1b9e07ac10489b103c6205c040803781ae33342598ca4801f03ec1a9800f006e035432c91bd0d7a373a01bc71d237e017c01d8c2d01e600da01dc05f00ea03ec007803b06a646fc0f582091362041438e80fb06a60ccc8df870103c61c5c40b805507720ddc8fa885b0606146407987ff10061bfc02d88790bea3c4431f8625082e042a02ac0d3185a063400d8055012e094c6c5405f81f60d4c38e807703d646fc007807510b6327438b82bd03c6082401d833300be0ee41bb83050ffe016c78886a10c0e18cc216915d0265017e0078075102e00ec069866d0d42181c045810c807703ec0078353237e00ec0f592b710b6327404c865e8077373c9318930801f1c74007807700be03ea007c00f237e00ec03d866c80fb0834104407b81f60eb438e8353237e1c04616802f0a3200dc620843304121bfc31186250e7e041c06e818e80bf0d4c32c400f801e153c336400f8e3a03ec1a991bf001e086c02f8077256e216c0db807b0fee396c64e407b8f5231dc32f405fa37e30b438091bf01f60d4c38e8075001e017c5fe807b005a006c01780f31d8a1974302866c80bf00ec616802d005e146401b8239256e0824399877308661bfc2b88605088e10fc788894b0a45003e07d8353066646fc0078bfd00be00ec05f8c2d0e3a00dc95b820900fa216a01bc519005e006c01b8dce80bf0dcc4088370801f1c7407d8353066601dc95b8d2d0412216c03e81b7017e017c37e855f0cbe382c14c800e80bf1c74380873706e6017c2e186ff0a2a23b203ec1b71a5a0afc32f829900e23cb40078f8480ef14346e7915d0abd01d638e80fb06a60ccc8df90db111e24e40fe8375126607fc542801d005a00c40d5836d016a01546168433011a157c5bb8515257a07ac95b868512ea216c33e80be804b00fc38e801301f60d4c19991bf004a223c49c81fd06ea24cc0ff8a85003a00b4018836d016a30b4219855f09fa145402a808d00bb064442d80bf12c2243c4d24055812a1e7404b4025807e1c7400980fb06a646fc3808055004a1f8c03a805d15f201dc469855f01e6020a03bc71d0fc6) (ReplayFast.packedGroup 6 0x4e00785f309e20034985400f8cd206240c380fb237e002429c811f0cce0034380801b001e004c652910303fa436c00e81ab012e0234396817720dd004e8df80fb06a600244c186670a72047c1d9801b0042216c1d783330e02003c03c8ca50366074c009825110be1b84551822d07c202fc97d81f70fee27545328a6314c221e48074021806218340fe8078803703ec1a9885b030e0ecc1d786671306002429c91bf0e02105c87a804520ca006c30683d901ce26c40f58f110e32078c0dd80a91bf1006e00485390211004e07d800d06a6183495985e908cd003607d835310b600340ec8011a58a0022006d1bf01f6002429c8fff0b7e047c4c183530e02004c008800d0036199c67b84eb03120d340568007004243d421c801f07ea23c2010cf0d13623c4492d897480373ffc07d8021001a004400991bf001214e42df811f13060d4c1998025000e3c344d88f11057a42d400d4025804a3ffc01085bf0a6e00248df85391ffe16fc08f800f0e024202012c021001a00447ff8013237e03ec0048539023e0d4c2ea8de5000e01f4786402181f6002429c800d00223ffc8df85bf13060d4c1998701086e4614075871b024a355415d834d158e001c16e87f910a2006c78881011461006e16e87f710da2b1c05588d7202228d2006cfff001214e48df8701010e0c840069185024a08d425a8c34801b46fc07d80090a723ffc08f801300222064043818706421c0431d8353001e08d40038ac7080a17540068091015637a4581821d017d00468df80090a72047c7ff8669001214e433180108027002429c80fb06a646fc0e98c9f0cc619a408e8011886e02dc007c83d0fce14ec415400d9cf2083485184af0882427a004c983021e002409391bf01f6002438d800d0cc6199c00983530666003c008801b004208244d882bd00e2009404d83eb0172027a012c01300120034010871b0cc6199c8df80fb06a6003c008801b066626c415e81bb0db100860098009001a03ec0dd800f06a6198c71287e303a6008441781d90b7e1742010c00f01f646fc38d86670cc6004400d8a7b0376389472b80d91c61006e0dd83330a1a29ec9318dcf18021b141f0911f09e6013431088d31cee21c432487d11cf61b5410c4011801e06ec8df871b14f6198c3338a17002214349318dcf18021b14279804d01de39da008c0fb0666285c1a98010801f198c33380fb06a60ccc8df800f142e276c0308a2724c6004632f8a37038e028a007c667158e1c6c331866701f646fc380800f0a1a029c0dd8a7b0666498c6e7911f07c2234c3108a9b10e20aec6ee400f81f60d4c19991bf0376003c31088710ff60b9470e8c9c801f198c22083eb089a2afc4e6925b146a1a6c00780b1013d003e30581bb03a6268485182710c92204a006c0090cce03ec19991bf149e043c00681bb139e0af416e80610fee287c436862107c20fac7928a2a801b00243318a408013003c33480fb0012003c1a98333237e10ec42d89cf148629040068a468013003c00980250012201428686690e3a10ec07d8353237e1c041cf91bd1b9e1cec22b840120de012c4698a7f004e0ecc1d68dc7014a14d400280110082135411e801b02d6014200dcf8b040e388a008ce251f123dcc51c916c801303ec8df800917fa00a401083530026009400786690e3a1c043f191010066074c07383ad0a6a30b4016801b005e038428c80f319ea1bfc01d8615002219d40cc80370ef63b2c05240379c42081c7b940338e0203ec8df871d001200941a980130fc644045fe80290042003c334833300720eb40198015254e01fc29a803b006e216a01dcf751f620d7405f4037806e00ec01e838714dd00ee8b987f90f660afc0f1803b11860d7a01dcbcd17b62a5c6db81bb06ba3e7a01bc03718261d146084033806602fa01bc1e305f22eba019c0fb06a6216c07d8353237e19a411e87010e3a1f8c8808bfd08760ccc8b987f70f9e00cc0dd8037007629fc616403b800a1c3444b40398772009c8fa40378666389410c8a7f0526024a019cbfd0191002601491bf01f6008479183530026009400786690e3a10ec1998727073e216c05f9173057e1fdc3f9886d0f9e4b4c1b18009047a00dc002808d0072115c22d803314c227540f18e271f72067c7df4033800a06ec01d8f69006637e4519403b800a387c7118e311c6e08640b48497052600fc60783b880730014025855f019213f428a80391c4e38240b24039857e3da444b8033121e28b201bc7e3237e00e401b803b055a218a01bc25b006d00e607d83530fc619a438080390c1a012455c804f08ce12dc209404f8e0203ec1a98669009207540eb4039a37e22dc01d40119c52081c7cf40098876074c0038e251f5a3e247b680c702d200e40048fab0bb215ec3de89a88013116c03380091f4e00d47d484cd002100e67c48169018e3eb421d8a3922d603443868fab08b6012a014c013001e009401091bf01f60d4c33483b30e3a0ccc38087e30052074c073888f03fa470c00e84fd0a2a394c02e4029802600848df80fb06a6003c33480250766009c09f8039005210ec199803b036624cc072804f000a014c7b787a31c4d014e0f1885b05ca1fdc4368df906be2f6a01fce27007e38aa027d1bf01f60ecc01d87e30e02096c0699160807f015c71d82371c6d00ee073888f03fa))) (q (q (ReplayFast.packedGroup 6 0x6c0238bd7008a102c5e480c11fb1006e296801900aa06ec33187370cce00242b0801d057a3f5c6398e4f0ff20304428852509fe006c3b3803318cd006e296805503763d8c02480e9105e3192008c751003614b401380190cc6199c00e80131f46074c59480110c923e3c7ef825f14c5006e013801900aa386c29680270032198c333800300aa00242b0801d0026323400d8621145e00f47d181d3008a00e4630402780060074009800b004d0096005800300aa004c9398a2e801b003429680090be235d2006c52d0012179405983bc800f00a400640038006061c7938003030e0d5a001c3bd000600ac00382b91b0613cc00383bd00060ae46c180210a5a000c003802b0012004c2ca81f90a9200fa003c52d0056000c009802f000e13cc010802508163df4315866312f201040004025805e001c01583bd000614b42798021004a0d2c4c186630d42439c580402f876e0ef48fd823a804b13cc02a80130696009488e8fe505b64272015c52d005600bc00a801f076e0ef414082b501aa151c0b0402b805e00ac018803502c100c62968015003e151a017c52d002a007c017824f009500be29683b7077a0a04010801521fa199c1ce8085103e00c415a802f0e7a16a2017c52d0e3e32940178159009a098c01b40318a5a0edc1de828100420e7440f8667002a43f404286690e3e000c15780d5007600c42cd849c806314b438f86a5005e013407c8042800700c41db83bd0502000c15a40458b7e011202ac01d10b501162968045105d014e71680531fb5007600e852c804f1d440134045802601143f14013802614b200dc2650035004e0098ffe8083260c1a580ce807f010401f8eaf00a6446a01fc05700a23ac2008c0111fb100ce019803e8083447475a805522410096020858a802338b402a8fda8017009402c800b00221962022c00b042625fc004872f008900462968187186a17040108011103e00d61de803501aa031202cc0130a59015e21e8ac680ab11045634053888a2b1a028c44b158d013e20f8ac6809b16748e4404b82762942024c5b514a1011600c881e8037006c4ab40418c2e036201ec3e9158d00e648b860b0c1a165c1158f8f0d3a22dc49081a30c8e01ac115803c806300ac01c402f80822942015c7350ba2001e2e08007021a14b40188008800f001c012c52d003f16440044007800e004c33940078c52061c563840b0ce600242f28006802b1624004400d803216b2003c72f0b0e163421d8007008a3d748c28663001a00846588d371306183442d8f1103764254737844b21310036003802f004200541eb85870876005492589b30ba9001e395872f0b0e10ec0228f5d24964614331865100560f5c010881f004a012400f800d0ac618341bb85d51306216c05f92a903d2048498987e9116e001a00fc72f103e007c39592a510c20bbc6c1825b0a39012644685d4807723bc374803a808b008400a4025804a07ca021c02500d901060128ad6807f009418f403d804a37ca01dc025158500e60128f20806f00942124035804a1cfa019c5b914a100c60108058805b1374563402987d62b1a013ca2f1a9a216a012c67f2531008600c8982801b00348e040198036216c00c833d195e2d4400ec00b001216447ff401980860064012801d17ca038c004859104d50076010801c804b00640138019004a07d400485910245009e3a987451781009600e843b0043002c01080190e8a038a010c01913bd007642d801b866e00644ef83370032018a00ac72f06f5004e2c6800880231cbc004400f90b645cc05f400d869e06ba004cfff001a16f400485390a62143c2ea400d801e003400883df064100460048539237e047c007800d1306002407d8353237e0044331840b10b62b1c009801b002a273200dc5651fce2afc25f4015943a0184518401390b63c444d881bb160e018450e4011801e002429c843701f60d4c007800d00120ccc8df801103d6216c5638a2513ae28cc15e83e70aca393a008c0fb001e00344c18009237e00442698015158e006c20f83e11efa004c22881fd03c625ac7dd8e851e6a07e429f81510766416a00dc00f09a600344c18009237e2b1c20f801303c6042c8a581fe802b134c0068983001246fc06b842d012e00740fe8ac7083e042c0f1801393962b944e64011801e00344c18009237e00445248f7d1b4207f406a81f900f1004607d800f001a260c00491bf0022468c7be81fd158e107c09981f90ae205941d980a124160292008ca49001f003c2da8010801f199c0068983001214e407d835306661c0400785f3246a13c40128669002606cc0e98a7f215e217c652848704ae0ee419c85d5002a06542a0865909fa006a00ac00f001214e433480fb06a6004c0e99235194a095c2a583b8802719a4009800f0aa60054010401b90b6101405f82bf0402235c5344015801e199c8df808901f619a40128013001e17cc0048539246a46fc08f86670876175c006898306a60ccc380839f00f20a4c39f8015177a09648b280350d4a1ec42ea814902be216c00d91db03de02fc34b92fb00e617d43fb818110da186c06640258cd2003c2a9801f001e17cc07d8009237e14e408f80131306199c01881fd06a6183403c8701246a1cfc5de8021a37e002429c811f0dc230d44c1800901f60d4c00d86591e19006e42d81bb0809) (ReplayFast.packedGroup 4 0x5c006c00d00c9005e01080071c5a01440298d331fb100464c9852d001207042c38d70800f14b4003866314ca14b4008801d0026000c003865f13260064331866700aa06ec0148fa316523f62008c013146e001e3a8852d0006015400380170cce0034012801100423f7401680230052006c9288a7d1506011454040238a5a199c0068007004a000c00980211fba00b40088b0f0046011451740238a5a007401080130cc601540e980231f45006e29680550012158401480af0e8a2bca00bc52d0022001c333800300aa00242b0801301da1d145448b1715ce00a415e802110ad004629680070cc606e2003c52d0cc6000c00e80130036001c10a8747001601540098017145d001e29680130036002c00886670006015400e87450b26001c04f401b8a5a006c333800d0032198c00e801300563e8c5948fd900a238b2015c02b0a59006e2968667001a198c0018055036e06ec00d802f196a00b44d38045144500be2968019005700242b08064803714b402a81bb0cc6000c00e80130016085400d80fd18fd006e296800300aa06ec3318013003a002c6e28214802314b4331800300aa007400980110376006c0058215005603f46e2402b802631fa00dc52d00aa00440dd866300261d44518852d00aa06ec07680190cc6199c001801d0026)) (q (ReplayFast.packedGroup 3 0x1fec00780ed01ea00040b290d50309003629680050a72008400380090ac2007c716801100a60032005c52d000a14e40108013000e0024519800b003e013c7168fdb002330146a28fd900a23f72005c01319050016009800501fe14b400a8017003a004c001800b06110016296800300aa006400a80f10a5a0064334852d00aa006400a801f00220084004801b047a119422e84631fba38b47ed8fd90d0e00140118fa3037621ec3a88ca080470084001800707b64a9c000820b1f99006e2968019002a004400e802100aa074c0748fa2803300640e18a4a803314b400e8013000600242c383090a5a005e00480210ac2) (ReplayFast.packedGroup 1 0xb510a5a00243978003003a004c00080270cbd00064c1852d000a002c27f801d0042001c001805500121584006852510a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43806 : (runProg 6 (evenMask 217) (s43806,get4 s43806 0) p43806).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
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
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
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
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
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
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h64 h68 h74 h76 h79 h84 h94 h103 h111 h116 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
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
  have good : Claims4 f s43806 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3575,Z7216,(R u1 Z4 1)⟩,⟨Z969,(R (R Z4834 u12 12) u76 76),Z969,Z969⟩,⟨Z1753,(R Z5539 u120 120),Z1753,Z1753⟩,⟨(R u57 Z2524 57),Z6700,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨Z267,Z3818,Z7494,Z267⟩,⟨(R u71 Z1163 71),(R Z4910 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1903,Z5772,Z1903,Z1903⟩,⟨Z2746,(R Z6808 u68 68),Z2746,Z2746⟩⟩,⟨⟨(R Z462 u12 12),(R Z4146 u84 84),Z7692,(R Z462 u12 12)⟩,⟨Z1361,(R Z5128 u84 84),Z1361,Z1361⟩,⟨(R u57 Z2089 57),Z6044,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6905,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z784 u12 12),(R (R (R Z4754 u12 12) u76 76) u84 84),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1560,(R Z5337 u120 120),Z1560,Z1560⟩,⟨Z2270,Z6374,Z2270,Z2270⟩,⟨Z3376,(R Z7061 u74 74),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3633,Z7273,(R u65 Z25 65)⟩,⟨Z1046,(R (R Z4852 u12 12) u76 76),Z1046,Z1046⟩,⟨Z1787,(R Z5597 u127 127),Z1787,Z1787⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z6732 u68 68) u74 74),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z305 7),Z3866,Z7547,(R u7 Z305 7)⟩,⟨Z1200,Z4979,Z1200,Z1200⟩,⟨Z1954,(R Z5804 u120 120),Z1954,Z1954⟩,⟨(R u126 Z2816 126),(R Z6831 u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z599,Z4330,Z7749,Z599⟩,⟨Z1385,(R Z5168 u84 84),Z1385,Z1385⟩,⟨Z2151,(R Z6128 u74 74),Z2151,Z2151⟩,⟨(R u121 Z3058 121),Z6936,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4774 u12 12) u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1611,(R Z5407 u127 127),Z1611,Z1611⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6452,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3425,(R Z7084 u74 74),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3689,Z7328,(R u1 Z41 1)⟩,⟨Z1079,(R (R Z4870 u12 12) u76 76),Z1079,Z1079⟩,⟨Z1822,(R Z5677 u120 120),Z1822,Z1822⟩,⟨(R u116 Z2640 116),(R Z6750 u68 68),(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z3992 u12 12) u76 76),Z7590,(R u7 Z336 7)⟩,⟨(R u57 Z1248 57),(R Z5060 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1974,(R Z5852 u127 127),Z1974,Z1974⟩,⟨Z2850,(R Z6852 u68 68),Z2850,Z2850⟩⟩,⟨⟨(R Z647 u79 79),Z4636,Z7829,(R Z647 u79 79)⟩,⟨Z1407,(R Z5205 u120 120),Z1407,Z1407⟩,⟨(R Z2212 u47 47),Z6212,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u64 Z3220 64),Z6974,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z887,(R (R Z4795 u12 12) u76 76),Z887,Z887⟩,⟨(R u1 Z1663 1),(R Z5442 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2390 126),Z6532,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3489,(R Z7103 u74 74),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z160,Z3739,Z7427,Z160⟩,⟨(R Z1126 u94 94),(R (R Z4889 u12 12) u76 76),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u116 Z1856 116),Z5713,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2665,(R Z6783 u68 68),Z2665,Z2665⟩⟩,⟨⟨Z387,(R (R (R Z4040 u12 12) u76 76) u120 120),Z7626,Z387⟩,⟨(R Z1312 u58 58),(R Z5089 u84 84),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2047,(R Z5980 u68 68),Z2047,Z2047⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6884 u74 74),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4734 u12 12) u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5287,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2242,Z6280,Z2242,Z2242⟩,⟨Z3322,Z7018,Z3322,Z3322⟩⟩,⟨⟨Z922,(R (R Z4814 u12 12) u76 76),Z922,Z922⟩,⟨Z1712,(R Z5502 u127 127),Z1712,Z1712⟩,⟨(R u111 Z2482 111),Z6604,(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨Z3530,(R Z7145 u74 74),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3585,Z7229,(R u1 Z12 1)⟩,⟨Z975,(R (R Z4838 u12 12) u76 76),Z975,Z975⟩,⟨Z1758,(R Z5563 u120 120),Z1758,Z1758⟩,⟨(R u121 Z2542 121),(R Z6716 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z284,Z3825,Z7508,Z284⟩,⟨(R u71 Z1171 71),(R (R Z4920 u84 84) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z1921 u103 103),(R Z5780 u120 120),(R Z1921 u103 103),(R Z1921 u103 103)⟩,⟨Z2758,(R Z6813 u68 68),Z2758,Z2758⟩⟩,⟨⟨Z506,(R Z4170 u84 84),Z7705,Z506⟩,⟨Z1366,(R (R Z5135 u84 84) u120 120),Z1366,Z1366⟩,⟨(R u57 Z2097 57),Z6060,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3019 57),Z6918,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z804,(R (R (R Z4759 u12 12) u76 76) u84 84),Z804,Z804⟩,⟨Z1569,(R Z5351 u127 127),Z1569,Z1569⟩,⟨Z2276,Z6404,Z2276,Z2276⟩,⟨Z3384,(R Z7068 u74 74),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3644,Z7294,(R u65 Z29 65)⟩,⟨Z1053,(R (R Z4857 u12 12) u76 76),Z1053,Z1053⟩,⟨Z1791,(R Z5629 u120 120),Z1791,Z1791⟩,⟨Z2593,(R (R Z6736 u68 68) u74 74),Z2593,Z2593⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z3895 u12 12) u76 76),Z7568,(R u7 Z314 7)⟩,⟨Z1206,Z4994,Z1206,Z1206⟩,⟨Z1959,(R Z5831 u127 127),Z1959,Z1959⟩,⟨Z2826,(R Z6835 u68 68),Z2826,Z2826⟩⟩,⟨⟨Z606,Z4408,Z7759,Z606⟩,⟨Z1389,(R Z5172 u84 84),Z1389,Z1389⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6152 u74 74),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R Z3095 u52 52) u58 58),Z6940,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4779 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1623,(R (R Z5416 u120 120) u127 127),Z1623,Z1623⟩,⟨Z2330,Z6468,Z2330,Z2330⟩,⟨Z3441,(R Z7089 u74 74),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3707,Z7372,(R u65 Z67 65)⟩,⟨Z1103,(R (R Z4874 u12 12) u76 76),Z1103,Z1103⟩,⟨Z1829,(R Z5686 u127 127),Z1829,Z1829⟩,⟨(R u116 Z2645 116),(R Z6754 u68 68),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4004 u12 12) u76 76),Z7596,(R u7 Z340 7)⟩,⟨(R u121 Z1270 121),(R Z5066 u84 84),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u7 Z1984 7),(R (R Z5867 u120 120) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2873 u120 120) u127 127),(R Z6859 u68 68),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨Z652,Z4654,Z652,Z652⟩,⟨(R Z1419 u12 12),Z5223,(R Z1419 u12 12),(R Z1419 u12 12)⟩,⟨(R u111 Z2220 111),Z6236,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6985,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z907,(R (R Z4801 u12 12) u76 76),Z907,Z907⟩,⟨(R u1 Z1675 1),Z5458,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2396,Z6544,Z2396,Z2396⟩,⟨Z3503,(R Z7114 u74 74),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3776,Z7449,(R Z165 u12 12)⟩,⟨(R u7 Z1132 7),(R (R Z4894 u12 12) u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1871,Z5738,Z1871,Z1871⟩,⟨(R u116 Z2706 116),(R Z6793 u68 68),(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4048 u12 12) u76 76) u127 127),Z7639,(R u1 Z396 1)⟩,⟨(R Z1336 u94 94),(R Z5102 u84 84),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2056,(R Z5996 u68 68),Z2056,Z2056⟩,⟨(R u121 Z2953 121),(R Z6888 u74 74),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4739 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1487,(R Z5297 u127 127),Z1487,Z1487⟩,⟨Z2247,Z6308,Z2247,Z2247⟩,⟨Z3327,Z7033,Z3327,Z3327⟩⟩,⟨⟨Z938,(R (R Z4818 u12 12) u76 76),Z938,Z938⟩,⟨Z1724,Z5509,Z1724,Z1724⟩,⟨(R u111 Z2489 111),Z6616,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3546,(R Z7153 u74 74),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3606,Z7244,(R u1 Z16 1)⟩,⟨Z982,(R (R Z4843 u12 12) u76 76),Z982,Z982⟩,⟨Z1762,(R Z5578 u120 120),Z1762,Z1762⟩,⟨(R u121 Z2550 121),(R Z6720 u68 68),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z291,Z3837,Z7517,Z291⟩,⟨Z1177,Z4931,Z1177,Z1177⟩,⟨Z1925,(R Z5786 u120 120),Z1925,Z1925⟩,⟨Z2767,(R Z6819 u68 68),Z2767,Z2767⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4180 u84 84) u120 120),Z7714,(R Z517 u12 12)⟩,⟨Z1373,(R Z5142 u84 84),Z1373,Z1373⟩,⟨(R u121 Z2117 121),Z6076,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3030 57),Z6923,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R (R (R Z4764 u12 12) u76 76) u84 84),(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨Z1584,Z5368,Z1584,Z1584⟩,⟨Z2285,Z6416,Z2285,Z2285⟩,⟨Z3390,(R Z7073 u74 74),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3651,Z7299,(R u65 Z33 65)⟩,⟨Z1067,(R (R Z4862 u12 12) u76 76),Z1067,Z1067⟩,⟨(R Z1813 u103 103),(R Z5650 u120 120),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2605,(R (R Z6740 u68 68) u74 74),Z2605,Z2605⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z3974 u12 12) u76 76),Z7574,(R u71 Z318 71)⟩,⟨(R Z1229 u84 84),Z5008,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z1963,(R (R Z5836 u120 120) u127 127),Z1963,Z1963⟩,⟨Z2831,(R Z6841 u68 68),Z2831,Z2831⟩⟩,⟨⟨Z621,Z4548,Z7777,Z621⟩,⟨Z1393,(R (R Z5184 u84 84) u120 120),Z1393,Z1393⟩,⟨(R Z2185 u74 74),Z6180,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R Z3120 u128 128),Z6959,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z859,(R (R Z4784 u12 12) u76 76),Z859,Z859⟩,⟨Z1640,Z5427,Z1640,Z1640⟩,⟨Z2339,Z6492,Z2339,Z2339⟩,⟨Z3447,(R Z7095 u74 74),Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z88,Z3713,Z7391,Z88⟩,⟨Z1109,(R (R (R Z4880 u12 12) u76 76) u120 120),Z1109,Z1109⟩,⟨(R Z1839 u52 52),(R Z5701 u127 127),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u116 Z2649 116),(R Z6760 u68 68),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4014 u12 12) u76 76),Z7608,(R u7 Z344 7)⟩,⟨(R u121 Z1277 121),(R Z5071 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u7 Z1996 7),(R Z5956 u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2877 u103 103) u127 127),(R Z6865 u68 68),(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩⟩,⟨⟨Z663,Z4688,Z663,Z663⟩,⟨Z1427,Z5239,Z1427,Z1427⟩,⟨Z2224,Z6252,Z2224,Z2224⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6994,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R Z911 u84 84),(R (R Z4805 u12 12) u76 76),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u65 Z1694 65),(R Z5480 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R u111 (R (R Z2451 u79 79) u103 103) 111) u127 127),Z6568,(R (R u111 (R (R Z2451 u79 79) u103 103) 111) u127 127),(R (R u111 (R (R Z2451 u79 79) u103 103) 111) u127 127)⟩,⟨Z3515,(R Z7120 u74 74),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3783,Z7464,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z4898 u12 12) u76 76) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1883,(R Z5750 u120 120),Z1883,Z1883⟩,⟨(R (R u116 (R Z2717 u84 84) 116) u120 120),(R Z6798 u68 68),(R (R u116 (R Z2717 u84 84) 116) u120 120),(R (R u116 (R Z2717 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u65 Z424 65),Z4105,Z7659,(R u65 Z424 65)⟩,⟨Z1341,(R (R Z5112 u84 84) u120 120),Z1341,Z1341⟩,⟨Z2074,(R Z6008 u68 68),Z2074,Z2074⟩,⟨(R u121 Z2957 121),(R Z6892 u74 74),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4745 u12 12) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1497 u94 94),(R Z5307 u120 120),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2254,Z6328,Z2254,Z2254⟩,⟨Z3352,(R Z7048 u74 74),Z3352,Z3352⟩⟩,⟨⟨Z943,(R (R (R Z4825 u12 12) u76 76) u127 127),Z943,Z943⟩,⟨Z1734,(R Z5518 u120 120),Z1734,Z1734⟩,⟨Z2498,Z6636,Z2498,Z2498⟩,⟨Z3551,(R Z7163 u74 74),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,Z7265,(R u65 Z20 65)⟩,⟨(R Z996 u52 52),(R (R Z4847 u12 12) u76 76),(R Z996 u52 52),(R Z996 u52 52)⟩,⟨Z1767,(R (R Z5585 u120 120) u127 127),Z1767,Z1767⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6726 u68 68),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z296,Z3854,Z7526,Z296⟩,⟨Z1195,Z4967,Z1195,Z1195⟩,⟨(R (R Z1945 u46 46) u54 54),Z5794,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 Z2803 126),(R Z6824 u68 68),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z4272,Z7729,(R (R Z540 u76 76) u79 79)⟩,⟨Z1378,(R Z5158 u84 84),Z1378,Z1378⟩,⟨(R u121 Z2125 121),(R Z6104 u74 74),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3034 57),Z6928,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4768 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1603 u79 79) u127 127),(R Z5394 u120 120),(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨(R Z2293 u76 76),Z6428,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3417,(R Z7077 u74 74),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3665,Z7313,(R u1 Z37 1)⟩,⟨Z1074,(R (R Z4866 u12 12) u76 76),Z1074,Z1074⟩,⟨(R Z1817 u103 103),Z5661,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2632,(R (R Z6744 u68 68) u74 74),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z3980 u12 12) u76 76) u84 84),Z7584,(R u71 Z328 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5051 u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z1969,(R Z5846 u127 127),Z1969,Z1969⟩,⟨Z2839,(R Z6847 u68 68),Z2839,Z2839⟩⟩,⟨⟨Z632,(R Z4586 u127 127),Z7799,Z632⟩,⟨Z1398,(R (R (R Z5191 u84 84) u120 120) u127 127),Z1398,Z1398⟩,⟨Z2189,Z6196,Z2189,Z2189⟩,⟨(R u126 Z3197 126),Z6967,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z877,(R (R Z4790 u12 12) u76 76),Z877,Z877⟩,⟨(R (R Z1656 u94 94) u128 128),Z5431,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u126 Z2382 126),Z6508,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3471,(R Z7099 u74 74),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3729,Z7413,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1118,(R (R Z4885 u12 12) u76 76),Z1118,Z1118⟩,⟨Z1849,(R Z5705 u120 120),Z1849,Z1849⟩,⟨Z2656,(R Z6771 u68 68),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4030 u12 12) u76 76),Z7614,(R u71 Z368 71)⟩,⟨Z1288,(R Z5081 u84 84),Z1288,Z1288⟩,⟨Z2036,(R Z5964 u68 68),Z2036,Z2036⟩,⟨(R u57 Z2941 57),(R Z6873 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z687,(R Z4720 u127 127),Z687,Z687⟩,⟨(R (R Z1445 u76 76) u84 84),Z5272,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u111 Z2232 111),Z6266,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3318,Z7009,Z3318,Z3318⟩⟩,⟨⟨Z915,(R (R Z4809 u12 12) u76 76),Z915,Z915⟩,⟨(R u65 Z1701 65),(R Z5491 u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2472,Z6584,Z2472,Z2472⟩,⟨Z3522,(R Z7129 u74 74),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3789,Z7479,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1148 7),(R (R (R (R Z4902 u12 12) u76 76) u120 120) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1894,(R Z5758 u120 120),Z1894,Z1894⟩,⟨Z2738,(R Z6802 u68 68),Z2738,Z2738⟩⟩,⟨⟨(R u65 Z431 65),(R Z4131 u84 84),Z7681,(R u65 Z431 65)⟩,⟨Z1352,(R Z5119 u84 84),Z1352,Z1352⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z6028 u68 68),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u121 Z2961 121),(R Z6896 u74 74),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4749 u12 12) u76 76),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1554,(R (R Z5311 u120 120) u127 127),Z1554,Z1554⟩,⟨(R Z2266 u12 12),Z6356,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3359,(R Z7057 u74 74),Z3359,Z3359⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z4830 u12 12) u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1743,Z5527,Z1743,Z1743⟩,⟨(R u57 Z2512 57),Z6656,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3569,Z7195,Z3569,Z3569⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3577,Z7217,(R u1 Z5 1)⟩,⟨Z971,(R (R (R Z4835 u12 12) u76 76) u120 120),Z971,Z971⟩,⟨Z1755,(R Z5550 u127 127),Z1755,Z1755⟩,⟨(R u121 Z2535 121),(R (R Z6713 u68 68) u74 74),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z268,Z3821,Z7496,Z268⟩,⟨(R u71 Z1165 71),(R Z4914 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z1918 u103 103),(R Z5773 u127 127),(R Z1918 u103 103),(R Z1918 u103 103)⟩,⟨Z2748,(R Z6810 u68 68),Z2748,Z2748⟩⟩,⟨⟨(R Z464 u12 12),(R Z4162 u84 84),Z7693,(R Z464 u12 12)⟩,⟨Z1362,(R Z5130 u84 84),Z1362,Z1362⟩,⟨(R u57 Z2091 57),Z6048,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6909,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z798,(R (R (R Z4755 u12 12) u76 76) u84 84),Z798,Z798⟩,⟨Z1564,(R Z5339 u127 127),Z1564,Z1564⟩,⟨Z2271,Z6376,Z2271,Z2271⟩,⟨Z3378,(R Z7062 u74 74),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3635,Z7274,(R u65 Z26 65)⟩,⟨Z1047,(R (R Z4853 u12 12) u76 76),Z1047,Z1047⟩,⟨Z1788,(R Z5614 u120 120),Z1788,Z1788⟩,⟨(R u116 Z2587 116),(R (R Z6733 u68 68) u74 74),(R u116 Z2587 116),(R u116 Z2587 116)⟩⟩,⟨⟨(R u7 Z306 7),Z3868,Z7548,(R u7 Z306 7)⟩,⟨Z1201,Z4983,Z1201,Z1201⟩,⟨Z1955,(R Z5806 u127 127),Z1955,Z1955⟩,⟨(R u126 Z2818 126),(R Z6832 u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z602,Z4369,Z7750,Z602⟩,⟨Z1386,(R (R Z5169 u84 84) u120 120),Z1386,Z1386⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6136 u74 74),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z3059 121),Z6937,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4775 u12 12) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1612,(R Z5412 u120 120),Z1612,Z1612⟩,⟨(R (R Z2320 u46 46) u61 61),Z6456,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3427,(R Z7085 u74 74),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3690,Z7333,(R u1 Z42 1)⟩,⟨Z1082,(R (R Z4871 u12 12) u76 76),Z1082,Z1082⟩,⟨Z1823,Z5678,Z1823,Z1823⟩,⟨(R u116 Z2642 116),(R Z6751 u68 68),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z3996 u12 12) u76 76),Z7591,(R u7 Z337 7)⟩,⟨(R u57 Z1253 57),(R Z5061 u84 84),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z1975,(R Z5857 u120 120),Z1975,Z1975⟩,⟨Z2851,(R Z6856 u68 68),Z2851,Z2851⟩⟩,⟨⟨(R Z649 u79 79),(R Z4640 u120 120),Z7845,(R Z649 u79 79)⟩,⟨Z1409,(R Z5207 u127 127),Z1409,Z1409⟩,⟨(R u111 Z2216 111),Z6216,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6975,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z895,(R (R (R Z4796 u12 12) u76 76) u120 120),Z895,Z895⟩,⟨(R u1 Z1666 1),(R Z5451 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2391 126),Z6536,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3498,(R Z7106 u74 74),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3756,Z7437,(R Z162 u12 12)⟩,⟨(R Z1127 u94 94),(R (R Z4890 u12 12) u76 76),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u116 Z1858 116),(R Z5714 u120 120),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 Z2694 116),(R Z6785 u68 68),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4042 u12 12) u76 76),Z7629,(R u1 Z389 1)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5096 u84 84),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2052,(R Z5984 u68 68),Z2052,Z2052⟩,⟨(R u121 Z2950 121),(R Z6885 u74 74),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R (R Z4735 u12 12) u76 76),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5288,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2243,Z6292,Z2243,Z2243⟩,⟨Z3324,Z7021,Z3324,Z3324⟩⟩,⟨⟨Z926,(R (R Z4815 u12 12) u76 76),Z926,Z926⟩,⟨Z1713,(R Z5505 u127 127),Z1713,Z1713⟩,⟨(R u111 Z2484 111),Z6608,(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3531,(R Z7146 u74 74),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3589,Z7232,(R u1 Z13 1)⟩,⟨Z976,(R (R Z4839 u12 12) u76 76),Z976,Z976⟩,⟨Z1759,(R Z5565 u127 127),Z1759,Z1759⟩,⟨(R u121 Z2544 121),(R Z6717 u68 68),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z287,Z3830,Z7512,Z287⟩,⟨(R u71 Z1172 71),Z4921,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1922,(R Z5782 u127 127),Z1922,Z1922⟩,⟨Z2761,(R Z6814 u68 68),Z2761,Z2761⟩⟩,⟨⟨Z512,(R Z4171 u84 84),Z7707,Z512⟩,⟨Z1369,(R Z5136 u84 84),Z1369,Z1369⟩,⟨(R u57 Z2099 57),Z6064,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3021 57),Z6919,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R (R (R Z4761 u12 12) u76 76) u84 84),(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨Z1574,Z5355,Z1574,Z1574⟩,⟨Z2279,Z6408,Z2279,Z2279⟩,⟨Z3385,(R Z7069 u74 74),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3645,Z7295,(R u65 Z30 65)⟩,⟨Z1058,(R (R Z4859 u12 12) u76 76),Z1058,Z1058⟩,⟨Z1793,(R Z5631 u127 127),Z1793,Z1793⟩,⟨(R u116 Z2598 116),(R (R Z6737 u68 68) u74 74),(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u7 Z315 7),(R Z3903 u84 84),Z7569,(R u7 Z315 7)⟩,⟨Z1207,Z4998,Z1207,Z1207⟩,⟨Z1960,(R Z5832 u120 120),Z1960,Z1960⟩,⟨Z2827,(R Z6838 u68 68),Z2827,Z2827⟩⟩,⟨⟨Z609,Z4423,Z7769,Z609⟩,⟨Z1390,(R (R Z5177 u84 84) u127 127),Z1390,Z1390⟩,⟨Z2164,(R Z6168 u74 74),Z2164,Z2164⟩,⟨(R u116 Z3105 116),Z6942,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4780 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u64 Z1626 64),Z5419,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u111 Z2332 111),Z6472,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3443,(R Z7090 u74 74),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3708,Z7373,(R u65 Z68 65)⟩,⟨Z1105,(R (R (R Z4875 u12 12) u76 76) u127 127),Z1105,Z1105⟩,⟨Z1831,Z5689,Z1831,Z1831⟩,⟨(R u116 Z2646 116),(R Z6756 u68 68),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4006 u12 12) u76 76),Z7598,(R u7 Z341 7)⟩,⟨(R u121 Z1271 121),(R Z5068 u84 84),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u7 Z1987 7),(R Z5869 u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2874 u103 103) u120 120),(R Z6862 u68 68),(R (R Z2874 u103 103) u120 120),(R (R Z2874 u103 103) u120 120)⟩⟩,⟨⟨Z653,(R Z4662 u120 120),Z653,Z653⟩,⟨(R Z1420 u12 12),Z5231,(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨(R u111 Z2221 111),Z6240,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6987,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z908,(R (R Z4802 u12 12) u76 76),Z908,Z908⟩,⟨Z1680,(R Z5463 u127 127),Z1680,Z1680⟩,⟨(R u111 Z2428 111),Z6548,(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3505,(R Z7117 u74 74),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3778,Z7454,(R Z166 u12 12)⟩,⟨(R u7 Z1135 7),(R (R (R Z4895 u12 12) u76 76) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1874,Z5739,Z1874,Z1874⟩,⟨(R (R u116 Z2713 116) u120 120),(R Z6794 u68 68),(R (R u116 Z2713 116) u120 120),(R (R u116 Z2713 116) u120 120)⟩⟩,⟨⟨(R u1 Z398 1),Z4060,Z7643,(R u1 Z398 1)⟩,⟨(R (R Z1337 u74 74) u94 94),(R Z5107 u84 84),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2067,(R Z6000 u68 68),Z2067,Z2067⟩,⟨(R u121 Z2954 121),(R Z6889 u74 74),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4741 u12 12) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1490,Z5303,Z1490,Z1490⟩,⟨Z2248,Z6316,Z2248,Z2248⟩,⟨Z3328,(R Z7037 u74 74),Z3328,Z3328⟩⟩,⟨⟨Z940,(R (R Z4821 u12 12) u76 76),Z940,Z940⟩,⟨Z1726,Z5510,Z1726,Z1726⟩,⟨Z2491,Z6628,Z2491,Z2491⟩,⟨Z3547,(R Z7154 u74 74),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3609,Z7250,(R u1 Z17 1)⟩,⟨Z984,(R (R Z4844 u12 12) u76 76),Z984,Z984⟩,⟨Z1763,(R Z5580 u127 127),Z1763,Z1763⟩,⟨(R u121 Z2551 121),(R Z6723 u68 68),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z293,Z3839,Z7518,Z293⟩,⟨Z1182,Z4946,Z1182,Z1182⟩,⟨Z1928,(R (R Z5787 u120 120) u127 127),Z1928,Z1928⟩,⟨Z2769,(R Z6821 u68 68),Z2769,Z2769⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4188 u84 84) u127 127),Z7719,(R Z518 u12 12)⟩,⟨Z1375,(R Z5151 u84 84),Z1375,Z1375⟩,⟨(R u121 Z2119 121),Z6080,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3031 57),Z6924,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z811,(R (R (R (R Z4765 u12 12) u76 76) u84 84) u120 120),Z811,Z811⟩,⟨Z1590,(R Z5379 u120 120),Z1590,Z1590⟩,⟨Z2289,Z6420,Z2289,Z2289⟩,⟨Z3412,(R Z7074 u74 74),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3653,Z7300,(R u65 Z34 65)⟩,⟨Z1070,(R (R Z4863 u12 12) u76 76),Z1070,Z1070⟩,⟨(R Z1814 u103 103),(R (R Z5651 u120 120) u127 127),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2611,(R (R Z6741 u68 68) u74 74),Z2611,Z2611⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z3976 u12 12) u76 76),Z7578,(R u71 Z319 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5036,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z1965,(R Z5837 u127 127),Z1965,Z1965⟩,⟨Z2834,(R Z6842 u68 68),Z2834,Z2834⟩⟩,⟨⟨Z623,Z4554,Z7778,Z623⟩,⟨Z1394,(R (R Z5186 u84 84) u127 127),Z1394,Z1394⟩,⟨(R Z2186 u74 74),Z6184,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6961,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z864,(R (R Z4786 u12 12) u76 76),Z864,Z864⟩,⟨Z1649,(R Z5428 u120 120),Z1649,Z1649⟩,⟨Z2346,Z6496,Z2346,Z2346⟩,⟨Z3456,(R Z7096 u74 74),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3715,Z7404,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1112,(R (R Z4881 u12 12) u76 76),Z1112,Z1112⟩,⟨Z1845,(R Z5702 u120 120),Z1845,Z1845⟩,⟨Z2651,(R Z6763 u68 68),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4018 u12 12) u76 76),Z7611,(R u71 Z362 71)⟩,⟨(R u121 Z1279 121),(R (R Z5072 u84 84) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2030,(R (R Z5958 u68 68) u74 74),Z2030,Z2030⟩,⟨(R u64 Z2887 64),(R Z6868 u68 68),(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4699 u120 120),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1433,Z5243,Z1433,Z1433⟩,⟨Z2225,Z6256,Z2225,Z2225⟩,⟨(R u64 (R u62 Z3279 62) 64),Z6996,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R Z912 u84 84),(R (R Z4806 u12 12) u76 76),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u65 Z1695 65),Z5484,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R u111 (R (R Z2452 u79 79) u103 103) 111) u127 127),Z6572,(R (R u111 (R (R Z2452 u79 79) u103 103) 111) u127 127),(R (R u111 (R (R Z2452 u79 79) u103 103) 111) u127 127)⟩,⟨Z3517,(R Z7122 u74 74),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3784,Z7468,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z4899 u12 12) u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1885,(R (R Z5751 u120 120) u127 127),Z1885,Z1885⟩,⟨(R (R u116 (R Z2718 u84 84) 116) u120 120),(R Z6799 u68 68),(R (R u116 (R Z2718 u84 84) 116) u120 120),(R (R u116 (R Z2718 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u65 Z427 65),Z4108,Z7662,(R u65 Z427 65)⟩,⟨Z1346,(R (R Z5114 u84 84) u127 127),Z1346,Z1346⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z6012 u68 68),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u121 Z2958 121),(R Z6893 u74 74),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z758,(R (R Z4746 u12 12) u76 76),Z758,Z758⟩,⟨(R Z1498 u94 94),Z5308,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2256,Z6332,Z2256,Z2256⟩,⟨Z3353,(R Z7054 u74 74),Z3353,Z3353⟩⟩,⟨⟨Z956,(R (R Z4826 u12 12) u76 76),Z956,Z956⟩,⟨Z1735,Z5519,Z1735,Z1735⟩,⟨(R Z2506 u128 128),Z6638,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3563,Z7173,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,Z7267,(R u65 Z21 65)⟩,⟨Z1023,(R (R (R Z4848 u12 12) u76 76) u127 127),Z1023,Z1023⟩,⟨Z1770,(R Z5586 u127 127),Z1770,Z1770⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6727 u68 68),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z297,Z3858,Z7532,Z297⟩,⟨Z1197,Z4975,Z1197,Z1197⟩,⟨Z1951,(R Z5795 u127 127),Z1951,Z1951⟩,⟨(R u126 Z2806 126),(R Z6825 u68 68),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),Z4284,Z7741,(R (R Z541 u76 76) u79 79)⟩,⟨Z1379,(R (R Z5162 u84 84) u120 120),Z1379,Z1379⟩,⟨(R u121 Z2126 121),(R Z6108 u74 74),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3046 121),Z6932,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4769 u12 12) u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1604 u79 79) u127 127),Z5397,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R Z2294 u76 76),Z6432,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3420,(R Z7078 u74 74),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3668,Z7316,(R u1 Z38 1)⟩,⟨Z1075,(R (R (R Z4867 u12 12) u76 76) u127 127),Z1075,Z1075⟩,⟨Z1818,Z5665,Z1818,Z1818⟩,⟨(R Z2634 u52 52),(R (R Z6747 u68 68) u74 74),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u103 103),(R (R Z3984 u12 12) u76 76),Z7587,(R (R (R u71 Z333 71) u79 79) u103 103)⟩,⟨Z1235,(R Z5053 u127 127),Z1235,Z1235⟩,⟨Z1971,(R Z5849 u127 127),Z1971,Z1971⟩,⟨Z2842,(R Z6848 u68 68),Z2842,Z2842⟩⟩,⟨⟨Z635,Z4614,Z7808,Z635⟩,⟨Z1399,Z5193,Z1399,Z1399⟩,⟨Z2198,Z6200,Z2198,Z2198⟩,⟨(R u126 Z3198 126),Z6970,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z879,(R (R Z4792 u12 12) u76 76),Z879,Z879⟩,⟨(R Z1657 u128 128),Z5435,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u126 Z2384 126),Z6512,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3472,(R Z7100 u74 74),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3732,Z7416,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1121,(R (R (R Z4886 u12 12) u76 76) u120 120),Z1121,Z1121⟩,⟨(R u116 Z1850 116),(R (R Z5706 u120 120) u127 127),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2657,(R Z6772 u68 68),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4034 u12 12) u76 76),Z7617,(R u71 Z369 71)⟩,⟨Z1302,(R (R Z5085 u84 84) u120 120),Z1302,Z1302⟩,⟨Z2041,(R Z5968 u68 68),Z2041,Z2041⟩,⟨(R u57 Z2945 57),(R Z6874 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z693,(R Z4724 u120 120),Z693,Z693⟩,⟨Z1447,(R Z5274 u120 120),Z1447,Z1447⟩,⟨(R u111 Z2233 111),Z6268,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3319,Z7011,Z3319,Z3319⟩⟩,⟨⟨(R Z916 u84 84),(R (R (R Z4810 u12 12) u76 76) u120 120),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u65 Z1703 65),(R Z5496 u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u64 Z2473 64),Z6588,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3524,(R Z7130 u74 74),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3792,Z7482,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z4903 u12 12) u76 76) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1895,Z5759,Z1895,Z1895⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6805 u68 68),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R Z436 u74 74),(R Z4136 u84 84),Z7684,(R Z436 u74 74)⟩,⟨Z1355,(R Z5121 u84 84),Z1355,Z1355⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z6030 u74 74),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u121 Z2962 121),(R Z6897 u74 74),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z780 u12 12),(R (R (R Z4750 u12 12) u76 76) u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1556,(R Z5312 u127 127),Z1556,Z1556⟩,⟨(R Z2267 u12 12),Z6360,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3372,(R Z7058 u74 74),Z3372,Z3372⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z4831 u12 12) u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1744,Z5528,Z1744,Z1744⟩,⟨(R u57 Z2518 57),Z6660,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3570,Z7202,Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3579,Z7219,(R u1 Z6 1)⟩,⟨Z972,(R (R Z4836 u12 12) u76 76),Z972,Z972⟩,⟨Z1756,Z5561,Z1756,Z1756⟩,⟨(R u121 Z2538 121),(R Z6714 u68 68),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z269,Z3823,Z7497,Z269⟩,⟨(R u71 Z1167 71),(R Z4915 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z1919 u103 103),(R Z5778 u127 127),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2751,(R Z6811 u68 68),Z2751,Z2751⟩⟩,⟨⟨Z493,(R Z4164 u84 84),Z7696,Z493⟩,⟨Z1363,(R Z5132 u84 84),Z1363,Z1363⟩,⟨(R u57 Z2093 57),Z6052,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6910,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z799,(R (R (R Z4756 u12 12) u76 76) u84 84),Z799,Z799⟩,⟨Z1565,Z5348,Z1565,Z1565⟩,⟨Z2273,Z6380,Z2273,Z2273⟩,⟨Z3380,(R Z7063 u74 74),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3641,Z7283,(R u65 Z27 65)⟩,⟨Z1049,(R (R Z4854 u12 12) u76 76),Z1049,Z1049⟩,⟨Z1789,(R Z5616 u127 127),Z1789,Z1789⟩,⟨(R u116 Z2589 116),(R (R Z6734 u68 68) u74 74),(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u7 Z308 7),Z3875,Z7557,(R u7 Z308 7)⟩,⟨Z1203,Z4987,Z1203,Z1203⟩,⟨Z1956,Z5828,Z1956,Z1956⟩,⟨(R Z2821 u120 120),(R Z6833 u68 68),(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨Z603,Z4390,Z7754,Z603⟩,⟨Z1387,(R Z5170 u84 84),Z1387,Z1387⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6138 u74 74),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z3060 121),Z6938,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4776 u12 12) u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1614,Z5413,Z1614,Z1614⟩,⟨(R u111 Z2323 111),Z6460,(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨Z3428,(R Z7086 u74 74),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3691,Z7357,(R u1 Z43 1)⟩,⟨Z1088,(R (R Z4872 u12 12) u76 76),Z1088,Z1088⟩,⟨Z1825,(R Z5679 u127 127),Z1825,Z1825⟩,⟨(R u116 Z2643 116),(R Z6752 u68 68),(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4000 u12 12) u76 76),Z7592,(R u7 Z338 7)⟩,⟨(R u121 Z1265 121),(R Z5063 u84 84),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1976,(R (R Z5861 u120 120) u127 127),Z1976,Z1976⟩,⟨Z2864,(R Z6857 u68 68),Z2864,Z2864⟩⟩,⟨⟨Z650,Z4644,Z650,Z650⟩,⟨Z1412,Z5216,Z1412,Z1412⟩,⟨Z2217,Z6220,Z2217,Z2217⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6977,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z897,(R (R Z4797 u12 12) u76 76),Z897,Z897⟩,⟨(R u1 Z1672 1),Z5452,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2393 126),Z6538,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3500,(R Z7107 u74 74),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3763,Z7446,(R Z163 u12 12)⟩,⟨(R Z1128 u94 94),(R (R (R Z4891 u12 12) u76 76) u120 120),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u116 Z1861 116),Z5719,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u116 Z2695 116),(R Z6786 u68 68),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4044 u12 12) u76 76),Z7633,(R u1 Z392 1)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5098 u84 84),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2053,(R Z5988 u68 68),Z2053,Z2053⟩,⟨(R u121 Z2951 121),(R Z6886 u74 74),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z704 u74 74) u94 94),(R (R Z4736 u12 12) u76 76),(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨Z1484,Z5290,Z1484,Z1484⟩,⟨Z2244,Z6300,Z2244,Z2244⟩,⟨Z3325,Z7026,Z3325,Z3325⟩⟩,⟨⟨Z928,(R (R Z4816 u12 12) u76 76),Z928,Z928⟩,⟨Z1714,(R (R Z5507 u120 120) u127 127),Z1714,Z1714⟩,⟨(R u111 Z2485 111),Z6612,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3534,(R Z7147 u74 74),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3591,Z7234,(R u1 Z14 1)⟩,⟨Z978,(R (R Z4840 u12 12) u76 76),Z978,Z978⟩,⟨Z1760,(R Z5571 u127 127),Z1760,Z1760⟩,⟨(R u121 Z2547 121),(R Z6718 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z288,Z3833,Z7514,Z288⟩,⟨(R u71 Z1174 71),Z4923,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z1923 u103 103),(R Z5783 u120 120),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨Z2764,(R Z6817 u68 68),Z2764,Z2764⟩⟩,⟨⟨(R Z514 u12 12),(R Z4172 u84 84),Z7708,(R Z514 u12 12)⟩,⟨Z1370,(R (R Z5137 u84 84) u127 127),Z1370,Z1370⟩,⟨(R u121 Z2112 121),Z6068,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3022 57),Z6920,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R (R (R Z4762 u12 12) u76 76) u84 84),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨Z1580,Z5361,Z1580,Z1580⟩,⟨Z2280,Z6410,Z2280,Z2280⟩,⟨Z3386,(R Z7070 u74 74),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3647,Z7297,(R u65 Z31 65)⟩,⟨Z1060,(R (R Z4860 u12 12) u76 76),Z1060,Z1060⟩,⟨Z1799,Z5648,Z1799,Z1799⟩,⟨(R u116 Z2599 116),(R (R Z6738 u68 68) u74 74),(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨(R u7 Z316 7),Z3931,Z7571,(R u7 Z316 7)⟩,⟨Z1210,Z5000,Z1210,Z1210⟩,⟨Z1961,(R Z5834 u127 127),Z1961,Z1961⟩,⟨Z2828,(R Z6839 u68 68),Z2828,Z2828⟩⟩,⟨⟨Z615,Z4474,Z7771,Z615⟩,⟨Z1391,(R (R Z5182 u84 84) u127 127),Z1391,Z1391⟩,⟨Z2173,Z6172,Z2173,Z2173⟩,⟨(R u116 Z3106 116),Z6948,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4781 u12 12) u76 76) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1637,Z5423,Z1637,Z1637⟩,⟨(R u111 Z2334 111),Z6476,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3445,(R Z7091 u74 74),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3710,Z7378,(R u65 Z71 65)⟩,⟨Z1106,(R (R Z4878 u12 12) u76 76),Z1106,Z1106⟩,⟨Z1833,Z5691,Z1833,Z1833⟩,⟨(R u116 Z2647 116),(R Z6757 u68 68),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4010 u12 12) u76 76),Z7605,(R u7 Z342 7)⟩,⟨(R u121 Z1274 121),(R Z5069 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u7 Z1990 7),(R (R Z5870 u120 120) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z2875 u103 103) u120 120) u127 127),(R Z6863 u68 68),(R (R (R Z2875 u103 103) u120 120) u127 127),(R (R (R Z2875 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z654,Z4666,Z654,Z654⟩,⟨Z1421,(R Z5234 u127 127),Z1421,Z1421⟩,⟨(R u111 Z2222 111),Z6244,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6988,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z909,(R (R Z4803 u12 12) u76 76),Z909,Z909⟩,⟨(R u65 Z1689 65),(R Z5470 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u111 (R (R Z2449 u79 79) u103 103) 111),Z6550,(R u111 (R (R Z2449 u79 79) u103 103) 111),(R u111 (R (R Z2449 u79 79) u103 103) 111)⟩,⟨Z3506,(R Z7118 u74 74),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z194,Z3780,Z7461,Z194⟩,⟨(R u7 Z1137 7),(R (R Z4896 u12 12) u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1876,(R Z5740 u120 120),Z1876,Z1876⟩,⟨(R (R u116 (R Z2715 u84 84) 116) u120 120),(R Z6795 u68 68),(R (R u116 (R Z2715 u84 84) 116) u120 120),(R (R u116 (R Z2715 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u1 Z404 1),Z4068,Z7647,(R u1 Z404 1)⟩,⟨(R (R Z1339 u74 74) u94 94),(R Z5110 u84 84),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2069,(R Z6002 u68 68),Z2069,Z2069⟩,⟨(R u121 Z2955 121),(R Z6890 u74 74),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4742 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1495 u94 94),(R Z5304 u120 120),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2250,Z6322,Z2250,Z2250⟩,⟨Z3339,(R Z7039 u74 74),Z3339,Z3339⟩⟩,⟨⟨Z941,(R (R Z4822 u12 12) u76 76),Z941,Z941⟩,⟨Z1727,Z5513,Z1727,Z1727⟩,⟨Z2493,Z6632,Z2493,Z2493⟩,⟨Z3548,(R Z7157 u74 74),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3610,Z7252,(R u1 Z18 1)⟩,⟨Z987,(R (R Z4845 u12 12) u76 76),Z987,Z987⟩,⟨Z1764,(R Z5581 u120 120),Z1764,Z1764⟩,⟨Z2556,(R Z6724 u68 68),Z2556,Z2556⟩⟩,⟨⟨Z294,Z3840,Z7523,Z294⟩,⟨Z1193,(R Z4949 u120 120),Z1193,Z1193⟩,⟨Z1931,(R Z5788 u127 127),Z1931,Z1931⟩,⟨Z2770,(R Z6822 u68 68),Z2770,Z2770⟩⟩,⟨⟨Z519,Z4240,Z7723,Z519⟩,⟨Z1376,(R (R Z5154 u84 84) u120 120),Z1376,Z1376⟩,⟨(R u121 Z2121 121),Z6084,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3032 57),Z6925,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4766 u12 12) u76 76) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1600 u79 79),(R Z5381 u127 127),(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R Z2290 u76 76),Z6422,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3413,(R Z7075 u74 74),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z35,Z3661,Z7301,Z35⟩,⟨Z1072,(R (R Z4864 u12 12) u76 76),Z1072,Z1072⟩,⟨Z1815,(R Z5652 u127 127),Z1815,Z1815⟩,⟨Z2613,(R (R Z6742 u68 68) u74 74),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z3978 u12 12) u76 76) u84 84),Z7581,(R u71 Z321 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5046 u127 127),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z1966,(R Z5840 u120 120),Z1966,Z1966⟩,⟨Z2836,(R Z6843 u68 68),Z2836,Z2836⟩⟩,⟨⟨Z625,Z4582,Z7787,Z625⟩,⟨Z1395,(R (R Z5187 u84 84) u120 120),Z1395,Z1395⟩,⟨(R Z2187 u74 74),Z6188,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6964,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z866,(R (R Z4787 u12 12) u76 76),Z866,Z866⟩,⟨(R (R Z1654 u94 94) u128 128),Z5429,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u126 Z2377 126),Z6500,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3469,(R Z7097 u74 74),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3722,Z7406,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1114,(R (R (R Z4882 u12 12) u76 76) u127 127),Z1114,Z1114⟩,⟨Z1846,Z5703,Z1846,Z1846⟩,⟨Z2652,(R Z6764 u68 68),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4022 u12 12) u76 76),Z7612,(R u71 Z363 71)⟩,⟨(R u121 Z1280 121),(R Z5073 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2031,(R (R Z5960 u68 68) u74 74),Z2031,Z2031⟩,⟨Z2888,(R Z6869 u68 68),Z2888,Z2888⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4707 u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5256,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u111 Z2226 111),Z6260,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7001,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z4807 u12 12) u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u65 Z1698 65),(R Z5487 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R u111 (R (R Z2453 u79 79) u103 103) 111) u127 127),Z6576,(R (R u111 (R (R Z2453 u79 79) u103 103) 111) u127 127),(R (R u111 (R (R Z2453 u79 79) u103 103) 111) u127 127)⟩,⟨Z3519,(R Z7123 u74 74),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3786,Z7469,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1145 7),(R (R (R Z4900 u12 12) u76 76) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1888,(R Z5752 u127 127),Z1888,Z1888⟩,⟨Z2719,(R Z6800 u68 68),Z2719,Z2719⟩⟩,⟨⟨(R u65 Z428 65),Z4116,Z7668,(R u65 Z428 65)⟩,⟨Z1347,(R Z5115 u84 84),Z1347,Z1347⟩,⟨(R Z2078 u103 103),(R Z6014 u68 68),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u121 Z2959 121),(R Z6894 u74 74),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z761,(R (R Z4747 u12 12) u76 76),Z761,Z761⟩,⟨Z1499,(R Z5309 u127 127),Z1499,Z1499⟩,⟨Z2259,Z6348,Z2259,Z2259⟩,⟨Z3355,(R Z7055 u74 74),Z3355,Z3355⟩⟩,⟨⟨Z958,(R (R Z4828 u12 12) u76 76),Z958,Z958⟩,⟨Z1739,(R Z5520 u127 127),Z1739,Z1739⟩,⟨Z2507,Z6640,Z2507,Z2507⟩,⟨Z3566,Z7176,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3627,Z7268,(R u65 Z22 65)⟩,⟨Z1032,(R (R Z4849 u12 12) u76 76),Z1032,Z1032⟩,⟨Z1771,Z5590,Z1771,Z1771⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6730 u68 68),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨Z298,Z3859,Z7541,Z298⟩,⟨Z1198,(R Z4976 u120 120),Z1198,Z1198⟩,⟨Z1952,Z5796,Z1952,Z1952⟩,⟨(R u126 Z2807 126),(R Z6828 u68 68),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R Z543 u76 76),Z4300,Z7743,(R Z543 u76 76)⟩,⟨Z1381,(R (R Z5164 u84 84) u127 127),Z1381,Z1381⟩,⟨(R u121 Z2128 121),(R Z6120 u74 74),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3047 121),Z6933,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4771 u12 12) u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1605 u79 79) u127 127),(R Z5400 u120 120),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨Z2295,Z6436,Z2295,Z2295⟩,⟨Z3422,(R Z7082 u74 74),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3670,Z7320,(R u1 Z39 1)⟩,⟨Z1076,(R (R Z4868 u12 12) u76 76),Z1076,Z1076⟩,⟨Z1819,(R Z5669 u120 120),Z1819,Z1819⟩,⟨(R Z2635 u52 52),(R Z6748 u68 68),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z334,(R (R Z3988 u12 12) u76 76),Z7588,Z334⟩,⟨(R u57 Z1239 57),(R Z5058 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1972,(R Z5850 u120 120),Z1972,Z1972⟩,⟨Z2848,(R Z6849 u68 68),Z2848,Z2848⟩⟩,⟨⟨Z644,(R Z4618 u127 127),Z7823,Z644⟩,⟨Z1403,Z5195,Z1403,Z1403⟩,⟨Z2204,Z6206,Z2204,Z2204⟩,⟨(R u126 Z3207 126),Z6972,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z882,(R (R Z4793 u12 12) u76 76),Z882,Z882⟩,⟨(R (R Z1658 u94 94) u128 128),Z5439,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u126 Z2386 126),Z6516,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3475,(R Z7101 u74 74),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3733,Z7418,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1123 u94 94),(R (R Z4887 u12 12) u76 76),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u116 Z1852 116),(R Z5707 u127 127),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2658,(R Z6774 u68 68),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4036 u12 12) u76 76),Z7619,(R u71 Z370 71)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5087 u84 84) u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2042,(R Z5972 u68 68),Z2042,Z2042⟩,⟨(R u57 Z2946 57),(R Z6877 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R Z4732 u127 127),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1461,(R Z5276 u127 127),Z1461,Z1461⟩,⟨(R u111 Z2234 111),Z6272,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨Z3320,Z7016,Z3320,Z3320⟩⟩,⟨⟨Z917,(R (R Z4811 u12 12) u76 76),Z917,Z917⟩,⟨(R u65 Z1704 65),(R Z5498 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u64 Z2474 64),Z6600,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3525,(R Z7132 u74 74),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3801,Z7490,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1158 71),(R Z4904 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1897,(R Z5760 u127 127),Z1897,Z1897⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6806 u68 68),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z459,(R Z4142 u84 84),Z7689,Z459⟩,⟨Z1358,(R (R Z5126 u84 84) u127 127),Z1358,Z1358⟩,⟨Z2083,(R Z6032 u74 74),Z2083,Z2083⟩,⟨(R u121 Z2963 121),(R Z6900 u74 74),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z782,(R (R (R Z4751 u12 12) u76 76) u84 84),Z782,Z782⟩,⟨Z1557,Z5319,Z1557,Z1557⟩,⟨(R Z2268 u12 12),Z6364,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3373,(R Z7059 u74 74),Z3373,Z3373⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z4832 u12 12) u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1746,(R Z5529 u120 120),Z1746,Z1746⟩,⟨(R u57 Z2521 57),Z6672,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3572,Z7204,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3581,Z7220,(R u1 Z7 1)⟩,⟨Z973,(R (R (R Z4837 u12 12) u76 76) u127 127),Z973,Z973⟩,⟨Z1757,Z5562,Z1757,Z1757⟩,⟨(R u121 Z2541 121),(R Z6715 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z270,Z3824,Z7505,Z270⟩,⟨(R u71 Z1169 71),(R Z4917 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z1920 u103 103),Z5779,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2757,(R Z6812 u68 68),Z2757,Z2757⟩⟩,⟨⟨Z505,(R Z4168 u84 84),Z7698,Z505⟩,⟨Z1365,(R Z5134 u84 84),Z1365,Z1365⟩,⟨(R u57 Z2095 57),Z6056,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6913,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z800,(R (R (R Z4758 u12 12) u76 76) u84 84),Z800,Z800⟩,⟨Z1566,(R Z5349 u120 120),Z1566,Z1566⟩,⟨Z2274,Z6400,Z2274,Z2274⟩,⟨Z3382,(R Z7064 u74 74),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3642,Z7293,(R u65 Z28 65)⟩,⟨Z1051,(R (R (R Z4856 u12 12) u76 76) u120 120),Z1051,Z1051⟩,⟨Z1790,Z5628,Z1790,Z1790⟩,⟨(R u116 Z2590 116),(R (R Z6735 u68 68) u74 74),(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u7 Z310 7),Z3881,Z7567,(R u7 Z310 7)⟩,⟨Z1205,Z4991,Z1205,Z1205⟩,⟨Z1957,(R Z5829 u120 120),Z1957,Z1957⟩,⟨Z2825,(R Z6834 u68 68),Z2825,Z2825⟩⟩,⟨⟨Z605,Z4392,Z7755,Z605⟩,⟨Z1388,(R (R Z5171 u84 84) u127 127),Z1388,Z1388⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6148 u74 74),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3071,Z6939,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4778 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u64 Z1615 64),(R Z5414 u127 127),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u111 Z2325 111),Z6464,(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨Z3430,(R Z7088 u74 74),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3696,Z7370,(R u1 Z44 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z4873 u12 12) u76 76) u120 120),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1827,Z5683,Z1827,Z1827⟩,⟨(R u116 Z2644 116),(R Z6753 u68 68),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4002 u12 12) u76 76),Z7593,(R u7 Z339 7)⟩,⟨(R u121 Z1268 121),(R Z5065 u84 84),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u7 Z1981 7),(R Z5863 u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z2872 u103 103) u120 120) u127 127),(R Z6858 u68 68),(R (R (R Z2872 u103 103) u120 120) u127 127),(R (R (R Z2872 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4648 u127 127),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R Z1415 u12 12),Z5222,(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨Z2219,Z6232,Z2219,Z2219⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6978,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z899,(R (R (R Z4798 u12 12) u76 76) u127 127),Z899,Z899⟩,⟨(R u1 Z1674 1),(R Z5453 u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u126 Z2394 126),Z6542,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3501,(R Z7111 u74 74),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z164,Z3775,Z7448,Z164⟩,⟨Z1129,(R (R (R Z4893 u12 12) u76 76) u127 127),Z1129,Z1129⟩,⟨(R Z1866 u68 68),Z5732,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u116 Z2700 116),(R Z6789 u68 68),(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R Z4046 u12 12) u76 76) u127 127),Z7636,(R u1 Z395 1)⟩,⟨Z1316,(R (R Z5101 u84 84) u127 127),Z1316,Z1316⟩,⟨Z2055,(R Z5992 u68 68),Z2055,Z2055⟩,⟨(R u121 Z2952 121),(R Z6887 u74 74),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4738 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1485,Z5292,Z1485,Z1485⟩,⟨Z2245,Z6304,Z2245,Z2245⟩,⟨Z3326,Z7030,Z3326,Z3326⟩⟩,⟨⟨Z935,(R (R Z4817 u12 12) u76 76),Z935,Z935⟩,⟨Z1723,(R Z5508 u127 127),Z1723,Z1723⟩,⟨(R u111 Z2487 111),Z6614,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3545,(R Z7148 u74 74),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3593,Z7241,(R u1 Z15 1)⟩,⟨Z981,(R (R Z4842 u12 12) u76 76),Z981,Z981⟩,⟨Z1761,Z5577,Z1761,Z1761⟩,⟨(R u121 Z2548 121),(R Z6719 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z289,Z3835,Z7515,Z289⟩,⟨(R u71 Z1175 71),Z4925,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1924,(R Z5785 u127 127),Z1924,Z1924⟩,⟨Z2766,(R Z6818 u68 68),Z2766,Z2766⟩⟩,⟨⟨(R Z515 u12 12),(R Z4176 u84 84),Z7713,(R Z515 u12 12)⟩,⟨Z1372,(R Z5138 u84 84),Z1372,Z1372⟩,⟨(R u121 Z2115 121),Z6074,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3029 57),Z6922,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R (R (R Z4763 u12 12) u76 76) u84 84),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨Z1581,(R Z5362 u127 127),Z1581,Z1581⟩,⟨Z2282,Z6412,Z2282,Z2282⟩,⟨Z3388,(R Z7072 u74 74),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3649,Z7298,(R u65 Z32 65)⟩,⟨Z1064,(R (R Z4861 u12 12) u76 76),Z1064,Z1064⟩,⟨Z1805,(R Z5649 u127 127),Z1805,Z1805⟩,⟨(R u116 Z2602 116),(R (R Z6739 u68 68) u74 74),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u7 Z317 7),Z3947,Z7572,(R u7 Z317 7)⟩,⟨Z1222,(R Z5001 u127 127),Z1222,Z1222⟩,⟨Z1962,(R Z5835 u120 120),Z1962,Z1962⟩,⟨Z2830,(R Z6840 u68 68),Z2830,Z2830⟩⟩,⟨⟨Z620,(R Z4510 u127 127),Z7772,Z620⟩,⟨Z1392,(R Z5183 u84 84),Z1392,Z1392⟩,⟨Z2183,Z6176,Z2183,Z2183⟩,⟨(R u116 Z3117 116),Z6955,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4783 u12 12) u76 76) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1638,Z5425,Z1638,Z1638⟩,⟨(R u111 Z2336 111),Z6480,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3446,(R Z7094 u74 74),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z3712,Z7379,(R (R Z87 u68 68) u74 74)⟩,⟨Z1108,(R (R Z4879 u12 12) u76 76),Z1108,Z1108⟩,⟨Z1836,Z5698,Z1836,Z1836⟩,⟨(R u116 Z2648 116),(R Z6759 u68 68),(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4012 u12 12) u76 76),Z7607,(R u7 Z343 7)⟩,⟨(R u121 Z1276 121),(R (R Z5070 u84 84) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u7 Z1993 7),(R (R Z5872 u120 120) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z2876 u103 103) u120 120) u127 127),(R Z6864 u68 68),(R (R (R Z2876 u103 103) u120 120) u127 127),(R (R (R Z2876 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z657,Z4686,Z657,Z657⟩,⟨Z1424,Z5235,Z1424,Z1424⟩,⟨Z2223,Z6248,Z2223,Z2223⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6991,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z910,(R (R Z4804 u12 12) u76 76),Z910,Z910⟩,⟨(R u65 Z1692 65),Z5479,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R u111 (R Z2450 u79 79) 111) u127 127),Z6552,(R (R u111 (R Z2450 u79 79) 111) u127 127),(R (R u111 (R Z2450 u79 79) 111) u127 127)⟩,⟨Z3512,(R Z7119 u74 74),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3782,Z7463,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z4897 u12 12) u76 76) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1879,Z5748,Z1879,Z1879⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6796 u68 68),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨(R u1 Z405 1),Z4092,Z7654,(R u1 Z405 1)⟩,⟨(R (R Z1340 u74 74) u94 94),(R Z5111 u84 84),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨Z2071,(R Z6004 u68 68),Z2071,Z2071⟩,⟨(R u121 Z2956 121),(R Z6891 u74 74),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4744 u12 12) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1496 u94 94),(R Z5306 u127 127),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2253,Z6324,Z2253,Z2253⟩,⟨Z3351,(R Z7040 u74 74),Z3351,Z3351⟩⟩,⟨⟨Z942,(R (R (R Z4823 u12 12) u76 76) u120 120),Z942,Z942⟩,⟨Z1729,Z5517,Z1729,Z1729⟩,⟨Z2495,Z6634,Z2495,Z2495⟩,⟨Z3550,(R Z7158 u74 74),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3611,Z7253,(R u65 Z19 65)⟩,⟨(R Z992 u52 52),(R (R (R Z4846 u12 12) u76 76) u120 120),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z1765,(R Z5583 u127 127),Z1765,Z1765⟩,⟨Z2560,(R Z6725 u68 68),Z2560,Z2560⟩⟩,⟨⟨Z295,Z3841,Z7524,Z295⟩,⟨Z1194,(R Z4963 u120 120),Z1194,Z1194⟩,⟨Z1937,(R Z5793 u120 120),Z1937,Z1937⟩,⟨Z2771,(R Z6823 u68 68),Z2771,Z2771⟩⟩,⟨⟨Z535,Z4248,Z7726,Z535⟩,⟨Z1377,(R (R Z5156 u84 84) u127 127),Z1377,Z1377⟩,⟨(R u121 Z2123 121),Z6100,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3033 57),Z6926,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1602 u79 79) u127 127),Z5382,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R Z2292 u76 76),Z6424,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3415,(R Z7076 u74 74),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3663,Z7303,(R u1 Z36 1)⟩,⟨Z1073,(R (R (R Z4865 u12 12) u76 76) u120 120),Z1073,Z1073⟩,⟨(R Z1816 u103 103),(R Z5660 u120 120),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2625,(R (R Z6743 u68 68) u74 74),Z2625,Z2625⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z3979 u12 12) u76 76) u84 84),Z7582,(R u71 Z325 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5047,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z1968,(R Z5842 u127 127),Z1968,Z1968⟩,⟨Z2837,(R Z6844 u68 68),Z2837,Z2837⟩⟩,⟨⟨Z631,Z4584,Z7798,Z631⟩,⟨Z1396,(R (R Z5189 u84 84) u127 127),Z1396,Z1396⟩,⟨(R Z2188 u74 74),Z6192,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6965,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z875,(R (R Z4789 u12 12) u76 76),Z875,Z875⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5430 u127 127),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u126 Z2380 126),Z6504,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3470,(R Z7098 u74 74),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3725,Z7407,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1115,(R (R Z4884 u12 12) u76 76),Z1115,Z1115⟩,⟨(R u116 Z1847 116),(R Z5704 u127 127),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2655,(R Z6769 u68 68),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4024 u12 12) u76 76),Z7613,(R u71 Z364 71)⟩,⟨Z1282,(R Z5075 u84 84),Z1282,Z1282⟩,⟨Z2035,(R Z5962 u68 68),Z2035,Z2035⟩,⟨(R u64 Z2898 64),(R Z6870 u68 68),(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨Z680,Z4716,Z680,Z680⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5257 u127 127),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u111 Z2228 111),Z6264,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3317,Z7002,Z3317,Z3317⟩⟩,⟨⟨(R Z914 u84 84),(R (R Z4808 u12 12) u76 76),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u65 Z1700 65),Z5488,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2454,Z6580,Z2454,Z2454⟩,⟨Z3521,(R Z7127 u74 74),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3787,Z7470,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z4901 u12 12) u76 76) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1893,Z5754,Z1893,Z1893⟩,⟨Z2735,(R Z6801 u68 68),Z2735,Z2735⟩⟩,⟨⟨(R u65 Z430 65),(R Z4124 u84 84),Z7669,(R u65 Z430 65)⟩,⟨Z1349,(R Z5118 u84 84),Z1349,Z1349⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z6016 u68 68),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u121 Z2960 121),(R Z6895 u74 74),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z774,(R (R (R Z4748 u12 12) u76 76) u120 120),Z774,Z774⟩,⟨Z1553,(R Z5310 u120 120),Z1553,Z1553⟩,⟨(R Z2264 u12 12),Z6352,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3357,(R Z7056 u74 74),Z3357,Z3357⟩⟩,⟨⟨Z961,(R (R Z4829 u12 12) u76 76),Z961,Z961⟩,⟨Z1741,Z5524,Z1741,Z1741⟩,⟨(R u57 Z2509 57),Z6652,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3568,Z7189,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,Z7272,(R u65 Z23 65)⟩,⟨Z1044,(R (R Z4850 u12 12) u76 76),Z1044,Z1044⟩,⟨Z1773,(R Z5595 u120 120),Z1773,Z1773⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z6731 u68 68) u74 74),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z304 7),Z3861,Z7542,(R u7 Z304 7)⟩,⟨Z1199,(R Z4978 u127 127),Z1199,Z1199⟩,⟨Z1953,Z5800,Z1953,Z1953⟩,⟨(R u126 Z2815 126),(R Z6829 u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z4316,Z7744,(R (R Z544 u76 76) u79 79)⟩,⟨Z1384,(R Z5167 u84 84),Z1384,Z1384⟩,⟨Z2136,(R Z6124 u74 74),Z2136,Z2136⟩,⟨(R u121 Z3048 121),Z6934,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4772 u12 12) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1606,(R Z5402 u127 127),Z1606,Z1606⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z6448,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3424,(R Z7083 u74 74),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3675,Z7322,(R u1 Z40 1)⟩,⟨Z1077,(R (R Z4869 u12 12) u76 76),Z1077,Z1077⟩,⟨Z1820,Z5673,Z1820,Z1820⟩,⟨(R Z2637 u52 52),(R Z6749 u68 68),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z3990 u12 12) u76 76),Z7589,(R u7 Z335 7)⟩,⟨(R u57 Z1242 57),(R Z5059 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1973,(R (R Z5851 u120 120) u127 127),Z1973,Z1973⟩,⟨Z2849,(R Z6851 u68 68),Z2849,Z2849⟩⟩,⟨⟨(R Z646 u79 79),Z4632,Z7826,(R Z646 u79 79)⟩,⟨Z1405,Z5201,Z1405,Z1405⟩,⟨Z2209,Z6208,Z2209,Z2209⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6973,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨Z885,(R (R Z4794 u12 12) u76 76),Z885,Z885⟩,⟨Z1659,Z5441,Z1659,Z1659⟩,⟨(R u126 Z2388 126),Z6520,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3488,(R Z7102 u74 74),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3737,Z7419,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1124 u94 94),(R (R (R Z4888 u12 12) u76 76) u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1855,Z5712,Z1855,Z1855⟩,⟨Z2659,(R Z6775 u68 68),Z2659,Z2659⟩⟩,⟨⟨(R Z386 u68 68),(R (R (R Z4038 u12 12) u76 76) u120 120),Z7623,(R Z386 u68 68)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5088 u84 84),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2044,(R Z5976 u68 68),Z2044,Z2044⟩,⟨(R u57 Z2947 57),(R Z6880 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R (R (R Z4733 u12 12) u76 76) u84 84),(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5279,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2239,Z6276,Z2239,Z2239⟩,⟨Z3321,Z7017,Z3321,Z3321⟩⟩,⟨⟨Z919,(R (R (R Z4812 u12 12) u76 76) u127 127),Z919,Z919⟩,⟨Z1706,(R Z5500 u120 120),Z1706,Z1706⟩,⟨(R u111 Z2481 111),Z6602,(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3527,(R Z7136 u74 74),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z247,Z3806,Z7491,Z247⟩,⟨(R u71 Z1161 71),(R Z4905 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1902,(R Z5771 u120 120),Z1902,Z1902⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6807 u68 68),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4144 u84 84),Z7691,(R Z461 u12 12)⟩,⟨Z1359,(R Z5127 u84 84),Z1359,Z1359⟩,⟨(R u57 Z2086 57),Z6036,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2964 121),Z6901,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z783 u12 12),(R (R (R Z4752 u12 12) u76 76) u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1558,Z5321,Z1558,Z1558⟩,⟨Z2269,Z6372,Z2269,Z2269⟩,⟨Z3375,(R Z7060 u74 74),Z3375,Z3375⟩⟩,⟨⟨(R Z968 u84 84),(R (R Z4833 u12 12) u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1749,(R Z5531 u127 127),Z1749,Z1749⟩,⟨(R u57 Z2522 57),Z6688,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3574,Z7208,Z3574,Z3574⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43806 ok43806)
