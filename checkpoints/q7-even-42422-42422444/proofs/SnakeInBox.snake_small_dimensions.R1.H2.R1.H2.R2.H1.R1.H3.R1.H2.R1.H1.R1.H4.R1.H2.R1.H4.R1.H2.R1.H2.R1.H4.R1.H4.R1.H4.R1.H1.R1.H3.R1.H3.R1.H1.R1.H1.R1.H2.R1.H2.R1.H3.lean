import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s38780 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359031) (lf 828752495148089380) (lf 90117)) (node (lf 88255274378863047984037892) (lf 116553870213160) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 117111478853827) (lf 1080980466318344256) (lf 117111478853827) (lf 117111478853827)) (node (lf 135805324288167) (lf 1130534358689366042) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1269899) (lf 3375461) (lf 8560145030894435418160) (lf 1269899)) (node (lf 1351104630041640972) (lf 7896044227642150830124) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 129206509461699) (lf 963882478899740748) (lf 129206509461699) (lf 129206509461699)) (node (lf 15906480301) (lf 134702925807678) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013756563) (lf 102263910039610) (lf 12013756563) (lf 12013756563)) (node (lf 1387139475112869908) (lf 918833288486420532) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 9003002017000365523092) (lf 1080987063925211232) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523817079) (lf 7453367386077380771848) (lf 8523817079) (lf 8523817079))) (node (node (lf 120409073901723) (lf 85769960554524) (lf 120409073901723) (lf 120409073901723)) (node (lf 1414164371814629418) (lf 1080963974181027894) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 12913288357382577635358) (lf 1103489670241091596) (lf 12913288357382577635358) (lf 12913288357382577635358)) (node (lf 3326217) (lf 693635712381304852) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1204359) (lf 3522881) (lf 7231979450987862016036) (lf 1204359)) (node (lf 56628540153895) (lf 109959619084328) (lf 56628540153895) (lf 56628540153895)) (node (lf 7822338331541218279556) (lf 123153758814272) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66527500755017) (lf 1103512761596231716) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7527046280383705464964) (lf 3457387) (lf 909828285704781880) (lf 7527046280383705464964)) (node (lf 4228259887) (lf 8043681230626878980140) (lf 4228259887) (lf 4228259887)) (node (lf 130305886871749) (lf 981901275053113428) (lf 130305886871749) (lf 130305886871749)) (node (lf 131407411994831) (lf 134705744511064) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 12147925125) (lf 8456241163) (lf 12147925125) (lf 12147925125)) (node (lf 31339772796967) (lf 1053941277307781172) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106603593) (lf 128651317149802) (lf 48934106603593) (lf 48934106603593)) (node (lf 8120901689) (lf 8559955859918876213260) (lf 8120901689) (lf 8120901689))) (node (node (lf 14832345243) (lf 1026906485001322524) (lf 14832345243) (lf 14832345243)) (node (lf 851282596235411612) (lf 918836586618650682) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 794713) (lf 1130494775867523092) (lf 794713) (lf 794713)) (node (lf 3162391) (lf 6493992586751244533782) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630618117) (lf 3342667) (lf 828753596807315494) (lf 4630618117)) (node (lf 22542605918217) (lf 117655797940264) (lf 22542605918217) (lf 22542605918217)) (node (lf 729161) (lf 8265096218100487585864) (lf 729161) (lf 729161)) (node (lf 132506789404901) (lf 134701985955882) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1302663) (lf 3449251) (lf 1071967769371279434) (lf 1302663)) (node (lf 35737416605737) (lf 8855473077860397006892) (lf 35737416605737) (lf 35737416605737)) (node (lf 1513262256455483408) (lf 981902374967394390) (lf 1513262256455483408) (lf 1513262256455483408)) (node (lf 132507057856689) (lf 675614716802023432) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12282224791) (lf 126452293746699) (lf 12282224791) (lf 12282224791)) (node (lf 135802102669479) (lf 918834384642506806) (lf 135802102669479) (lf 135802102669479)) (node (lf 1558295504352788506) (lf 1130500272620437512) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 8523735135) (lf 747674506776330252) (lf 8523735135) (lf 8523735135))) (node (node (lf 1564831) (lf 900818886352863272) (lf 1564831) (lf 1564831)) (node (lf 105015911309487) (lf 8634112156672061128762) (lf 105015911309487) (lf 105015911309487)) (node (lf 1876069) (lf 1103472078725873686) (lf 1876069) (lf 1876069)) (node (lf 3195173) (lf 828744800714293270) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1368199) (lf 3539285) (lf 101160975794218) (lf 1368199)) (node (lf 57727649128457) (lf 131949449314344) (lf 57727649128457) (lf 57727649128457)) (node (lf 127556839309448) (lf 8486529204579442917448) (lf 127556839309448) (lf 127556839309448)) (node (lf 130307900334283) (lf 1103503966308384816) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 11879456909) (lf 9328656424) (lf 11879456909) (lf 11879456909)) (node (lf 3691421747) (lf 8633913994989921583156) (lf 3691421747) (lf 3691421747)) (node (lf 14430134467) (lf 1008926171352268890) (lf 14430134467) (lf 14430134467)) (node (lf 2007251) (lf 792708304429465608) (lf 2007251) (lf 2007251))) (node (node (lf 1269787) (lf 810733702887145500) (lf 1269787) (lf 1269787)) (node (lf 66524279136309) (lf 954863184614424630) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101305037) (lf 1130534357481406472) (lf 15101305037) (lf 15101305037)) (node (lf 3219847) (lf 8781442889593360089100) (lf 3219847) (lf 3219847))) (node (node (lf 1335331) (lf 981884780365135912) (lf 1335331) (lf 1335331)) (node (lf 13624713411) (lf 1035937872303685696) (lf 13624713411) (lf 13624713411)) (node (lf 9003056068993060733092) (lf 1130534358420930582) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3326251) (lf 747682206444732442) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 155659) (lf 3211577) (lf 1044925280483098660) (lf 155659)) (node (lf 125906229436579) (lf 125351036977192) (lf 125906229436579) (lf 125906229436579)) (node (lf 125908377182403) (lf 1026938369496236096) (lf 125908377182403) (lf 125908377182403)) (node (lf 9076870068535266394278) (lf 1103478676735262756) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 80999653353768227677749252) (lf 3506533) (lf 8781560002974881234992) (lf 80999653353768227677749252)) (node (lf 130304007577765) (lf 900814488306450476) (lf 130304007577765) (lf 130304007577765)) (node (lf 8043708269824413548682) (lf 1008918475173527628) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 69826572574823) (lf 1130534361105285182) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 46731190509573) (lf 102263910498362) (lf 46731190509573) (lf 46731190509573)) (node (lf 101716973740197) (lf 954862085505450036) (lf 101716973740197) (lf 101716973740197)) (node (lf 52232775720983) (lf 1035953267077333092) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523800679) (lf 5534689831825006821388) (lf 8523800679) (lf 8523800679))) (node (node (lf 8043618172539944263818) (lf 900805695434719260) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 103916399648923) (lf 963872580610555962) (lf 103916399648923) (lf 103916399648923)) (node (lf 123710025162959) (lf 137998105247756) (lf 123710025162959) (lf 123710025162959)) (node (lf 3326221) (lf 6789149498030877360148) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335435) (lf 3227973) (lf 8191237164420267802660) (lf 1335435)) (node (lf 10847144912193109426215) (lf 112158642372648) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 8412670172896167501956) (lf 125352782102592) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 62129454227529) (lf 1103478676869480486) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 253969) (lf 3285391) (lf 8560289150480558047288) (lf 253969)) (node (lf 7449468971) (lf 7896161321232462676012) (lf 7449468971) (lf 7449468971)) (node (lf 121509793800333) (lf 1008922873220038740) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080995317913600174) (lf 1130534363252768862) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 117110136348821) (lf 981896878281670732) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638307680295) (lf 7379535399074901999670) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526426882121) (lf 1130484879457419272) (lf 66526426882121) (lf 66526426882121)) (node (lf 2056411) (lf 8559964867118130970636) (lf 2056411) (lf 2056411))) (node (node (lf 12684861581) (lf 85770363666460) (lf 12684861581) (lf 12684861581)) (node (lf 69823350956091) (lf 8043744288718243676218) (lf 69823350956091) (lf 69823350956091)) (node (lf 6913040483) (lf 1130500273425743892) (lf 6913040483) (lf 6913040483)) (node (lf 3293463) (lf 6494001593950499291158) (lf 3293463) (lf 3293463)))) (node (node (node (lf 9463472261) (lf 3457357) (lf 7453340380972290916390) (lf 9463472261)) (node (lf 57727649128487) (lf 119855223881768) (lf 57727649128487) (lf 57727649128487)) (node (lf 5973286921) (lf 954873080621727816) (lf 5973286921) (lf 5973286921)) (node (lf 1080992019110461640) (lf 138001460477994) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1695903) (lf 3187075) (lf 1695903) (lf 1695903)) (node (lf 91880723694654925561987088) (lf 1053936879261270060) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1728595) (lf 1008923972329013334) (lf 1728595) (lf 1728595)) (node (lf 132507124957360) (lf 6789140484234552836104) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 7896026205551422750854) (lf 8456699915) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135802505322663) (lf 1008906378532094006) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610245066955) (lf 1130507969201946632) (lf 122610245066955) (lf 122610245066955)) (node (lf 1040505) (lf 7453232280287582666764) (lf 1040505) (lf 1040505))) (node (node (lf 14966579355) (lf 981883680853491752) (lf 14966579355) (lf 14966579355)) (node (lf 105015844192414) (lf 8855491099955487916090) (lf 105015844192414) (lf 105015844192414)) (node (lf 1603338648727339044) (lf 137998775959574) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3211559) (lf 8191210135125922136086) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9740205152083120300036) (lf 3342681) (lf 107758045659178) (lf 9740205152083120300036)) (node (lf 58827831877675) (lf 810742495222071340) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829979623499) (lf 8855473093253559795784) (lf 58829979623499) (lf 58829979623499)) (node (lf 1126030764565946570) (lf 1103486374658949176) (lf 1126030764565946570) (lf 1126030764565946570))) (node (node (lf 1204243) (lf 126452897726504) (lf 1204243) (lf 1204243)) (node (lf 12550840499) (lf 963869282075672628) (lf 12550840499) (lf 12550840499)) (node (lf 8043744303020015894674) (lf 1035947769116541018) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023635) (lf 7231916385199915925512) (lf 2023635) (lf 2023635))) (node (node (lf 50031738740763) (lf 819740902141902876) (lf 50031738740763) (lf 50031738740763)) (node (lf 35737953542185) (lf 963870384271835190) (lf 35737953542185) (lf 35737953542185)) (node (lf 14832738461) (lf 1130485979237498892) (lf 14832738461) (lf 14832738461)) (node (lf 3285391) (lf 828739303156154380) (lf 3285391) (lf 3285391))) (node (node (lf 11208532131) (lf 100063611633704) (lf 11208532131) (lf 11208532131)) (node (lf 15235375299) (lf 963882476215304256) (lf 15235375299) (lf 15235375299)) (node (lf 7449944167) (lf 137999044395034) (lf 7449944167) (lf 7449944167)) (node (lf 3522861) (lf 8560081968405024210970) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 548883) (lf 3473723) (lf 8560081973902582349860) (lf 548883)) (node (lf 125906229436549) (lf 8053588008) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377215173) (lf 117656200593472) (lf 125908377215173) (lf 125908377215173)) (node (lf 1108016365720846502) (lf 1103489671851704356) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 95117487743109) (lf 3424615) (lf 8781650074967428808752) (lf 95117487743109)) (node (lf 1062952877965025444) (lf 1008900880973955116) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 8634058124478159274122) (lf 1053954471447314508) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13503521126143666995246) (lf 1103509465208782916) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10182981059645083369476) (lf 116557561364544) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 101716973625493) (lf 963869284760207412) (lf 101716973625493) (lf 101716973625493)) (node (lf 6376054807) (lf 1080989263351119972) (lf 6376054807) (lf 6376054807)) (node (lf 7986798647) (lf 666609713483513868) (lf 7986798647) (lf 7986798647))) (node (node (lf 15944730714125) (lf 954848890963263516) (lf 15944730714125) (lf 15944730714125)) (node (lf 1126003273486450842) (lf 1053944574500143162) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 8265145767599913156766) (lf 1103512759985618956) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3260687) (lf 7453313349478921994260) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597603) (lf 3227975) (lf 6789194543922755797030) (lf 1597603)) (node (lf 127005875364007) (lf 1035944469373550632) (lf 127005875364007) (lf 127005875364007)) (node (lf 179227241021506) (lf 1080992560946430016) (lf 179227241021506) (lf 179227241021506)) (node (lf 57731139051561) (lf 1103486373450989606) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1187979) (lf 3359091) (lf 8560172060188781084734) (lf 1187979)) (node (lf 11879702695) (lf 8486466138791496826924) (lf 11879702695) (lf 11879702695)) (node (lf 1062970472097464460) (lf 8855491114249139077204) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7584211049) (lf 630578717441228808) (lf 7584211049) (lf 7584211049))) (node (node (lf 1252030385236402194) (lf 1008922874092453972) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 93696104730989123407855654) (lf 8043618185729653817398) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526963769417) (lf 1130488177992351752) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056381) (lf 693631314334793740) (lf 2056381) (lf 2056381))) (node (node (lf 2080595991) (lf 963864884028997672) (lf 2080595991) (lf 2080595991)) (node (lf 69823216705591) (lf 8412697184591615311930) (lf 69823216705591) (lf 69823216705591)) (node (lf 15772459235) (lf 1103489670777962516) (lf 15772459235) (lf 15772459235)) (node (lf 3244315) (lf 1044917583901704214) (lf 3244315) (lf 3244315)))) (node (node (node (lf 10000375941) (lf 3211601) (lf 909818390100131878) (lf 10000375941)) (node (lf 31339370061861) (lf 1080989262411497512) (lf 31339370061861) (lf 31339370061861)) (node (lf 4899512329) (lf 8634040106774604464200) (lf 4899512329) (lf 4899512329)) (node (lf 131957033566408) (lf 16845045802) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 1140957193) (lf 85770966990876) (lf 1140957193) (lf 1140957193)) (node (lf 132503030833297) (lf 6863008549512073887796) (lf 132503030833297) (lf 132503030833297)) (node (lf 6107619411) (lf 1035945570093285462) (lf 6107619411) (lf 6107619411)) (node (lf 974899) (lf 747672307753074696) (lf 974899) (lf 974899))) (node (node (lf 1237129) (lf 900805692213231644) (lf 1237129) (lf 1237129)) (node (lf 9076653869361651925158) (lf 1080963973643763766) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029675162) (lf 1130514566271811592) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 991345) (lf 882782497342308364) (lf 991345) (lf 991345))) (node (node (lf 1302685) (lf 1053941275965161512) (lf 1302685) (lf 1302685)) (node (lf 35738356228145) (lf 1080966173606936634) (lf 35738356228145) (lf 35738356228145)) (node (lf 128108474425541) (lf 1130507970141470742) (lf 128108474425541) (lf 128108474425541)) (node (lf 3326247) (lf 8560199059796312801302) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13490069641) (lf 3473755) (lf 130849266401322) (lf 13490069641)) (node (lf 90068884532267570048622602) (lf 6863008545114027376684) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12175328519691929477130) (lf 1053952272021405768) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 15906726117) (lf 134702523154488) (lf 15906726117) (lf 15906726117))) (node (node (lf 5570224147) (lf 94567329153068) (lf 5570224147) (lf 5570224147)) (node (lf 12282388643) (lf 1035926877187342388) (lf 12282388643) (lf 12282388643)) (node (lf 1531272257522515988) (lf 1053962168028708954) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2056371) (lf 8781442887394336833544) (lf 2056371) (lf 2056371))) (node (node (lf 85232590957989897477251082) (lf 837755301054070812) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 11511308765289750364200) (lf 1008906380545622070) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 69825498701911) (lf 1103473177566429196) (lf 69825498701911) (lf 69825498701911)) (node (lf 3514795) (lf 855760900920426508) (lf 3514795) (lf 3514795))) (node (node (lf 15235080355) (lf 981886979388424232) (lf 15235080355) (lf 15235080355)) (node (lf 46734412161093) (lf 1053954470104891456) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986864231) (lf 1130507970409906202) (lf 7986864231) (lf 7986864231)) (node (lf 3309873) (lf 855768597501820954) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1204357) (lf 3277119) (lf 828752497295687716) (lf 1204357)) (node (lf 1026919682161262724) (lf 1026930672914726952) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 117111747289221) (lf 119855223881792) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731273498697) (lf 134701180977188) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 112711552868493) (lf 3309929) (lf 8560145035292481929272) (lf 112711552868493)) (node (lf 8707709976289488437388) (lf 94566053576748) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 42336231399437) (lf 8634040113371674230868) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192090831) (lf 1130531063375659082) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 99516339626131) (lf 9060679744) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002839869819446395028) (lf 1026919679140855860) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135254360342678) (lf 1080990362460094566) (lf 135254360342678) (lf 135254360342678)) (node (lf 16577650871) (lf 7231790286609372577804) (lf 16577650871) (lf 16577650871))) (node (node (lf 156132597465100) (lf 963856090620674076) (lf 156132597465100) (lf 156132597465100)) (node (lf 12685107357) (lf 8043681238323460374586) (lf 12685107357) (lf 12685107357)) (node (lf 1004422578034032798) (lf 1103466581033435156) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3195157) (lf 8560145015501272629268) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1409359877) (lf 3162443) (lf 8781442903887011250214) (lf 1409359877)) (node (lf 1035927981531652230) (lf 1008923970718318632) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 598085) (lf 131949851967552) (lf 598085) (lf 598085)) (node (lf 66527500509225) (lf 137999850078246) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1695889) (lf 3506547) (lf 1044939574134636606) (lf 1695889)) (node (lf 16040452263) (lf 1008900882584829996) (lf 16040452263) (lf 16040452263)) (node (lf 16040714443) (lf 116556689244244) (lf 16040714443) (lf 16040714443)) (node (lf 7584161841) (lf 7010429355525432049672) (lf 7584161841) (lf 7584161841))) (node (node (lf 10256777044239291965458) (lf 119856096591962) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 101717107957927) (lf 8633913996089433210934) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232909905947) (lf 1130494775062216712) (lf 52232909905947) (lf 52232909905947)) (node (lf 1941725) (lf 7010501415318493364236) (lf 1941725) (lf 1941725))) (node (node (lf 6375596055) (lf 94566053412904) (lf 6375596055) (lf 6375596055)) (node (lf 96111964126363120197550110) (lf 981886981401952314) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15504007363) (lf 1103509461987557396) (lf 15504007363) (lf 15504007363)) (node (lf 3391773) (lf 8191147084731138834454) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221666949) (lf 3391829) (lf 855780690384781354) (lf 13221666949)) (node (lf 57728185999397) (lf 126451891093544) (lf 57728185999397) (lf 57728185999397)) (node (lf 7047028745) (lf 981894677983346760) (lf 7047028745) (lf 7047028745)) (node (lf 1630363545429098570) (lf 1130504673351368752) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 139273) (lf 85771236130844) (lf 139273) (lf 139273)) (node (lf 1080961229026328720) (lf 8412535051706494795828) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14698586323) (lf 1053959969005453398) (lf 14698586323) (lf 14698586323)) (node (lf 1666396739890462770) (lf 7453232278088559411208) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1515669) (lf 7895981168451274506268) (lf 1515669) (lf 1515669)) (node (lf 9076653868811560468630) (lf 900819989488533558) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853205) (lf 1130525561388253192) (lf 14832853205) (lf 14832853205)) (node (lf 794689) (lf 7010555458514021908492) (lf 794689) (lf 794689))) (node (node (lf 1843357) (lf 100059853537320) (lf 1843357) (lf 1843357)) (node (lf 565315) (lf 963880277192015936) (lf 565315) (lf 565315)) (node (lf 128108474179749) (lf 134700241453078) (lf 128108474179749) (lf 128108474179749)) (node (lf 3195179) (lf 8560289131788860375062) (lf 3195179) (lf 3195179)))) (node (node (node (lf 221195) (lf 3277151) (lf 8560118009296671146032) (lf 221195)) (node (lf 26941055131661) (lf 819749698637578284) (lf 26941055131661) (lf 26941055131661)) (node (lf 129206509478091) (lf 109959619477576) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175177933) (lf 1103512762938409016) (lf 16175177933) (lf 16175177933))) (node (node (lf 14161191059) (lf 98965375664180) (lf 14161191059) (lf 14161191059)) (node (lf 6863008549520194945170) (lf 98964502741044) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 121510330671253) (lf 8486529217773582450784) (lf 121510330671253) (lf 121510330671253)) (node (lf 9224480056518695862450) (lf 828737104132898824) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 120407060603027) (lf 1008892084880932892) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638576115755) (lf 1035927977907241014) (lf 34638576115755) (lf 34638576115755)) (node (lf 12913288357932669026390) (lf 1103478675124649996) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 3211529) (lf 8781695091172493295628) (lf 3211529) (lf 3211529))) (node (node (lf 55528357437477) (lf 102262634922024) (lf 55528357437477) (lf 55528357437477)) (node (lf 55531042021381) (lf 981901273039798336) (lf 55531042021381) (lf 55531042021381)) (node (lf 131407277777123) (lf 134700509888538) (lf 131407277777123) (lf 131407277777123)) (node (lf 3424565) (lf 6789149506826970382372) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 155653) (lf 3408183) (lf 855774093314965540) (lf 155653)) (node (lf 88255274414891845003001860) (lf 117653516058664) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125907571876035) (lf 116556286296128) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407143526567) (lf 1103473179177041956) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1663115) (lf 3391845) (lf 8781505959779352690736) (lf 1663115)) (node (lf 1351106279510409228) (lf 8043618180232095678508) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 129207314800843) (lf 981896877006602316) (lf 129207314800843) (lf 129207314800843)) (node (lf 1957999) (lf 138001460691006) (lf 1957999) (lf 1957999))) (node (node (lf 14161240211) (lf 918836587893719098) (lf 14161240211) (lf 14161240211)) (node (lf 11363446580124630417428) (lf 7896161325630509187124) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1098999269653250196) (lf 123153759010912) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8121147495) (lf 882780299661443080) (lf 8121147495) (lf 8121147495))) (node (node (lf 120409073868947) (lf 85770363207708) (lf 120409073868947) (lf 120409073868947)) (node (lf 1414164371814629402) (lf 100064014827574) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123710025195735) (lf 1130511268005314572) (lf 123710025195735) (lf 123710025195735)) (node (lf 3178765) (lf 8559982885914686996500) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335431) (lf 3547567) (lf 855774095059959844) (lf 1335431)) (node (lf 10846928735012546469922) (lf 954875276826345512) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 8412634141899923931268) (lf 1035953265466703936) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500754985) (lf 1130534359360454692) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 7527046286980976582794) (lf 3539307) (lf 8560199078488010473528) (lf 7527046286980976582794)) (node (lf 7449485359) (lf 900814491527741484) (lf 7449485359) (lf 7449485359)) (node (lf 112713566560397) (lf 8412724220483030745172) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407411994799) (lf 138004279394392) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14295408773) (lf 9329164352) (lf 14295408773) (lf 14295408773)) (node (lf 34638441930791) (lf 1080962874669400116) (lf 34638441930791) (lf 34638441930791)) (node (lf 66526426882133) (lf 131949852033136) (lf 66526426882133) (lf 66526426882133)) (node (lf 66527500640313) (lf 8781316788803793485836) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 86322065875085) (lf 1035913684256079900) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564735) (lf 918836587021303866) (lf 1564735) (lf 1564735)) (node (lf 15101321437) (lf 134700106858516) (lf 15101321437) (lf 15101321437)) (node (lf 3211543) (lf 6789140491931134230550) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2483200005) (lf 3375437) (lf 8191183122324250886182) (lf 2483200005)) (node (lf 57727112241189) (lf 117656200593448) (lf 57727112241189) (lf 57727112241189)) (node (lf 860233) (lf 8412670170690432434248) (lf 860233) (lf 860233)) (node (lf 128108608659657) (lf 138000520839210) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1433735) (lf 3473785) (lf 1044957166320730200) (lf 1433735)) (node (lf 62125695672361) (lf 1035922480349102124) (lf 62125695672361) (lf 62125695672361)) (node (lf 1513271052548505616) (lf 8412724221582542372950) (lf 1513271052548505616) (lf 1513271052548505616)) (node (lf 132507124990184) (lf 7010456377123196321800) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 14429708439) (lf 128652189565034) (lf 14429708439) (lf 14429708439)) (node (lf 105015642841255) (lf 954863182198341686) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610379350219) (lf 1103483072902791176) (lf 122610379350219) (lf 122610379350219)) (node (lf 8523735103) (lf 6789149493632830849036) (lf 8523735103) (lf 8523735103))) (node (node (lf 1826975) (lf 918833285130780712) (lf 1826975) (lf 1826975)) (node (lf 105015911309471) (lf 8855473085556978401338) (lf 105015911309471) (lf 105015911309471)) (node (lf 57731139264581) (lf 1130493676490096662) (lf 57731139264581) (lf 57731139264581)) (node (lf 3260709) (lf 8560117995003019984918) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1122313) (lf 3178841) (lf 882809985133166634) (lf 1122313)) (node (lf 57728185999369) (lf 131949851967528) (lf 57728185999369) (lf 57728185999369)) (node (lf 15570903176) (lf 8855464086054305038408) (lf 15570903176) (lf 15570903176)) (node (lf 131407411962059) (lf 1130525564072607792) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1187977) (lf 116557292929064) (lf 1187977) (lf 1187977)) (node (lf 3959857203) (lf 900818886352961588) (lf 3959857203) (lf 3959857203)) (node (lf 14430134419) (lf 1026940569861783642) (lf 14430134419) (lf 14430134419)) (node (lf 2007219) (lf 828737101985300488) (lf 2007219) (lf 2007219))) (node (node (lf 32437673631771) (lf 810733703289798684) (lf 32437673631771) (lf 32437673631771)) (node (lf 35737953558569) (lf 954863185017077814) (lf 35737953558569) (lf 35737953558569)) (node (lf 15101304989) (lf 1103463281961631756) (lf 15101304989) (lf 15101304989)) (node (lf 3227907) (lf 7010591487311040937996) (lf 3227907) (lf 3227907))) (node (node (lf 2617548835) (lf 1008906378532012072) (lf 2617548835) (lf 2617548835)) (node (lf 14161584323) (lf 1080973869248479296) (lf 14161584323) (lf 14161584323)) (node (lf 9003074083391570215076) (lf 1103472078994309146) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375405) (lf 855768595756826650) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 286731) (lf 3359035) (lf 6789194542823244169252) (lf 286731)) (node (lf 99517413499013) (lf 126450682822696) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111747322053) (lf 1035945568885194816) (lf 117111747322053) (lf 117111747322053)) (node (lf 1071984270166999206) (lf 1103483074781839396) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 81000833945388945089052676) (lf 3539301) (lf 999895880608448560) (lf 81000833945388945089052676)) (node (lf 103915728511117) (lf 918828887084367916) (lf 103915728511117) (lf 103915728511117)) (node (lf 8634004080183119200394) (lf 1026932873280389196) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826572574767) (lf 1103492972534120516) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 46732801187861) (lf 102263642112058) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973740181) (lf 8265105214304626065460) (lf 101716973740181) (lf 101716973740181)) (node (lf 5973401623) (lf 1053967665184194660) (lf 5973401623) (lf 5973401623)) (node (lf 8523800663) (lf 5682263784414951669772) (lf 8523800663) (lf 8523800663))) (node (node (lf 8043618171440365453450) (lf 918820093944234012) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1126004373065261234) (lf 981886979388473402) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 123710025162911) (lf 1103503963892465676) (lf 123710025162911) (lf 123710025162911)) (node (lf 3162383) (lf 1044916484390076436) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597579) (lf 3342661) (lf 792724797103882278) (lf 1597579)) (node (lf 10847144912193109418018) (lf 963886874261880872) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 6912925769) (lf 1053968763756265536) (lf 6912925769) (lf 6912925769)) (node (lf 62129454227497) (lf 1130500274633703462) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 385041) (lf 3309935) (lf 8781650079365475319864) (lf 385041)) (node (lf 4228243495) (lf 954857687056285740) (lf 4228243495) (lf 4228243495)) (node (lf 1062970472097464516) (lf 8486529211176512684116) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1080995317645164718) (lf 1130534363923857512) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 117110136283269) (lf 112159515148364) (lf 117110136283269) (lf 117110136283269)) (node (lf 30239992635415) (lf 7527109351664846848054) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287332425) (lf 1103464381204840456) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056379) (lf 8781325796003048243212) (lf 2056379) (lf 2056379))) (node (node (lf 14832345229) (lf 819749693805658152) (lf 14832345229) (lf 14832345229)) (node (lf 69823350956087) (lf 963872582892437562) (lf 69823350956087) (lf 69823350956087)) (node (lf 7181475939) (lf 1103483073708097556) (lf 7181475939) (lf 7181475939)) (node (lf 3326231) (lf 6789149499130388987926) (lf 3326231) (lf 3326231)))) (node (node (node (lf 10000343173) (lf 3490125) (lf 855775194571587622) (lf 10000343173)) (node (lf 31338833174537) (lf 1035951066443415592) (lf 31338833174537) (lf 31338833174537)) (node (lf 7047028745) (lf 8043744296414825070664) (lf 7047028745) (lf 7047028745)) (node (lf 131957033582820) (lf 138001863180330) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 1695919) (lf 3219847) (lf 1695919) (lf 1695919)) (node (lf 91882494582086001678942224) (lf 1080958476622889004) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 5839167571) (lf 8486529212276024311894) (lf 5839167571) (lf 5839167571)) (node (lf 132506990739632) (lf 738665111585325064) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 1237141) (lf 9329164408) (lf 1237141) (lf 1237141)) (node (lf 135802505322647) (lf 1026920777310011446) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245066907) (lf 1103489669972656136) (lf 122610245066907) (lf 122610245066907)) (node (lf 1040497) (lf 747674509863337996) (lf 1040497) (lf 1040497))) (node (node (lf 12819095703) (lf 1008905279020367912) (lf 12819095703) (lf 12819095703)) (node (lf 105015844126878) (lf 1053944575440011322) (lf 105015844126878) (lf 105015844126878)) (node (lf 13134550210374361710628) (lf 1130500273559961622) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3227943) (lf 8560145016600784257046) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1188989886728839172) (lf 3359067) (lf 111056580591658) (lf 1188989886728839172)) (node (lf 58827831894059) (lf 7896017206044386557996) (lf 58827831894059) (lf 58827831894059)) (node (lf 58829979607107) (lf 1035937873511891016) (lf 58829979607107) (lf 58829979607107)) (node (lf 1126029664987136202) (lf 1130507972423172152) (lf 1126029664987136202) (lf 1126029664987136202))) (node (node (lf 1543675923) (lf 9329115176) (lf 1543675923) (lf 1543675923)) (node (lf 12148170915) (lf 981883680853590068) (lf 12148170915) (lf 12148170915)) (node (lf 1744981) (lf 1035947769519194202) (lf 1744981) (lf 1744981)) (node (lf 2023603) (lf 7453277314084833198088) (lf 2023603) (lf 2023603))) (node (node (lf 50031738707987) (lf 819740902544556060) (lf 50031738707987) (lf 50031738707987)) (node (lf 66524816023605) (lf 981884782378696758) (lf 66524816023605) (lf 66524816023605)) (node (lf 1826911) (lf 1130488178260787212) (lf 1826911) (lf 1826911)) (node (lf 3318163) (lf 8191183108030599725068) (lf 3318163) (lf 3318163))) (node (node (lf 12013838499) (lf 100064014286888) (lf 12013838499) (lf 12013838499)) (node (lf 1017928978064244931) (lf 1008918473160097856) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 7047274535) (lf 1130500273828397082) (lf 7047274535) (lf 7047274535)) (node (lf 3178801) (lf 7010591495007622332442) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 548899) (lf 3506491) (lf 7010591500505180471332) (lf 548899)) (node (lf 810742502000967812) (lf 8456241192) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 117111478853765) (lf 1035947767908483136) (lf 117111478853765) (lf 117111478853765)) (node (lf 1908841) (lf 1130511269615927332) (lf 1908841) (lf 1908841))) (node (node (lf 112709673787525) (lf 3457383) (lf 8781695110963702595632) (lf 112709673787525)) (node (lf 1062946280693858444) (lf 1026915279751872556) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1679437) (lf 112158642733132) (lf 1679437) (lf 1679437)) (node (lf 13503584177088541573166) (lf 1130534361507938372) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 10537312403) (lf 119856096297024) (lf 10537312403) (lf 10537312403)) (node (lf 103915996881045) (lf 981883682867068980) (lf 103915996881045) (lf 103915996881045)) (node (lf 135254830145746) (lf 125352782266468) (lf 135254830145746) (lf 135254830145746)) (node (lf 7986667575) (lf 6493920523659648335884) (lf 7986667575) (lf 7986667575))) (node (node (lf 156132597514260) (lf 954848891365916700) (lf 156132597514260) (lf 156132597514260)) (node (lf 1126004372998078618) (lf 1080966172667019322) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1008928926708973726) (lf 1130534357749841932) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3293455) (lf 828743701202665492) (lf 3293455) (lf 3293455)))) (node (node (node (lf 7158066364012550996100) (lf 3260743) (lf 7453277330577507614758) (lf 7158066364012550996100)) (node (lf 819750800901554310) (lf 116556286296104) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 179227241136200) (lf 128650914381888) (lf 179227241136200) (lf 179227241136200)) (node (lf 66528037642313) (lf 1130507971215212582) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1187975) (lf 3391859) (lf 909831584239665214) (lf 1187975)) (node (lf 12819243183) (lf 963864886713696300) (lf 12819243183) (lf 12819243183)) (node (lf 8707854107422429315212) (lf 1053958869091172436) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 925807) (lf 7231754255613330292744) (lf 925807) (lf 925807))) (node (node (lf 1252047977422446610) (lf 116557561708628) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 93696104730989123407855638) (lf 8264979114614571089974) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12691792317210438565960) (lf 1103472077786349576) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2007277) (lf 6125057699778824273932) (lf 2007277) (lf 2007277))) (node (node (lf 4228112411) (lf 981879282806915112) (lf 4228112411) (lf 4228112411)) (node (lf 69823216705583) (lf 8486484160886587736122) (lf 69823216705583) (lf 69823216705583)) (node (lf 15369789635) (lf 1130514567077117972) (lf 15369789635) (lf 15369789635)) (node (lf 3277083) (lf 6789194535126662774806) (lf 3277083) (lf 3277083)))) (node (node (node (lf 11074117765) (lf 3244369) (lf 1044926379995103270) (lf 11074117765)) (node (lf 26940786647049) (lf 125352379449384) (lf 26940786647049) (lf 26940786647049)) (node (lf 48933166948361) (lf 963880279473832008) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925227) (lf 138003608223786) (lf 1925227) (lf 1925227))) (node (node (lf 3288473613) (lf 819740903416971292) (lf 3288473613) (lf 3288473613)) (node (lf 97318457409680) (lf 819754092523339828) (lf 97318457409680) (lf 97318457409680)) (node (lf 6107586627) (lf 1035945570495938646) (lf 6107586627) (lf 6107586627)) (node (lf 811091) (lf 6494001586253917896712) (lf 811091) (lf 811091))) (node (node (lf 1515671) (lf 85769960357916) (lf 1515671) (lf 1515671)) (node (lf 9076653869361651925142) (lf 100063611715638) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029609626) (lf 134699301928968) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 991329) (lf 909804095509184524) (lf 991329) (lf 991329))) (node (node (lf 15100797085) (lf 98964099989544) (lf 15100797085) (lf 15100797085)) (node (lf 4362592305) (lf 102263038083130) (lf 4362592305) (lf 4362592305)) (node (lf 128108474425509) (lf 1103489670912180246) (lf 128108474425509) (lf 128108474425509)) (node (lf 3408169) (lf 8781559988681230073878) (lf 3408169) (lf 3408169)))) (node (node (node (lf 900799099506311300) (lf 3490139) (lf 7010591507102250238000) (lf 900799099506311300)) (node (lf 90068884532267569981440010) (lf 819749694476828716) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12175328519691862294538) (lf 1053952272424058952) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 15906726093) (lf 1103503966845255736) (lf 15906726093) (lf 15906726093))) (node (node (lf 10134659219) (lf 98965375156276) (lf 10134659219) (lf 10134659219)) (node (lf 12282388627) (lf 1053941275965259828) (lf 12282388627) (lf 12282388627)) (node (lf 1531270608053633044) (lf 1080983765390327898) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1859795) (lf 7010591485112017682440) (lf 1859795) (lf 1859795))) (node (node (lf 85232590957988797898440714) (lf 900805692213428252) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12416639157) (lf 1026920778652483638) (lf 12416639157) (lf 12416639157)) (node (lf 53332690001951) (lf 1130494775330652172) (lf 53332690001951) (lf 53332690001951)) (node (lf 3547567) (lf 882782498684698636) (lf 3547567) (lf 3547567))) (node (node (lf 1017911383462019235) (lf 1008908577555300392) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 55530505183301) (lf 112158239719488) (lf 55530505183301) (lf 55530505183301)) (node (lf 7449927719) (lf 1103489671180615706) (lf 7449927719) (lf 7449927719)) (node (lf 3326257) (lf 8781505947684724785178) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1335429) (lf 3309887) (lf 8191183121224739258404) (lf 1335429)) (node (lf 8412526040113556504708) (lf 1035937872303685672) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840311429) (lf 1026943867054456896) (lf 125907840311429) (lf 125907840311429)) (node (lf 57731273498665) (lf 1103503965503078436) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 112711552966797) (lf 3359083) (lf 7453367412465659838520) (lf 112711552966797)) (node (lf 1433647) (lf 94566456229932) (lf 1433647) (lf 1433647)) (node (lf 5167947789) (lf 8855401042256591503444) (lf 5167947789) (lf 5167947789)) (node (lf 132507192090799) (lf 1130534361910591562) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 117110136283283) (lf 8053587979) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857884217955877012) (lf 1026919679543509044) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135254830145686) (lf 126452293894246) (lf 135254830145686) (lf 135254830145686)) (node (lf 135805122822326) (lf 7453151215494289850380) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 10537361557) (lf 8634058096983858167836) (lf 10537361557) (lf 10537361557)) (node (lf 12685058221) (lf 900822188109135930) (lf 12685058221) (lf 12685058221)) (node (lf 1843297) (lf 1130488178797658132) (lf 1843297) (lf 1843297)) (node (lf 3227925) (lf 1044916484390453268) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2483101701) (lf 3195211) (lf 7010591501604692099110) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 1026938369496236072) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5973286981) (lf 8456699968) (lf 5973286981) (lf 5973286981)) (node (lf 108807751488355205487820872) (lf 1103503965637296166) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1302667) (lf 3252619) (lf 1071961172301512766) (lf 1302667)) (node (lf 16040583343) (lf 1008900882987483180) (lf 16040583343) (lf 16040583343)) (node (lf 16040845519) (lf 8486484176279750525014) (lf 16040845519) (lf 16040845519)) (node (lf 132507192107241) (lf 6051207670890045292552) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10671546515) (lf 123154631426144) (lf 10671546515) (lf 10671546515)) (node (lf 105015777091751) (lf 837769594302578742) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232909840411) (lf 134699301552136) (lf 52232909840411) (lf 52232909840411)) (node (lf 1941693) (lf 7231862344203410636812) (lf 1941693) (lf 1941693))) (node (node (lf 6375858207) (lf 94566456066088) (lf 6375858207) (lf 6375858207)) (node (lf 96114251527134608856825886) (lf 981886981804605498) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15504007331) (lf 1130531059751780372) (lf 15504007331) (lf 15504007331)) (node (lf 3440925) (lf 8560081966206000955414) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221798021) (lf 3424597) (lf 96762929217578) (lf 13221798021)) (node (lf 57727112224777) (lf 126452293746728) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595131529) (lf 981894678385999944) (lf 128106595131529) (lf 128106595131529)) (node (lf 1630363545429098538) (lf 1130507971886301232) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 401425) (lf 98965106622504) (lf 401425) (lf 401425)) (node (lf 131953275027600) (lf 819754096281436212) (lf 131953275027600) (lf 131953275027600)) (node (lf 14295916739) (lf 1080981566367072342) (lf 14295916739) (lf 14295916739)) (node (lf 2023669) (lf 747672310840082440) (lf 2023669) (lf 2023669))) (node (node (lf 12416360585) (lf 774704905868115996) (lf 12416360585) (lf 12416360585)) (node (lf 1515577) (lf 8043699250522946633782) (lf 1515577) (lf 1515577)) (node (lf 14832853197) (lf 1103509461182251016) (lf 14832853197) (lf 14832853197)) (node (lf 3162371) (lf 7453277316283856453644) (lf 3162371) (lf 3162371))) (node (node (lf 15100780689) (lf 918834384642424872) (lf 15100780689) (lf 15100780689)) (node (lf 5033730115) (lf 981894675969933376) (lf 5033730115) (lf 5033730115)) (node (lf 130307497435301) (lf 1103503964563554326) (lf 130307497435301) (lf 130307497435301)) (node (lf 3244331) (lf 8781695096670051434518) (lf 3244331) (lf 3244331)))) (node (node (node (lf 352267) (lf 3318163) (lf 8781478938181588418608) (lf 352267)) (node (lf 24741897609229) (lf 837764092986343468) (lf 24741897609229) (lf 24741897609229)) (node (lf 120410282221763) (lf 954875279242330188) (lf 120410282221763) (lf 120410282221763)) (node (lf 16175177901) (lf 1130534360702631992) (lf 16175177901) (lf 16175177901))) (node (node (lf 10403111059) (lf 100059853537291) (lf 10403111059) (lf 10403111059)) (node (lf 1482805) (lf 8412616116499787612212) (lf 1482805) (lf 1482805)) (node (lf 1098999269653364932) (lf 8634103170363527299168) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2007269) (lf 8560117987306438590472) (lf 2007269) (lf 2007269))) (node (node (lf 120409073885339) (lf 1026906483658850332) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638576115739) (lf 1035927978309894198) (lf 34638576115739) (lf 34638576115739)) (node (lf 12913153249393756520478) (lf 1130500272888872972) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 3227913) (lf 6051207677487115059220) (lf 3227913) (lf 3227913))) (node (node (lf 55528894308389) (lf 102263037575208) (lf 55528894308389) (lf 55528894308389)) (node (lf 97926090784102505085681668) (lf 1008922871206674496) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108608643239) (lf 137999044771866) (lf 128108608643239) (lf 128108608643239)) (node (lf 3473717) (lf 7010510435711887654948) (lf 3473717) (lf 3473717)))))) (node (node (node (node (node (lf 286725) (lf 3424567) (lf 882795691481841700) (lf 286725)) (node (lf 99517413499043) (lf 119852807749672) (lf 99517413499043) (lf 99517413499043)) (node (lf 117111747289283) (lf 116556688949312) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805726941351) (lf 134701180600356) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1155085) (lf 3424613) (lf 882802289893998640) (lf 1155085)) (node (lf 103915728511141) (lf 837764096744439852) (lf 103915728511141) (lf 103915728511141)) (node (lf 129207314768067) (lf 981896877409255500) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129856929895) (lf 1130525565012131902) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7748434236364146507923) (lf 981886982677020730) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1387137825643986964) (lf 8265096207105371308084) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1761367) (lf 8855473108646722584676) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 999873890375893000) (lf 8121147479) (lf 8121147479))) (node (node (lf 6862900449933387776138) (lf 8412616103305648078876) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1414162721943142426) (lf 900822184887844922) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025195727) (lf 1103492968776024076) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195149) (lf 6789140490831622602772) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597575) (lf 3178821) (lf 7453367401470543560740) (lf 1597575)) (node (lf 10847144907794660253730) (lf 1026932871938015272) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 8412670170696942895236) (lf 1080989262411497536) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 57731273269289) (lf 134701314818086) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 7527046286980775231620) (lf 3162479) (lf 999900278654959672) (lf 7527046286980775231620)) (node (lf 3154468903) (lf 900814491930394668) (lf 3154468903) (lf 3154468903)) (node (lf 121509793849485) (lf 8855446078252865290324) (lf 121509793849485) (lf 121509793849485)) (node (lf 1080995317913796814) (lf 138004682096728) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 14295670933) (lf 1053952273296474184) (lf 14295670933) (lf 14295670933)) (node (lf 34638441930775) (lf 98964503199796) (lf 34638441930775) (lf 34638441930775)) (node (lf 53332287348809) (lf 1130480481410842632) (lf 53332287348809) (lf 53332287348809)) (node (lf 13872496543862660726840) (lf 6493929530858903093260) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 121506572230805) (lf 1053928082765594652) (lf 121506572230805) (lf 121506572230805)) (node (lf 35738356244535) (lf 954865383637680186) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101313244) (lf 137998641741844) (lf 15101313244) (lf 15101313244)) (node (lf 3227927) (lf 7010501420816051503126) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4630683653) (lf 3391821) (lf 8560118003799113007142) (lf 4630683653)) (node (lf 31339370061863) (lf 1080983764853276712) (lf 31339370061863) (lf 31339370061863)) (node (lf 598025) (lf 8634031099575349706824) (lf 598025) (lf 598025)) (node (lf 132506789404873) (lf 134702522892330) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1695879) (lf 3506553) (lf 1695879) (lf 1695879)) (node (lf 62126769446957) (lf 8855491092258906521644) (lf 62126769446957) (lf 62126769446957)) (node (lf 1513271053890715664) (lf 8486511197877514797142) (lf 1513271053890715664) (lf 1513271053890715664)) (node (lf 1085498367919587504) (lf 693629115311538184) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14429905047) (lf 128652189614186) (lf 14429905047) (lf 14429905047)) (node (lf 100617327796375) (lf 963870381587300406) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610379350171) (lf 1130504670667014152) (lf 122610379350171) (lf 122610379350171)) (node (lf 8523604031) (lf 7010510422517748121612) (lf 8523604031) (lf 8523604031))) (node (node (lf 10671579287) (lf 954862082686615592) (lf 10671579287) (lf 10671579287)) (node (lf 860289795624386718) (lf 1035930176930496570) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 57731139018789) (lf 1103473178237517846) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309861) (lf 7453340372176197894166) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1188972292932182020) (lf 3227993) (lf 909831583300042794) (lf 1188972292932182020)) (node (lf 89464347826477860678582308) (lf 8456699944) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 127556839309448) (lf 1026930674257133640) (lf 127556839309448) (lf 127556839309448)) (node (lf 9224444023324234498250) (lf 1130531061630828592) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 11879456905) (lf 117656804573224) (lf 11879456905) (lf 11879456905)) (node (lf 3959873587) (lf 918833285130879028) (lf 3959873587) (lf 3959873587)) (node (lf 14698569923) (lf 8634112174264247173210) (lf 14698569923) (lf 14698569923)) (node (lf 2056439) (lf 6789194527430081380360) (lf 2056439) (lf 2056439))) (node (node (lf 50031738724379) (lf 6863008536317934354460) (lf 50031738724379) (lf 50031738724379)) (node (lf 66524816023607) (lf 8043744286519220420662) (lf 66524816023607) (lf 66524816023607)) (node (lf 14832804045) (lf 1130484879725854732) (lf 14832804045) (lf 14832804045)) (node (lf 3252619) (lf 7231952416195958210572) (lf 3252619) (lf 3252619))) (node (node (lf 2885984291) (lf 1026920777309929512) (lf 2885984291) (lf 2885984291)) (node (lf 15235326147) (lf 109959216431168) (lf 15235326147) (lf 15235326147)) (node (lf 9003074085041038983332) (lf 1130493676758532122) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3440941) (lf 84668301262874) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 548875) (lf 3391803) (lf 7010555471708161441828) (lf 548875)) (node (lf 125906229502117) (lf 128649974513704) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907840344261) (lf 1080981565829988416) (lf 125907840344261) (lf 125907840344261)) (node (lf 1108013067185963174) (lf 1103486373316771876) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 81000834017446539126980612) (lf 3359079) (lf 1044931877553242160) (lf 81000834017446539126980612)) (node (lf 103915460010125) (lf 954857684640202796) (lf 103915460010125) (lf 103915460010125)) (node (lf 8634058124478226456714) (lf 1035940072535146572) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 69826438324327) (lf 134703328460868) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10182836931262867980292) (lf 102263910547514) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 103916265447589) (lf 8486466143189543338036) (lf 103916265447589) (lf 103916265447589)) (node (lf 6376054867) (lf 1053967665586847844) (lf 6376054867) (lf 6376054867)) (node (lf 8523800631) (lf 6051198665889813790732) (lf 8523800631) (lf 8523800631))) (node (node (lf 8043618172539877081226) (lf 918820094346887196) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9224227824150620029082) (lf 1026922976333267002) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122610245099679) (lf 1130525561656688652) (lf 122610245099679) (lf 122610245099679)) (node (lf 3211535) (lf 8560081965106489327636) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335443) (lf 3162439) (lf 828753594659717158) (lf 1335443)) (node (lf 100617059360931) (lf 1008922871206674472) (lf 100617059360931) (lf 100617059360931)) (node (lf 6912925763) (lf 126451891093568) (lf 6912925763) (lf 6912925763)) (node (lf 66527500738633) (lf 1103483074916057126) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 385055) (lf 3342703) (lf 8781695115361749106744) (lf 385055)) (node (lf 7449468967) (lf 954857687458938924) (lf 7449468967) (lf 7449468967)) (node (lf 990904631520952460) (lf 1026937271326900308) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1076488969238724782) (lf 5460866824533992112136) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 7822230220957683957892) (lf 963886877550231636) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 34638307581975) (lf 7822257256844736544822) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769429) (lf 1130485978969063432) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056429) (lf 693631311247785996) (lf 2056429) (lf 2056429))) (node (node (lf 8117414155484147122316) (lf 94562295316520) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 34638576148527) (lf 963872583295090746) (lf 34638576148527) (lf 34638576148527)) (node (lf 7181492323) (lf 1103486372243030036) (lf 7181492323) (lf 7181492323)) (node (lf 3162395) (lf 7453232285785140805654) (lf 3162395) (lf 3162395)))) (node (node (node (lf 11074084997) (lf 3539277) (lf 882796792335859750) (lf 11074084997)) (node (lf 57728185999399) (lf 123153356161064) (lf 57728185999399) (lf 57728185999399)) (node (lf 5973286981) (lf 8265105225299742343240) (lf 5973286981) (lf 5973286981)) (node (lf 128108541542600) (lf 138002265882666) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7600842271574581133446) (lf 3416479) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 91882494649641645491159056) (lf 1080958477025542188) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 6107603027) (lf 1026938370838528086) (lf 6107603027) (lf 6107603027)) (node (lf 974947) (lf 8191093033839028895752) (lf 974947) (lf 974947))) (node (node (lf 10134659209) (lf 819740897712603164) (lf 10134659209) (lf 10134659209)) (node (lf 135801968320663) (lf 1035927976698970166) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610245001371) (lf 1130511267736879112) (lf 122610245001371) (lf 122610245001371)) (node (lf 1040481) (lf 792710503452721164) (lf 1040481) (lf 1040481))) (node (node (lf 14966579351) (lf 1026919677798285352) (lf 14966579351) (lf 14966579351)) (node (lf 105015575691422) (lf 1053944575842664506) (lf 105015575691422) (lf 105015575691422)) (node (lf 1603336999258325028) (lf 1103483073842315286) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3260711) (lf 882787996242837526) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1188989886728896521) (lf 3391835) (lf 1044946171204288554) (lf 1188989886728896521)) (node (lf 90067113590792198824411146) (lf 810742498980167724) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12175256454401242972170) (lf 1035937873914544200) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 1126030764498763978) (lf 1103489673193881656) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 1812111379) (lf 94567328645164) (lf 1812111379) (lf 1812111379)) (node (lf 12148170899) (lf 1008905279020466228) (lf 12148170899) (lf 12148170899)) (node (lf 48933972254741) (lf 8855491117547673960538) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056419) (lf 792708307113869320) (lf 2056419) (lf 2056419))) (node (node (lf 85231410240267290920763402) (lf 837755296893321244) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 66524279119913) (lf 981884782781349942) (lf 66524279119913) (lf 66524279119913)) (node (lf 53332690034775) (lf 1103472078054785036) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326211) (lf 8560117989505461846028) (lf 3326211) (lf 3326211))) (node (node (lf 15235063971) (lf 102258876825640) (lf 15235063971) (lf 15235063971)) (node (lf 1613893) (lf 1026932871938015296) (lf 1613893) (lf 1613893)) (node (lf 7449927779) (lf 1103483074110750746) (lf 7449927779) (lf 7449927779)) (node (lf 3211569) (lf 828746999737548826) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 9518817198302440800260) (lf 3211583) (lf 7231952429390097743908) (lf 9518817198302440800260)) (node (lf 1026919682631049378) (lf 918844280247222312) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 125907571875973) (lf 1053962166686400576) (lf 125907571875973) (lf 125907571875973)) (node (lf 62129454243941) (lf 1103492970386636836) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 95118293082253) (lf 3539303) (lf 7453340390867895566392) (lf 95118293082253)) (node (lf 1062952877965025420) (lf 1035922479140831276) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 5167996997) (lf 8265105231896812109908) (lf 5167996997) (lf 5167996997)) (node (lf 13503584177088541540398) (lf 138002265997386) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 12147925139) (lf 125353654517824) (lf 12147925139) (lf 12147925139)) (node (lf 9002857885867424759972) (lf 1008905280631341108) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122060220809366) (lf 8855491124144743727206) (lf 122060220809366) (lf 122060220809366)) (node (lf 16577781975) (lf 6789068428839538032652) (lf 16577781975) (lf 16577781975))) (node (node (lf 156132597514252) (lf 8265105201110486532124) (lf 156132597514252) (lf 156132597514252)) (node (lf 12685107381) (lf 102262634971194) (lf 12685107381) (lf 12685107381)) (node (lf 1008928926708908190) (lf 1103464382010146836) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3326223) (lf 8560117993903508357140) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1089541) (lf 3293511) (lf 792724799788285990) (lf 1089541)) (node (lf 1035923583015338118) (lf 116556688949288) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 179227241136194) (lf 128651317035072) (lf 179227241136194) (lf 179227241136194)) (node (lf 66528037642281) (lf 1130514568285077542) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1302673) (lf 3424627) (lf 8560199081786545356862) (lf 1302673)) (node (lf 16040468655) (lf 981879284820557868) (lf 16040468655) (lf 16040468655)) (node (lf 1062970472097415308) (lf 1053958869493825620) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7584210993) (lf 7453115184498247565320) (lf 7584210993) (lf 7584210993))) (node (node (lf 1252047979033059346) (lf 1008923973604081750) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 93696104703966975552176150) (lf 8412553067204515938358) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12691900407449987498056) (lf 1130493675550572552) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 2007261) (lf 6493992581253686394892) (lf 2007261) (lf 2007261))) (node (node (lf 6375596059) (lf 1026915279751708712) (lf 6375596059) (lf 6375596059)) (node (lf 69823216705567) (lf 8634058113476532584506) (lf 69823216705567) (lf 69823216705567)) (node (lf 15369789603) (lf 134700107235348) (lf 15369789603) (lf 15369789603)) (node (lf 3326235) (lf 7010555464011580047382) (lf 3326235) (lf 3326235)))) (node (node (node (lf 13221601413) (lf 3342673) (lf 1071947978161979430) (lf 13221601413)) (node (lf 57727649128485) (lf 125352782102568) (lf 57727649128485) (lf 57727649128485)) (node (lf 7047159881) (lf 963880279876485192) (lf 7047159881) (lf 7047159881)) (node (lf 61030076604459) (lf 138004279394346) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 139277) (lf 85771235622940) (lf 139277) (lf 139277)) (node (lf 131953275027628) (lf 8043600170231632674868) (lf 131953275027628) (lf 131953275027628)) (node (lf 6107586579) (lf 8855491115348650704982) (lf 6107586579) (lf 6107586579)) (node (lf 811059) (lf 6789149491433807593480) (lf 811059) (lf 811059))) (node (node (lf 12416376969) (lf 85770363011100) (lf 12416376969) (lf 12416376969)) (node (lf 9076626847213796245654) (lf 100064014368822) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224362949183415074970) (lf 137997836812296) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 991297) (lf 76971719868428) (lf 991297) (lf 991297))) (node (node (lf 1843359) (lf 98964502642728) (lf 1843359) (lf 1843359)) (node (lf 1441187619047669808) (lf 918844280247222336) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 125909316706469) (lf 1130511268676403222) (lf 125909316706469) (lf 125909316706469)) (node (lf 3522857) (lf 1044917583902081046) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1138699) (lf 3162463) (lf 7453313364872084783152) (lf 1138699)) (node (lf 1417261) (lf 8412535047308448284716) (lf 1417261) (lf 1417261)) (node (lf 113813212455107) (lf 1080973869785677896) (lf 113813212455107) (lf 113813212455107)) (node (lf 15906726061) (lf 1130525564609478712) (lf 15906726061) (lf 15906726061))) (node (node (lf 10403094675) (lf 963869285364187188) (lf 10403094675) (lf 10403094675)) (node (lf 12550824099) (lf 1080962874132135988) (lf 12550824099) (lf 12550824099)) (node (lf 1531272257522401300) (lf 1080983765792981082) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1859763) (lf 7231952413996934955016) (lf 1859763) (lf 1859763))) (node (node (lf 85232590957989897410068490) (lf 918820090991345692) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12416630964) (lf 1026920779055136822) (lf 12416630964) (lf 12416630964)) (node (lf 69825364451415) (lf 134699569987596) (lf 69825364451415) (lf 69825364451415)) (node (lf 3383707) (lf 8560172032700990390284) (lf 3383707) (lf 3383707))) (node (node (lf 1351717) (lf 1035930175722176552) (lf 1351717) (lf 1351717)) (node (lf 55531042054213) (lf 112158642372672) (lf 55531042054213) (lf 55531042054213)) (node (lf 7986798631) (lf 1130511268944838682) (lf 7986798631) (lf 7986798631)) (node (lf 3375413) (lf 1044919782925336602) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 8560118002699601379364) (lf 1597573)) (node (lf 1026919682631049348) (lf 1080973869248479272) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 125908377182341) (lf 1053965465221333056) (lf 125908377182341) (lf 125908377182341)) (node (lf 66528037642343) (lf 1130525563267301412) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 6346382602072256233604) (lf 3391851) (lf 882806687940509752) (lf 6346382602072256233604)) (node (lf 3288719403) (lf 7822320301741961707564) (lf 3288719403) (lf 3288719403)) (node (lf 1495237412451287052) (lf 963886876543598676) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132507192058063) (lf 134705073340504) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12147990677) (lf 9329115200) (lf 12147990677) (lf 12147990677)) (node (lf 9002857885867424645268) (lf 1035926878395613236) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108007568553951382) (lf 1080992561483350122) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121032793) (lf 666609716570521612) (lf 8121032793) (lf 8121032793))) (node (node (lf 10537361549) (lf 981870488727535644) (lf 10537361549) (lf 10537361549)) (node (lf 12685058205) (lf 900822188511789114) (lf 12685058205) (lf 12685058205)) (node (lf 6510338137) (lf 1103472078591655956) (lf 6510338137) (lf 6510338137)) (node (lf 3277077) (lf 8559982887014198624278) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630585349) (lf 3244363) (lf 7231952430489609371686) (lf 4630585349)) (node (lf 26940786663461) (lf 1035945568885194792) (lf 26940786663461) (lf 26940786663461)) (node (lf 7047028805) (lf 918844283200045128) (lf 7047028805) (lf 7047028805)) (node (lf 108807456308923179341512744) (lf 1130525563401519142) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1433739) (lf 3375481) (lf 8781695118660283990078) (lf 1433739)) (node (lf 1071961176731410598) (lf 1026915281094344748) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 130856783569098) (lf 8634058128869695373398) (lf 130856783569098) (lf 130856783569098)) (node (lf 132507192107185) (lf 6124994647185017716744) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12282159251) (lf 123154631475296) (lf 12282159251) (lf 12282159251)) (node (lf 105015777091735) (lf 837769594705231926) (lf 105015777091735) (lf 105015777091735)) (node (lf 1558297154224275530) (lf 137997836435464) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 1810621) (lf 738667310608580620) (lf 1810621) (lf 1810621))) (node (node (lf 1302683) (lf 819754091852234792) (lf 1302683) (lf 1302683)) (node (lf 96114251527134608588390430) (lf 1026922977675739194) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15772442819) (lf 1130534358286712852) (lf 15772442819) (lf 15772442819)) (node (lf 3490077) (lf 8781442895090918227990) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1122439) (lf 3473749) (lf 1044931877552914474) (lf 1122439)) (node (lf 31339370061833) (lf 128650914381864) (lf 31339370061833) (lf 31339370061833)) (node (lf 15570903236) (lf 1008916275747618888) (lf 15570903236) (lf 15570903236)) (node (lf 1630363545428901930) (lf 1130514568956166192) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 9731940489) (lf 98965375057960) (lf 9731940489) (lf 9731940489)) (node (lf 131953275011216) (lf 819754096684089396) (lf 131953275011216) (lf 131953275011216)) (node (lf 14295916691) (lf 1080981566769725526) (lf 14295916691) (lf 14295916691)) (node (lf 2056437) (lf 8560036922513145774088) (lf 2056437) (lf 2056437))) (node (node (lf 1515657) (lf 774704906270769180) (lf 1515657) (lf 1515657)) (node (lf 35737953558581) (lf 918834387595395126) (lf 35737953558581) (lf 35737953558581)) (node (lf 14832853149) (lf 1130531058946473992) (lf 14832853149) (lf 14832853149)) (node (lf 3187075) (lf 792710506137124876) (lf 3187075) (lf 3187075))) (node (node (lf 1843345) (lf 954863182198259752) (lf 1843345) (lf 1843345)) (node (lf 614467) (lf 1008916274136809536) (lf 614467) (lf 614467)) (node (lf 9003074085041039229124) (lf 1130525562327777302) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3260715) (lf 6789140494130157486106) (lf 3260715) (lf 3260715)))) (node (node (node (lf 614411) (lf 3342687) (lf 855780692129726512) (lf 614411)) (node (lf 26941055082509) (lf 7379535393577343860780) (lf 26941055082509) (lf 26941055082509)) (node (lf 129206375243971) (lf 954875279644983372) (lf 129206375243971) (lf 129206375243971)) (node (lf 15906676941) (lf 1130511271360757822) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013723795) (lf 100064886784054) (lf 12013723795) (lf 12013723795)) (node (lf 31339638464533) (lf 900818889574252596) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098999269653364884) (lf 1026943868396666976) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2007253) (lf 8781478916191355863048) (lf 2007253) (lf 2007253))) (node (node (lf 102815008776339) (lf 1035913683047809052) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638576050203) (lf 1053942376416755766) (lf 34638576050203) (lf 34638576050203)) (node (lf 12913288357932669026334) (lf 1103486371706159116) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 3260681) (lf 8559964871516177481748) (lf 3260681) (lf 3260681))) (node (node (lf 55528894341157) (lf 109955995140136) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681079912863791333380) (lf 1026937269984591936) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805726957799) (lf 1130525562596212762) (lf 135805726957799) (lf 135805726957799)) (node (lf 3506485) (lf 747687704002871332) (lf 3506485) (lf 3506485)))))) (node (node (node (node (node (lf 548869) (lf 3522871) (lf 90165859401764) (lf 548869)) (node (lf 125905692565667) (lf 123151745286184) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907840311491) (lf 981902372551442496) (lf 125907840311491) (lf 125907840311491)) (node (lf 1108016365787996386) (lf 137999715483684) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 42334217805837) (lf 3457381) (lf 8560199074089963962416) (lf 42334217805837)) (node (lf 97318390243469) (lf 837764097147093036) (lf 97318390243469) (lf 97318390243469)) (node (lf 8634058124478226456770) (lf 1008918474770874444) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 69826572574827) (lf 1130531062570352702) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1220629) (lf 1053944576715079738) (lf 1220629) (lf 1220629)) (node (lf 1387139475112755220) (lf 954862085102796852) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 6376071255) (lf 1035953266674679908) (lf 6376071255) (lf 6376071255)) (node (lf 8121147447) (lf 1044909887320686600) (lf 8121147447) (lf 8121147447))) (node (node (lf 8043492070650799079562) (lf 8633977032190565351452) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105016045559963) (lf 954865381221597242) (lf 105016045559963) (lf 105016045559963)) (node (lf 123710025195679) (lf 1130514566540247052) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244301) (lf 738671708655091732) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1204363) (lf 3195205) (lf 882795692824231972) (lf 1204363)) (node (lf 10847144912192706764834) (lf 112158239719464) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 8412670172895966150788) (lf 125352379449408) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66528037642341) (lf 137999849701414) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 139275) (lf 3244399) (lf 1044936275599753272) (lf 139275)) (node (lf 4228243499) (lf 918828890037256236) (lf 4228243499) (lf 4228243499)) (node (lf 130305886871693) (lf 1008922872817385556) (lf 130305886871693) (lf 130305886871693)) (node (lf 1080995317913796782) (lf 1130531064717836382) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 99516339626117) (lf 109960491892808) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339772698647) (lf 837769590544482358) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526963769431) (lf 1103463281693196296) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056427) (lf 7231799293808627335180) (lf 2056427) (lf 2056427))) (node (node (lf 10537312397) (lf 1080949680529866780) (lf 10537312397) (lf 10537312397)) (node (lf 35738356244511) (lf 954865384040333370) (lf 35738356244511) (lf 35738356244511)) (node (lf 1859683) (lf 1103478675661520916) (lf 1859683) (lf 1859683)) (node (lf 3277079) (lf 7453223278585886048278) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630814725) (lf 3440973) (lf 8781478932684030279718) (lf 4630814725)) (node (lf 26940786663433) (lf 119854821228584) (lf 26940786663433) (lf 26940786663433)) (node (lf 7047159881) (lf 954873080219074632) (lf 7047159881) (lf 7047159881)) (node (lf 132506789388489) (lf 138001057775658) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1433759) (lf 3539321) (lf 1433759) (lf 1433759)) (node (lf 62126769446953) (lf 1053936878858616876) (lf 62126769446953) (lf 62126769446953)) (node (lf 1513271053890682896) (lf 8855446079352376918102) (lf 1513271053890682896) (lf 1513271053890682896)) (node (lf 132507124990128) (lf 6125057697579801018376) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 118209782145171) (lf 9060728952) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015642742935) (lf 981884780365217846) (lf 105015642742935) (lf 105015642742935)) (node (lf 121510733373595) (lf 1103486371437723656) (lf 121510733373595) (lf 121510733373595)) (node (lf 69826438225983) (lf 7231871351402665394188) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12819095707) (lf 963869282075574312) (lf 12819095707) (lf 12819095707)) (node (lf 105015844192430) (lf 1035930177333149754) (lf 105015844192430) (lf 105015844192430)) (node (lf 1603338648727339076) (lf 1130494776001740822) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3162407) (lf 855766398478565398) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1188989885118226436) (lf 3277145) (lf 104459510726698) (lf 1188989885118226436)) (node (lf 89464347826477860678565896) (lf 6715425585324827770924) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1663051) (lf 8634112164368642523208) (lf 1663051) (lf 1663051)) (node (lf 1126030764565946594) (lf 1130534360165761072) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 1450129) (lf 125353654517800) (lf 1450129) (lf 1450129)) (node (lf 12282405043) (lf 954862082686713908) (lf 12282405043) (lf 12282405043)) (node (lf 14698569875) (lf 8855473103149164445786) (lf 14698569875) (lf 14698569875)) (node (lf 2023651) (lf 7010555456314998652936) (lf 2023651) (lf 2023651))) (node (node (lf 50029859659795) (lf 819740898383806492) (lf 50029859659795) (lf 50029859659795)) (node (lf 66524279136297) (lf 963870383869182006) (lf 66524279136297) (lf 66524279136297)) (node (lf 14832803997) (lf 1103464381473275916) (lf 14832803997) (lf 14832803997)) (node (lf 3260675) (lf 7453313345080875483148) (lf 3260675) (lf 3260675))) (node (node (lf 2886000675) (lf 1080963973643681832) (lf 2886000675) (lf 2886000675)) (node (lf 14161633475) (lf 109959619084352) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 1130494776270176282) (lf 1892455) (lf 1892455)) (node (lf 3457325) (lf 792718202718519322) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 286739) (lf 3440955) (lf 792723700276658212) (lf 286739)) (node (lf 125905692565637) (lf 131948912050216) (lf 125905692565637) (lf 125905692565637)) (node (lf 112713432342661) (lf 117655797940288) (lf 112713432342661) (lf 112713432342661)) (node (lf 1108016365787996326) (lf 1130507971080994852) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 81000834017453136398098442) (lf 3408231) (lf 1071953475720118320) (lf 81000834017453136398098442)) (node (lf 846773498580074636) (lf 963864884029161516) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8634058123378647646346) (lf 1053954471044661324) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13503584177088541573222) (lf 1130525565414785092) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 10182981046450943836164) (lf 112159514787904) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 103916265447573) (lf 963869284357554228) (lf 103916265447573) (lf 103916265447573)) (node (lf 7986733143) (lf 1080989262948466788) (lf 7986733143) (lf 7986733143)) (node (lf 7986798679) (lf 6124985642184786214924) (lf 7986798679) (lf 7986798679))) (node (node (lf 1286173) (lf 8265096193911231774748) (lf 1286173) (lf 1286173)) (node (lf 1126004373065261210) (lf 1035930175722225722) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1008928926708973774) (lf 1103509461450686476) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3244303) (lf 7010591491709087449108) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597587) (lf 3211591) (lf 855775192826593318) (lf 1597587)) (node (lf 127005875298467) (lf 1026937269984591912) (lf 127005875298467) (lf 127005875298467)) (node (lf 179226167279682) (lf 126452293746752) (lf 179226167279682) (lf 179226167279682)) (node (lf 66527500738601) (lf 1130504672680280102) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1215997190170869770) (lf 3482023) (lf 882809986475393086) (lf 1215997190170869770)) (node (lf 7449600047) (lf 8043744281021662281772) (lf 7449600047) (lf 7449600047)) (node (lf 1062962225558880396) (lf 1035944470581657684) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1974385) (lf 6051162634893771505672) (lf 1974385) (lf 1974385))) (node (node (lf 1237015) (lf 963886877818667092) (lf 1237015) (lf 1237015)) (node (lf 65425170161703) (lf 7896044233139708969014) (lf 65425170161703) (lf 65425170161703)) (node (lf 66526426865737) (lf 1103466580228128776) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056413) (lf 7010456379322219577356) (lf 2056413) (lf 2056413))) (node (node (lf 1302559) (lf 954857684640038952) (lf 1302559) (lf 1302559)) (node (lf 34638576148511) (lf 8265123232001670463546) (lf 34638576148511) (lf 34638576148511)) (node (lf 15504023779) (lf 1130507970007253012) (lf 15504023779) (lf 15504023779)) (node (lf 3195163) (lf 747680007421476886) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13221568645) (lf 3178833) (lf 8560172046994641551398) (lf 13221568645)) (node (lf 57727112241161) (lf 1035953265466703912) (lf 57727112241161) (lf 57727112241161)) (node (lf 7047028805) (lf 8412679177889687191624) (lf 7047028805) (lf 7047028805)) (node (lf 131957033582792) (lf 16442392618) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 1187857) (lf 3383707) (lf 1187857) (lf 1187857)) (node (lf 132503030849709) (lf 94566456688684) (lf 132503030849709) (lf 132503030849709)) (node (lf 5704933395) (lf 1026938371241181270) (lf 5704933395) (lf 5704933395)) (node (lf 974931) (lf 8560027915313891016712) (lf 974931) (lf 974931))) (node (node (lf 12416376981) (lf 85766202261532) (lf 12416376981) (lf 12416376981)) (node (lf 7010591510958326464662) (lf 1053942375476887606) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675210) (lf 1103492968507588616) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1040449) (lf 855760899175432204) (lf 1040449) (lf 1040449))) (node (node (lf 14966841503) (lf 1035926877187244072) (lf 14966841503) (lf 14966841503)) (node (lf 860289795624386718) (lf 1080966173204283450) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1603338648727093284) (lf 1130504671606538262) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3309863) (lf 909809594007109654) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13490004101) (lf 3440987) (lf 127550328864810) (lf 13490004101)) (node (lf 90068884478223274941366282) (lf 810742499382820908) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12175328511995280900106) (lf 8855491107652069310536) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16175177963) (lf 1130514569493037112) (lf 16175177963) (lf 16175177963))) (node (node (lf 1812127763) (lf 94567329103916) (lf 1812127763) (lf 1812127763)) (node (lf 12550856883) (lf 1026919677798383668) (lf 12550856883) (lf 12550856883)) (node (lf 1531272257522516036) (lf 1053962167626055770) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2056403) (lf 8560081958509419560968) (lf 2056403) (lf 2056403))) (node (node (lf 85232590831888008332066826) (lf 837755300651417628) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 66524816023593) (lf 1008906380142968886) (lf 66524816023593) (lf 66524816023593)) (node (lf 69825498701915) (lf 1130493675819008012) (lf 69825498701915) (lf 69825498701915)) (node (lf 3350935) (lf 7231979437793722482700) (lf 3350935) (lf 3350935))) (node (node (lf 12013854883) (lf 954865381221548072) (lf 12013854883) (lf 12013854883)) (node (lf 55531042021443) (lf 1035940071326974016) (lf 55531042021443) (lf 55531042021443)) (node (lf 6913024039) (lf 1130504671874973722) (lf 6913024039) (lf 6913024039)) (node (lf 3244337) (lf 7453340374375221149722) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1138821) (lf 3244351) (lf 7453313358275015016484) (lf 1138821)) (node (lf 1026915284114751620) (lf 954873077803057192) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125908377247941) (lf 119854821228608) (lf 125908377247941) (lf 125908377247941)) (node (lf 66527500755045) (lf 1130514568150859812) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 112710479126669) (lf 3228009) (lf 855785090176237624) (lf 112710479126669)) (node (lf 1062952877763625100) (lf 1053936877918748716) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5167996941) (lf 8412679184486756958292) (lf 5167996941) (lf 5167996941)) (node (lf 132507192090855) (lf 1130525565817438282) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 14295408787) (lf 128652189450304) (lf 14295408787) (lf 14295408787)) (node (lf 9002857885867424759956) (lf 1008905281033994292) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108007568553951382) (lf 1053968764695822438) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577781943) (lf 7010429357724455305228) (lf 16577781943) (lf 16577781943))) (node (node (lf 1279038238836817932) (lf 963856090218020892) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12685107373) (lf 102263037624378) (lf 12685107373) (lf 12685107373)) (node (lf 1008928926440472734) (lf 1130485979774369812) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3178773) (lf 855765298966937620) (lf 3178773) (lf 3178773)))) (node (node (node (lf 872488965) (lf 3342663) (lf 8560081975002093977638) (lf 872488965)) (node (lf 1035927981061849222) (lf 981902372551442472) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1646665) (lf 131949449314368) (lf 1646665) (lf 1646665)) (node (lf 62129453998121) (lf 134701315194918) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1433745) (lf 3473779) (lf 999903577189843006) (lf 1433745)) (node (lf 12819226791) (lf 981879285223211052) (lf 12819226791) (lf 12819226791)) (node (lf 14966972619) (lf 1080980466855444564) (lf 14966972619) (lf 14966972619)) (node (lf 925801) (lf 630578720528236552) (lf 925801) (lf 925801))) (node (node (lf 1252047979033116695) (lf 1080983766665396314) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 93696104730988573316399126) (lf 8486340043499488362550) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1794139) (lf 1103473177297993736) (lf 1794139) (lf 1794139)) (node (lf 2007229) (lf 6789140486433576091660) (lf 2007229) (lf 2007229))) (node (node (lf 4228112407) (lf 1053936877918584872) (lf 4228112407) (lf 4228112407)) (node (lf 69823216672815) (lf 8855419042361449857082) (lf 69823216672815) (lf 69823216672815)) (node (lf 15772475619) (lf 1130525562193559572) (lf 15772475619) (lf 15772475619)) (node (lf 3375389) (lf 792716003695263766) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074183301) (lf 3375445) (lf 828759092217905194) (lf 11074183301)) (node (lf 31338833158153) (lf 1080990361923141672) (lf 31338833158153) (lf 31338833158153)) (node (lf 5973286921) (lf 8265123239698251857992) (lf 5973286921) (lf 5973286921)) (node (lf 58830516477995) (lf 138004682096682) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 3288473609) (lf 963856091224653852) (lf 3288473609) (lf 3288473609)) (node (lf 1080961229026328720) (lf 8264961099116549947444) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14430150867) (lf 1053959968602800214) (lf 14430150867) (lf 14430150867)) (node (lf 679987) (lf 7231871349203642138632) (lf 679987) (lf 679987))) (node (node (lf 1220745) (lf 7379472334386467536924) (lf 1220745) (lf 1220745)) (node (lf 9076653869361651826838) (lf 900819989085880374) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305051) (lf 1103503963624030216) (lf 15101305051) (lf 15101305051)) (node (lf 925761) (lf 1044912086343565324) (lf 925761) (lf 925761))) (node (node (lf 1286289) (lf 837769590141796392) (lf 1286289) (lf 1286289)) (node (lf 1597507) (lf 954873077803057216) (lf 1597507) (lf 1597507)) (node (lf 130307766132901) (lf 1130514567211335702) (lf 130307766132901) (lf 130307766132901)) (node (lf 3162411) (lf 1071939182068957206) (lf 3162411) (lf 3162411)))) (node (node (node (lf 106507) (lf 3211615) (lf 828759094365454384) (lf 106507)) (node (lf 26941055131685) (lf 819749698234925100) (lf 26941055131685) (lf 26941055131685)) (node (lf 120410416455883) (lf 1080973870188331080) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175177957) (lf 1103509464403476536) (lf 16175177957) (lf 16175177957))) (node (node (lf 12013707411) (lf 98965375615028) (lf 12013707411) (lf 12013707411)) (node (lf 12550824083) (lf 98964100087860) (lf 12550824083) (lf 12550824083)) (node (lf 117112149942421) (lf 119855224127578) (lf 117112149942421) (lf 117112149942421)) (node (lf 1728691) (lf 7453313342881852227592) (lf 1728691) (lf 1728691))) (node (node (lf 120407194837147) (lf 963856087936139292) (lf 120407194837147) (lf 120407194837147)) (node (lf 1531963) (lf 8634112154473037873206) (lf 1531963) (lf 1531963)) (node (lf 69825364451359) (lf 137998104870924) (lf 69825364451359) (lf 69825364451359)) (node (lf 3178761) (lf 8560199054298754662412) (lf 3178761) (lf 3178761))) (node (node (lf 29140078370853) (lf 1053944574500093992) (lf 29140078370853) (lf 29140078370853)) (node (lf 55531042086981) (lf 963886874261880896) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563847118798886) (lf 1130514567479771162) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391797) (lf 6494001601647080685604) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1138823) (lf 3408193) (lf 8781478931584518651940) (lf 1138823)) (node (lf 1368103) (lf 109959216431144) (lf 1368103) (lf 1368103)) (node (lf 8412670172896167502018) (lf 123153356161088) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 62129454243881) (lf 1103509463061299236) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 7526974222789667537028) (lf 3441003) (lf 8191237175415384080440) (lf 7526974222789667537028)) (node (lf 3288719399) (lf 7896107278036934131756) (lf 3288719399) (lf 3288719399)) (node (lf 121509793849541) (lf 963886876946251860) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507192058031) (lf 138003608223832) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14295474325) (lf 9060728896) (lf 14295474325) (lf 14295474325)) (node (lf 1499191) (lf 1053941276905127988) (lf 1499191) (lf 1499191)) (node (lf 53332287348821) (lf 1080992561886003306) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121032761) (lf 8191020978444014092300) (lf 8121032761) (lf 8121032761))) (node (node (lf 12684861595) (lf 1008892086894460956) (lf 12684861595) (lf 12684861595)) (node (lf 12684992669) (lf 8043699252721969889338) (lf 12684992669) (lf 12684992669)) (node (lf 794719) (lf 1103473178103300116) (lf 794719) (lf 794719)) (node (lf 3326229) (lf 6125057705276382412822) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1409392645) (lf 3260747) (lf 7453313359374526644262) (lf 1409392645)) (node (lf 31338833174565) (lf 1080981565829988392) (lf 31338833174565) (lf 31338833174565)) (node (lf 4899512329) (lf 7896161336625625464904) (lf 4899512329) (lf 4899512329)) (node (lf 108807751488355205487591464) (lf 1130534359494672422) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1695883) (lf 3408249) (lf 1044946171204403274) (lf 1695883)) (node (lf 1450033) (lf 1026915281496997932) (lf 1450033) (lf 1450033)) (node (lf 1513271053890715720) (lf 981902374564741206) (lf 1513271053890715720) (lf 1513271053890715720)) (node (lf 132507192074417) (lf 6493929528659879837704) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14429642899) (lf 125353654681700) (lf 14429642899) (lf 14429642899)) (node (lf 101717107859607) (lf 900819985864589366) (lf 101717107859607) (lf 101717107859607)) (node (lf 1558297154224275482) (lf 1103478674856214536) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 1126034063100707004) (lf 8560027917512914272268) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 1302679) (lf 98960341893160) (lf 1302679) (lf 1302679)) (node (lf 96114251522628260181950494) (lf 1026922978078392378) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15772442787) (lf 1130488178931875862) (lf 15772442787) (lf 15772442787)) (node (lf 3522845) (lf 7453313350578433622038) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1237127) (lf 3490133) (lf 1071953475719790634) (lf 1237127)) (node (lf 57728186064937) (lf 128651317035048) (lf 57728186064937) (lf 57728186064937)) (node (lf 13490487432) (lf 1008916276150272072) (lf 13490487432) (lf 13490487432)) (node (lf 1630361895557480490) (lf 134701986283568) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1187981) (lf 100064886702120) (lf 1187981) (lf 1187981)) (node (lf 1466419) (lf 837768491032854580) (lf 1466419) (lf 1466419)) (node (lf 14698602707) (lf 117656200872022) (lf 14698602707) (lf 14698602707)) (node (lf 2007267) (lf 8781397851398063046664) (lf 2007267) (lf 2007267))) (node (node (lf 101165137297544) (lf 810733699129049116) (lf 101165137297544) (lf 101165137297544)) (node (lf 31339772813353) (lf 918834387998048310) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101305045) (lf 1103512759717183496) (lf 15101305045) (lf 15101305045)) (node (lf 3195139) (lf 8560081960708442816524) (lf 3195139) (lf 3195139))) (node (node (lf 123155906789520) (lf 963870381587218472) (lf 123155906789520) (lf 123155906789520)) (node (lf 680003) (lf 1026930672914726976) (lf 680003) (lf 680003)) (node (lf 9003074085041039229092) (lf 1130531059885998102) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3309867) (lf 6789149501329412243482) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1155211) (lf 3514795) (lf 8191210149419573297200) (lf 1155211)) (node (lf 1351106279510458404) (lf 7527109346167288709164) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 129207314784459) (lf 963882478497087564) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906676909) (lf 1130514569895690302) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161207443) (lf 100064887291958) (lf 14161207443) (lf 14161207443)) (node (lf 1387139475112869924) (lf 918833288083767348) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1098995421161226388) (lf 1026943868799320160) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2007221) (lf 855758701897170952) (lf 2007221) (lf 2007221))) (node (node (lf 120407194820755) (lf 1053928081825726492) (lf 120407194820755) (lf 120407194820755)) (node (lf 32439015923739) (lf 1053942376819408950) (lf 32439015923739) (lf 32439015923739)) (node (lf 12913288357932668993566) (lf 1130507969470382092) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 3293449) (lf 7010456383720266088468) (lf 3293449) (lf 3293449))) (node (node (lf 88253503491431971867082756) (lf 112155286831144) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 112713432342723) (lf 1035944469373550656) (lf 112713432342723) (lf 112713432342723)) (node (lf 131407277777063) (lf 1130531060154433562) (lf 131407277777063) (lf 131407277777063)) (node (lf 3522869) (lf 8560036937906308562980) (lf 3522869) (lf 3522869)))))))
set_option maxRecDepth 524288 in
private def p38780 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x467e39580b5079546760e080cc9c27384c21f8d34a337179c21a48f1838e0f2a0b9c1732306399a3b4c7690f4e04c20b9c8f102e61cc439682bf0521464614f872b015e1e3c3b283c70f960c7c11148f1838223c28c6c23322cf0c7c0984a7da2ce1f1a4acc72b22f923c68c68173050e399c4788d6107922564123825d14fa38fa4acd18d232a38041e4831f02e60a1c7338e57053a46443ae87a10f8e453c71f83471bc225648ccc1b1026146461e4918d02e60a1c73388f11ac2035c39586f10dca1ddc0329191007236f41e58159232f0adc1aa5195833a45ea8c9c03900c946460a58065007236f2478c72b078e057447886f10dca05441aa48f1a31a014c0ae805d11e21cc437886ed0dca1b7415b81e900e608d40ab83170c0e190c10c518f91921f1a8c6c1732317460c749518591961eba749c7310e5a0a52478c72b153d05ce72b88f12306399c13c8d9301be395c8c18e6711e209e46c9807f04ee388c029809d033a38040c7918511e2395c8c18e6704f2364c03f82771c46014c04e80a109260a740e0807b0e5e1cb40b98e931d3614ec75484ab2316141475283dd088210bc416875d0eee213c26182c30d7201b475590e51ac1462e0e0872b0e52166486fc0cb07953a4e249872909463a4c1ec8439043a3aa425b85950b32166c28290de8ec32324416421d836a02bc3c5878f0eba1d944278831098215b421741739cce09e46c981a71b7a03b414e807b02e63a6c10e8ea9036a1d828c4c7af107f232c3c6421d8e5212dc10e41739cce09e46c981a71b7a03b4249807b0e5a1ca439386c7231220fc3b487b302e609a467682c51829462603d83dd08d91d860b787af0ec2461e3c680aea30b460c06d8e66a30707048c0c72b22ff0acc1e5515ba2b61e4a8bec2b7079545ee3958729031302040c451798e5645de0e083caa2eb1cac1e55173838e2a928b8c00300c945be111916d8f4e22a43e6516b826201948b4c7a122cf23243bb516591961e62478c1c10e560f1c1e5913311e20adc1598e3f1cce091411e8e7b1c46458e1b98214a2c3233c458495981d203bc4ac50fb810643ea8afc2fd008607fa8aec7a903ce456e11191598ed61f3a44ec8cd1139455e3e79155815e1dac3c9514d8e561ca48a6421d83b2165210ac215003608728a9c72b22a30cf41e3514f83ce088a8a6c0fb0319452e464878aa2930b248a3c7eb228b1d743c580aea287014404e5133937244b63a489ba958f2aa471149b38e521bbc37289bb136615d428b89b0956f1cac558c0b5016e0f3a557c061056e2aa60f4823291e31cac47883c69543018415b81e904692a7e05a80b707952a763a48a818eaa2a6a53ec33b1cf5255e00e8031042523c647889571d4a11045514959954a38024abc9590c8e255c56749598e5a1ca439386ed0dba17742068403158e2ad44778aa7091e11a474d49578e962b2a478cea511e2072c19e8e7b028a255c4ac8a7d0a4626c41b78a8e94fb26bc1b78a8c92b31cbc37786dd1561255e752872f0e561ca437786dd027a2a947008959153e2a8453e852302ca2a74899895692b31cbc39587290dde1b74294852f155e2a04554816509fa047c4ac4ab1882213ea552c72b0e5229ae040818c91e329ac75286ef0dda1b946f088f11d56182428c850b1562188c4d848f18e9223c455286470ea22b32478c729156e1cac54388f11d4a1cbc37786dd0a5214bc5598aad09fa44d408b818b12ba05947004a6b86760d1c15b8e7b1d4a1c8c75591431bc21cc437886ef0dca1b7428c850b13622a7c1b6852f14d644b455451439bc20184752872d0dde1bb437286dd0c8608d40f485e31c46116c28c8d610a16095c4d843c98e560f1e1e480c7078d4506395872705761ab406483ca900f1bf4205856509f51dce3b98806a26344c440548c583de07c437c47718ee2231289fc14506a944f60b281928fef23343fb513b8dfe0b9c18b5139839e0f2c0658596a26f43f40194801919e200289ac6fd09ae159c899c11f09f944c646787f4a25f1bf4174912d824a0c5a895c4cd09e122d645a86d8a2531eec42dc8c110b521ae43588cf0f6d449e39d86c68eeb1dd4435853ca24b21cc43f8812a247215c890c8cf10d5447e07382d2a23b14fc36c886f118222d21c7c72b071d446e3dd87f991821fe226ac4cd09aa0fec00a882511921d6a88cc6730ab611fc25551178a42445626584eea22700640178420a22307ac886510f8f8e23243f543918e560e5c1c8510d8e560e42885c0b501721652884c00700061104285842f0266441e419910591521e9a881c39505d20c52880c1c30b2943fe05f80c5006543f60f581ed0df143ee25b8490a1f31b0c36582b521ef12ec06650f581f213a2879c561096143c64648874a1df158425a50ed95320e5c5ca50eb818e077a874c7270e562f32873c05d01ca01ca872c05d21c7116c03950e181ce0b6a86fc42f21bb130486dc82d21b3232442750d7822a081401950d5856a1aaa28dc51b0dd214522c9cd510a7635622c7c5930192163a869c211041200ca868c5690e7d220e4668882a19f1bbc3708681219b158439f50cb88d21502663c103030d329637986e90c1a181c15c82329937326c6528523198d326e293852d1935432626d84dd0065431e17283a50701279e1b2836f13cd4316110836304c9) (ReplayFast.packedGroup 6 0x389c1be8b2f07562eb2967c7290e562db41d283ab17754b369668e26968f1ca43958b4718320ec45c552cd838638f4063812f22f238cc0de8de70e521b9439586ef06fa2e5c5c585750a3a2e22965c57114914b26120803b00c94b1e1be83b8a58b459c3f752c3a35601b2960c1e71c914afe282859b0b1d4af63568e66a4db49b46f552bb888a00f403352b982620a9c8e152b7854e0a7472d52b5855e395a959c0d9015d4ac672483251c8d385e73f83251cdd384e06480bb00c61ca43938e1709220f5c1f085111c2610ba957caa91c0d466e06480c7018202ec39487271cfe124401883d70a22466c11d4aa9818e03045544ac7863e031c0608ac6a55b10fc21852ab8bce08d2954c0b5018e1d1c34a92a78d5e0b6a8e5c0c9018e1c9c2ff86aca2d7472c43d87cf0446003c002916aa3971dfc3d491caa37f46fc11452a58d5a1aa4951c6bf0c192db6394872b16da0ea459852139c92032405a80c701761cbc394872d0e4e0b6c93586bf1d12195473f848d24261242950c27505a54a7e1528e48a53b14440994b919cb60cb46e547b1a3921ec25a7cb4f17214a4643d87dea2ab1afc353481b8e4e206c1dc83bd06fa1d1c6ff92911c01206e8aa881aa5370ad43565297a52e380294cc831085d4a5e1be8e56a52b124472e4829917620a241bc81d106d4a4e35f82daa5230ad4947c6bf0d5147c68f880aea3130df4057918902d9436605784c721b21e2a946c2b50d854a2e3cc810ca513390c1be8e5aa34b07a48d252878e923442942c0d10112019c941d1670f0d4a060778130a4ff0df4136527981ce49e293dc72b24f549f6030925ea4f7071c8bf5279837a2a94010802d159a020437886e523060d641588235019a49d416d527780f609b293ac69d24e71cb43614ac985620b4a54bcac90e9e2a5a406c8cd10191f7645487dca4e3215440e8788a4df00dc01d8d6b24db3794935c0e1050e0b4a4bfc97f0eaa26928fcc07f01c20a1c8fc5269a30637aa590cb1f0e922c82933cddd0e8e3782932c2b10465498e37286ef0a254986222914b815e452c03347718ee2217a92fc2b1155149761298de4a497497492f8727249521b6466886ca4bf49743938c34a4bb1d54393925b8e9e348292cc793015d495e6f88acd1ba121664668858a4a70b8c18050e985c60e0a5a7c7270e562d3c92990e8a4ab1ad45e44b7fa29e37a25a7c727169e0e941d88c34969f1c9c5bf83a9169d494e1d58b38a4a31cb4363524f8ea2347a926c2e305fd492e3a48c32a4931d546904acd838a2b32922c0810e521cac922524781021ca43958037007235fc6d7924581ea068c0c5524385ca0ec41c151b181be46c23ccc79911961de2916cde90caa37da560d22d234605cc15f86ed0dca1cb436386b50c222b02920cde7048a37ba2c9c5931a6148fe73a82451c7948f60b485771bf948ee396872709761b2c35452399cea097c7535237897616528e6ce53239a469e0dc91a6a46b1cac0e59233867a0f3a918c0dd23d945ce07a9172a28702d405d9142a45f0274051801d00aa1244255522d857645e2915c95d0e92256a914c2bb22e9489e09880ef01d6366a912c791015d464e137883f815e20fc3ec47d791921f5a540ca81159d35be8c98d6f1aed46460f39190a447079c2f9822aa44317cc114521f91761f2a90cc1311b91484606b80d31a49464e13e82791c0d459e45d877aa2a3091c8c94ac58e5645448d19211243205cc39687290e4e371c8b381af0362379c8bc8081154a4654065802f1d2635cc3638e27092209e435a8e350caa2b12908c07b1c4d459e8d18dc7242205cc151872b22cd487632a8e34a43702bc8e08138a433035c0ae8d38a42303a40779210a42f1ca428285110b3238f290ac0db015d202e467880aa4270f8425a5211a2e6379a907c0c9079d483661987491869482e0ae8d3c8fdb1f643f682ca9adf09dc6b752098be638d2903c8cb0f0948168a382caa4070c7c8a752018be6379a8ffc749179547f62e491618db2458444051fb8e8233c28fcc053013947de46587d8a37f46fc3e551f58d0e33aa8f9c169178547c63c588c90f0547be02a80a0a3db01fc024809ca3731cac3938bc70d0e2f023b7c049009606b23b5c837015e1dbc3ca475d8f8e1f3c3ae876b0eee20d48dc47658eca47ae3c780aea3d3036c151872b0e5246cc6f48d3d0d6a339c5e1816923cf02bc3c5878f0eba1d943bb8831237346e403451e587b2478e05784310f1e478645d8830a3bf395472887231c8d47763e7887b1069345603d82a30e561ca439386b51a2a339c5e1826905961fac3ae878b0f8e02bc8ec81691bcd476e25b8598a3b3079c11251d787ba10d28eac355078d474e1ee91d18a2210d28e7c5f30861453632a83dd0a7611ca566c08122992b063938ac1158a1a3456651cd81d203bc8b98de8a397019400181308fdb232c3f651c991761e928e3c72d0c8a1b128e2c131238702bc8e0c7a5237f22ec3c74769815e03bc3b487908fe31dac3f851bda37637f40dc8dbea37706c40da8ddca373001c21851b7854645228dac6551bad46ce03c807b1bd146c603f81a7228546be46487a0a35b01948d5c0af2297452c3bb51a9815e1e3c3b287a5234f144409c5167815e1e3c3b287a522ce0f1a8d2c2b700c20cec11951a3838225628d0c8a90f65)) (q (ReplayFast.packedGroup 6 0x46cc0d783ad2336498296dc44500cd4b6624984c0a5a737246b48dc32286079496952d5819202d405d87290e4e123404f8d870a763632968c001075a466c1dc81bd236606bc05a80c7018201640288d77257a360a966c3e109214b0605a80c705a54af6057878f117620c43c688cb0fb210fc1ec84310bce08d40f092b5a54209b2957c01b04694ab66ee8db71b1a03bc0c8816ca54706f494ad24b245a380292ec65508e5472e0d781bf0386372472985110e8e14ec2c0519b854e4ad247dc78f117620c41eb8031087e4aac21843b7a57637d21d6c0c90e4e031c35486af0d5a179c00091cb037a46cc0d780bb0e52466c1d68e55054e1114057925d0f1e130c45d84931062123421883dd1d310eb68cd80c90e4e031c35486af0d5a179c0de91b3035e02ec394844b24ba23ec1d68433086214441eb83dd092206fc6eb43ada36606bc06480bb0e521c9c3958831106622ec454878f0f4e02bc1538de9037e130c6e4849301de144424681391c9a0edc1d6853b177523ee05d80c9035e06f48d980c70e4e1ab42f3919b0896497435486af0386394c15384c7015e166c3ca883711f54a3e077813291f71ca421984310a0a0f742c788faa4bb1ca4393885310aa22ec40e88310f2a10c405783d707ba0a9c8fdc4911c99466e0de919b038237c28cdc0c90e4e031c35685e70002472c0d791fb1d0e072c0e784451bbe466c75351fb81921c9c06386ad0bce06bc22591b7038206fc8cd8dd0a36f070c0e08e84a33703bc8ae4ac7a2ce214a1dcc00107722b1c8d18e5aa2bb14440998e65a20e10ca678c6550e862f32599c2a706fa0044009817508d609ca563c1bd23660ee472182a7035e02bc3c788bb1062032405d87290e4e2b1c732844b166610c41eb83dd25292cce06480c70e4e179c2f492bc958f06f41dc8deb0002390c1be91cb1cce1b9439586ef037e070c6e5851d1cc62aa6288874717590ee600080c9018e1cb439383b922ba1aa21dec2610896479a1dcc1bd000246cc39487272346443c1dc81c31be23a247248e85037e37440778b3323350ee60e180012346443c6788ac7037a46cc0d780af0f161e4446488a90fd620641de874725a2394c1be83b9063e2aa48fd8e1c877b06f400091b32346443c0d780af0f2222a440c8cf1077a0c7c1dd878b11921ddc56391b7255e484e01d825300c946de0de8001236606bc1be924b04d22aa492e91b6958f06f400091b3035e395c94b80af0f161e4446488a90fd620641dc8ac723f7094c13b82c899e306f400091a3221e0f4c67848fb819202ec39487271d2e12441eb83e111f533c68d987290e4e070c6f88e891c923a140df8dd101de466c32a853b0e9e33c28cdc1af015e1e3c45d883123360c7c8d451939d0a07346e8515da3961b2a887d2b705423922000c1bf000137568d98de9182b079c40d4b91888a131a5b6cb6d055a0abc7194b6d9c7e0aac74448fba55a3a3a40bc7291c9239343a3853b19d5000600088171b91206e8ab8224902f00046e38817037a36fc03c81af0192031c39382a511f6378435685e7103608943e7887b0f264aca40dc247049e372c40d8dde91f700046e382a5038637740de8dbf0e521c9c47d8dd7166714ec32a91fa91f7205c0de8dbf00f2032405d87290e4e12441eb83e10be6375401e843f086220bc41a88cb10f61d7c3e78015044a03b41258d9702b2373a40dc0c9018e1c9c947481783ce3722000c6f10dca04bc9668b6d17220e8c1968359103600040e1832d055606bc40b928122ba394a40bc0ef065a0aac06480c70e4e2ccc1be87c70452179c3568e570e8e2d523e3c1af0f9e1f2c43d88bb0f52205c09c83bd0aea2d1a000c2ab037a06bc06480c70e4e4b445bf87cf0f8e1f2c43d88c911761e4c3bf87eb102e0ef43a38e010d521abc0008deb01ae0b32000c0c90e4e031c35481bd035e1afc6ff80d908b202bc000806890370cb415581bd035e0324123824f182a4b446f580d911f6206c6f44c15865a070c96a8b33168e2d540b2856f12ce074c5a44b338e521cac5998b3097234b340de92dd1be201e45c882470482093c8c94b91837a4b746f892cd258204bc06381c325b22db496d8c151d1247445c880d7221d47460648727018e1aa435686ed0dca4a8a60ac1bd1be24b043948727055a17cc11287cf10f620d48e88e7f0a7630548bcc6551c91443e14f80c9018e1c9c35686a90bce1abc112910f05992db60de80c716da484c8bc8df0a42701e45b692cd018e4b7c1238241049e45e48c9c1af016a031c9608e5b1c1e3a1c169926b242609d47248d7f054a03448c952df96da4b3496e929f258201e40d780c9018e1c9c06c80af0f1e22ec3e582250bce1ab42f98e88a3a3032405d87290e4e12441eb91d09167233445986d8a5b74b040d7929f25b6088a96ec0c722f14b6e3e7887b0f524a0296cd1791d092db6966812f037a1bc437283a3065a0d645b692d103864b5439589eb25af0ea44eb52d580f20aac0d780b5018e091c1208e631c3a0b4c93582751ca636340f3837d01a220fc13652d384ea09b2968c1c31bf92db61968b6d025e1b9439586ef0ad64b441d485750a3a2cba968c5110ad604bc37286ef0a3a2da2599c72b167a15bc0ea8b32a59b04bc0de80c70de21b9439586ef1bce45e40e183591c6638f4966851d0a22) (q (ReplayFast.packedGroup 6 0x1b1c72e890b8d6a2f421e9c0010e5648a415481b50e560df43a3890d12160eec06680e707a6397210ec01f097905ae1be81b505521d1c1df853b1c6a0cb419183b902a639ba00fc7290e4e087400f808309721234248849307ae0f84747803d087e01e406c816b05360ad415c82bb1cc638f47428247036648ba0b5c0d90e4e1aa435686af0bce130c86d92dc803f087403c872701b2007c065829b056a0ae415d8e631c7a3a14729824703ce06cc956401f843a0004395801f1ca64b4c0d9816aa5a71c9c35685e7043a3a5c000872b25c63a141e792d325cb0f7496e52e38e4e1ab42f380d900f20a9c057878d0f1e232c45d87af0fb220c459992dd888a10c200fc21d1d2e0004395801f02d54b4e18f80d900f220c441988bb11521e3c3d380af054a38f41a392810771007e10e844507ba02e405f80d9003e01e439381b31ca60a9c057878b0f1a1e3c46488cb1176213c3ec88310862179c35386af0986124c2348495092e09c47478d8d23df09d48f7515b81ae03446bd421d843a0aec14d80cb017a14ec394872722b64a8c73f515b843a0ae415a829b019602f429d81b500f21ca4393915b25464b4a917d22f015d4b5642784c2a5a71c9c72e8e3501b2079c12392ad815e206c3c585e711921a943f592678d5e0f4c166515b843a030c933421d80021cbc394872d0e4e456c10e8083091a124401283e1019a037c25a421d843a14ec956515b843a4b4429d81b500f2000439584b91cfe456c1e783b901b20c7c077851124360a748c18e5ca5a3000439583cb1c914ab6000872b24530f2c73f421d8e521c9c96982a725a24b4c15392290a7606d400f80790e4e0ee407780d9015e1e2c3c6878f1192232c45d884f0f5e1f64418816d255a036405f80c5017211144c3821d04d94b4e29d87290e4e3934933808309720094248522980be007c394872724ce0a9c91492d1810612e4951c48d0922124c1eb92a2a45306d403c872701b202bc3c5878f119222ec427883124524ab635486ad0d5e179c955c0d9088a131c2b68432a45301e429d80d9036a02bc3c788bb10621e3446587d90f5e1e2c464884f0eee017c05f80b9088a261c136821d02da467e0018066930f078400981e708624aac71a421d831e1cbc3968275043a0274051805509550876397872d0e5612c46c38087174615bc260401f803e48a20b5c3cb1d09025e01280cc803f01e43948727003e020c25c848d0922124c1eb80970536087204bc72d0e4e007c041872909721234397849107c212d41eb80250926467c0b5816900021aa435680cd0bce038404b86cb0c8a261c8aecdc9088a457200fc01f0a7600043958e7f23f70aec1e5401f8a761ca4393837d255a007c01280c523f5467e8cf9229a57a3a140009228a57b0df4729519f82d214ec02f92ad233e01e4394872722b6020c25c848d0922124c1eb92bd259b0a6c95152bd8e5a1c9c03c81690a76456c041872909721234397849107c212d41eb849300be000435480cd0d5a038404b86cb0c8a261e0b28445254609ac4c3515b80021cac73f82bb246a03641e78e6f063e0d1c71a82a503ce092c8ad80aea33f017c0008e4d010612e472482bb233e0332956c37d24cf14ec000872f0e521cb43938e4d010612e4246849109260f5c1f084b524ce4a8e03c821d81b2111410e526785360a8406680e11c8548be3c791cba2ce01a2000c0d9000146de75485111bc1464e37786e50a3a1ca47248dc91ca6395c288874719812aa63958aa8a29b14445d4514386fa05d2711c16f02e203bc1be8dd09b87001c0334d838f2a02ba678c37d0e4e1cac67843b99bba14ec6eb43ada336370a000c1bd236606bc1d680011c0237a495182a9015d00066c183b9075a1ca437287270dde07040e191b71c923a240008dd10a3a144473f86550a7632f26e1ce4905523a226c1c3b9075a06f48d981af025e072c8c98e491d120aa4057878d119620ec000914d1cfd00060de8001236606bc1dc83ad1d12392415480af0192031c06080bb0e521c9c47dc49111f60f8473e43b9875a0ee40de8001236606bc06083a3233602bc3c6878f0f22232c45d88a90f5e1f644188879254606fc0e18e131b06388c0b692e5001e03b4077826d1b2e09d497191b11b8609ec6b44e23838606fc0de80c901761ca4393929706fa472c6e48e531c9a1114288849107ae10ba709d1b30e521cac7098bbb02ea03bc9334e13a52e0df46e48e530e8e14442c04d83831e06f400091b3035e0eb48cd80af2546070c0df8791115220643c788bb10621e3446587d90f5e0ee4060816525ca360c7119143255a48bc13a826d1c2607946e1522f819202d405d872f0e521cb4393922ea55b1bbc372851d0e564ab46c98aa91ad1450e8cd91f924be4ab46c9831f0e8e0efa711c6ef0dca1474395808503224ab46de8aa91b2d360e06080c7016a06bc00081bd23660ee41d6919b015e4a8c0df81c325ca4af43c788bb10621e3446587d90746032405d872f0e521cb439392e325ba4b4496992d51c2609d48a18d83259a12c2709c1bd236609b413881e51c46387432a8e12a5bb00dc96e52e58dde1b9428e872b1cae37245548e52a5c71bc4372925f02b20d4a951c3ad000206f406480c7018202ec39487272546124447d83e11be94b86249848ca5bf00ec03352dd837a) (ReplayFast.packedGroup 6 0x46f40658a5e972314e470e82a700f206cc057878f11761f2c3c588c90fd6007c39390dd1d3638d472e84bb048e47642f392670d4914e670e82a700f206cc057878b1192213c00f80010e521c9c29c82b1237a3a6c25d86a90b2a1abc2cd8b90a37b018470e82a700f206cc057878f117620c43c688cb0fb21ebc3c588c9109e0df400f80010e521c9c3958b33088a4b94725842f0bce124c23484970a0a4abc48382710b3209d405c84bb0142364a29cc01f0dda1b9439390dd1d3612ec29c50dd9c3a0a9c03c81b3015e1e3c45d88310f1a232c3ec87af0f162324427837d003e2ccc0008729088a392c21784690a0a09cc2cc81e7097638fa725c729088a10bc95f84c09c3b007c70e8729000212dc2ca859b01061c9c24883e107ae12342498e4b247e10fc86e4e1d9c3a0abc0d9801f00f202bc3c5878f119222ec4278831237a48f6726872907ba48fc91e8e430d6a111426392bf085d48fe000872914bf16642828a5ea47b0ac41ee87290172111421785050b1e166c95384c6a37b3874747c2af00f206cc057878f117620c47268e270be64b9270ec01f1cae00043948727097616542cd8e8f05721aa435686af0bfe387472a882d089623248c8c84f098d3a3e4fa91531d1d4606123916b865a45aa8a9c2a1055638aa747c1b300f202bc3c788bb106238763948001097616642828e4d07ba297e222842e93eb12ec40cc6ed0dca1c9c29cc2b525490efe077816b865a486a00fc6ed0dca1cac00f816b1d5214e48c080d9077a3a141df91bb02d2460c8a98e63234648fc71e86110be627d21dfcea9055201e4000872b015e1e3c45d87a5077e38f415b83cf063e0d1c9408ddc877f0aa403c81e70be217cc52f881a877b036403c81b306fa3aa41548445015e1e2c3c788c911761ddc4189191077e398c1de85ed8e5a1c9c39586b50d8e2f443468bc8877b02bc3c788bb10621e3446587d923ce10c41de825300260f647538e1d04da3a3c0f485d900b609d410b43bf888a3aa415480af0f1623243bb878f117620c48c880610f2222a440c878d11961f6442782b10bda4b742f382350472078418f82730d1a0efa2f6c2b10552020c394872707ae004c248848f04e602e424985ed0d0e130a8c8cea91c7a17cc6e1cdc3086146060b58e5294bf091c731453981b214e24fbce3d1d521bb437287270e561da630887658be62f0229cc01f02d63aa474b807902c2000439585391d0a394c15486550eca38f415b83cf063e0d1c8de876907711d960b58e5300f20584393872b0be2398c1238a5f232248f44fb45f18002460229cc01f02d63aa46788e5282d703640b543bb8eca1ad4744869282d7007c29c816b0be20eec966890a9d13020c3948727088a48d43428e88a46b111404187290e4e48d2966c079036a0aa4057878b1192213c3c788bb1062020c3948727088a1acc744c4c7098615b4249842f07ae123a1ddc1b500f20df406c8e8905620a9c05783bb0f161e3c3a388c91176213c41892cc9d13036415380af0f161e3c46488bb109e20c474483bb0e8e4b36393872b179a1ca4041872d0d8e2f443428445246b4b7421983d70ada4b6424743bb854e02bc3c888a910321e3c45d88310f162324427872d0e56399c3b286c707762f4416389fa9d1302bc3c888a910321e3c45d88310f16232442780610eca0efc18f8e890bce08e2744c0af0f1e22ec418878b1192213c04187290e4e4b7495583d70d5e124405c82da8be305ac74480830e521c9c2f84e8981b2007c03c81b50a723a2448582a9015e1e3c45d88310f162324427816b0eca01e40da82a9015e48d4951c0010e56498e1e58e32a46b1e4c43d88ab05524ba28e6c31f079d3a2600f816b0a7206d403c837d054e3a2406c80af0f16232442791cca4430f8407084b4a39b1d1c39586e50dda18445e387270e562f343428445098e15b49318bac9d13036471f82a70dca1bb430880af0f161e3c3c888c9117622a4427883110321d947444097812e12423b2c4450ec93a263958bc7077e08844fd476581061ca439385750ade10bc26083d70926123a29cc0010e5614e43b2917d1c91242e0b98e888ecb14e400f81b500f2395c7138e49055a473406c87651215473600f8e571c4e0ab40b580830e521c9c06592a292171f2c3d282ad00021cac1e7831f244247341258dc9246a391a29cc16b01061ca439385390be3032c24883d7091a124c966453982d6007c06c92eb2336020c29c853b0e521c9c1bd80b925450dee2228079036a466c057878b1192213c72b87470e5a1cac1bd85ed0d8e242c72145ed8e562e7439682db0d861914977437b888a01e40da919b015e1e4c43d88ab0f1623244278e570e8e1cb4393837b25ce179c2f685f10db222dc45788a125de1b1c72186b50cbe347a977c06101061ca439382350062123c24982db0d5e130a975c01f25d6395a976c03701194bae3a3801f00f206d41d18b6d015e1e4c43d88ab1c4e4ba62f992e78d661a52969c35907a7054c1a8421d9d361bb4372872b07a505ae00f853b036a01e406c821d053602bc3c888a9103239340b58e7f056e0acc71a8e5d255b091c8c8416b8a763a6c396872b06fa1d1c0b582b1255905ae29d816b1d350f4e3089209178d087629d80d9003e3a6c0da8079043a393415480af0f2222a440c83d2a55b)))) (q (q (ReplayFast.packedGroup 6 0x165440c85050b36242c39486ed0dca1c9c2228e390be618444168ceb19ca23243439190a59b007c03c84bb096e242c73f85f307ba4b94709882f257f232c41d4e8f87a63a3c40c8b6d0e5200042cc8505103201e40d980af0f1e22ec4188e38a57b020c2464e39888a38e2747c3d309762db422284bb096e01e40d980af0f1a232c3d7878b11921ddc00f92a71d1e395a953c37d233f467c0ba529f815e1e2c464877700d2001440d4ea585a20332709d25d1c9136862cf857c8b031d1c2c043d3803e01e439486ed0dca1c9c2228da110322db430883d31d0a38cc48581b50be602bc6758ce50f161e3c34388c91176213c41884c70ae238e21e9cda110322db4222801f00f2058400087290de21b9439381b3015e1e343c78791119622ec45487af106221e471c85051d4a020c2488025005e384c1e981489d4b1e3c45d88310f1a232c41d86e50dda184400f8079253e4b7475292090be649747134ea59d52141c752529f8e520f742168e971d361d1c6754e39885e10cc1eb83dd239a482474d4da1888a007c03c87290dda1b943938da11d0a38cc0da8e3912162db430885f3015e33ac672878b0f1e1a1c46488bb109e20c42638571086538e606580790e4e12e473f8e3925ca179c2f586a70d7e3a1a71cc83111761e3c94f80ae9b43111403c81b31c722db4057878b0f1e232445d877710624a9c0a58067000e00e496e8dbd0be63682953c079036602bc3c888a910f21e3446587af003e0584709468b888a1a2a71cc1b300f24a9c95e80af055638f42838e38a57b4a9c25c80cb088a007c03187290e4e1cac3c5878d0f1e232446588bb109e1ebc4188b3325ba179c35386af0d7e131c2318b9918b615c495e52a7897206cc222807924ce02bc952c2a725470aac71352678f1a1e3c46588bb0f5e20c4599842e97832f042f58e3d0a22371a5e0cea70a22377a599c1b3003e01e400883dd02ea0df4726401f81b2007a3cac0af238204ca345c067090f001c217421d8e5a1c9c599401f8d161ca400f8001178216542cd85990a0a087403c8445090e46e448591a31c92396c15486b5098e214c42a88bb103a20c43ca8433015e05a42f651b985724a8a243c4450d161ca400f8001178216542cd85990a0a087403c91ff121648fc8dc8169015e297c24351b98dca1bb43089267237147fe22292a305360aec7248e331cb6079c12391ff085e0f5c1ee91cd1cfd47fe393882d106a232443d884f0f9e131c11286af0bce1a925e4c347079d1a2e5e480010e52007c5e085950a7208748ff821d1782007c39480010b3214142ca859b17920ac422292a3121601e4393872b07ba10bc4168831119222ec427878f098e130424b84690d1602bc0b48907128b039c5e8468b8e4e0aa43458d77128a03845e852a38e4e1aa435686af24c7179c68f51cd8e521c9c5e6c08309212f2610e8bc11032242c5e485f3230638ca5e4cbc1003e1ca400085990a0a16542cd821d1032242c2228bc9090e1b94376861100f22f348dc51bd8be6389a8dcd1b91a3f10cc86d84c6890f1ca4393878b0f1e232445d884f10621304217843309260f5c24392089793111410e8bc11032242c37286ed0c221ca400f80010b2a166c2cc850500f20f74217882d1062232445d884f0f1e131c260846917922f360b480af05360ab49514bc98d5e1c9c3958bcd0d122f0a5e0c21d003e12ec48584b700f21cb4393872b088a46f415491cd0d8e2f048d18e7f1cb6195435a8bc91a3e05a4057878b1192213c914c74d098d345672e8e352412091c68a4a5f8f1e22ec418878b1192213c222872907ba4b9421785f30a0a38ac2c786b514bd473610e801f096e47348ffd1831cfd47368e6821d003e12ec48591bd0e4e1cac32a91ff1799473600f84b701960874000872b245201e410e801f0976242c8de82a902d202bc3c788bb10621e2c464884f088a1ca41ee842f0a0a163c2cd86b3098d2f0610e801f237a12dc06580010e564734914801f09761b943768611043a242c06580010e4e1cac32a8bc10be6498a8e6c21d003e12ec48591bd055212dc065807900021cac0b480af0f1e22ec41887cb2546079c2f992e50456473473f52678be617b47154bc38e5646e45e1523f85460ab471551e980c6390c71382470be647a28dec21d01964b4286ec4b71c99392e01b83dd092e022c3c387851176232c41888511c95387619686551671087606c821c97a3018415880cc843b1ca400f821d096e020c393849107ae12342498e1d054e06cc03c80af0f161e3c46488bb109e20c4725498788a2130229cc0830e521c9c24883e1004a123439682b1019a038487743bf836601e41df421d9c3a0a9c03c81b3015e1e3c45d88310f1a232c3ec878b1192213c1be801f00021ca429c821d0b321654282859b088a10bc219801304e61a14263421d9c3a0a9c03c81b3015e1e3446587d90a7233c410e80610d061e3c45d883106fa1cb439580cb088a261c13682751722397436386b50e862f425c8c0b901960b4a52fc59b098d087629c86831c3a0a9c03c81b3015e1e3c45d87cb06fa1bb4372872b0c2233c471a821d2412079c11583ab171d14e600f872d0e4e14e45c88a5f1d3612ec599c2b90d521ab42ff86ca94bf38741538079036602bc3c788bb10621e3446587d90f5e007c00087291666) (q (ReplayFast.packedGroup 6 0x3c03482c304d9160639487270e564a247338bb517761a1c5db43bd8e5a1b1c39487271c92390c72b86b519ea33b43a3868d1ca64b9486e417184d6032c000872b097605c43da8bc9237505c606580010e560f2c0b843b39cc614446e54171897212ec13580b90196031405f844502c6007c03c872707664adc057878b0f1a2ccc46488cb0bce213c3d786a7255e1abc26384c309260ef474b8e85092e0df46c68171031e027a1dec4450b3a4b9c74143b3897212ec222816300f2392472983b31c8509ae0b1801f02c21ca437686e50e5a1c9c1de86c70c2209ac0d981b512160f4c35a8e2b1cc6390c2f984b719ca195468a43d38e521c9c67a8ced0d1a339a135c163077a160439686c70196007c03c80010e521cac05783d30f1e22ec3e5826b079e05cc18f92231c562b1435a8e2f04ba2912135c163077a16041e98079015e1b9437686110e5a1b1c222801f04d61dec47d8e3d1c6638fc25b837d14be48245e1477b8dca1bb430887290e5638ac9448e670be62eca135c1630b02007c3bd88fb1c6609ac71f48fb80f202bc3c688cb0f5e1e2c4648777003e0584123929f00d217cc001890b252e05d23bdce5b04d6399a2c0cb6d247e05ca1e9c16302c211141de86e50dda184439686c723d2395a1dec0cb00021cac25d83bd07961ed21dec72b019600041e584bb02c6007c394872b077a38f47318e85048e394c1be89f0877b11141e983bc8a73167c26343d3897202e406580bf088a058c03c8727256e02bc3c58b331192179c42786a70d5e131c26192e7092638cc73f8e5b092e125412392051afe47bc73e43bd8972058c03c8e431c920ece15080af24ce141c728426b8e521cac1be87471775058e1e982b100c2007c03c80010e521cac13583b30366460c07387b5019a01fc04189051afe39fc0b18e4a87671dec13583d3003e01e40008729088a0ecc47d83ad015e1e34465883b077a39244858e851336165429c8e7e877b1e3c45d88310f1a232c41d87af07a6007c03c80010e520ef42cc85950a0a14e421785810022450a1dec01f00f23aa472983bd13363a5a47dc44507a60ac439386a90d7e2e6447d8e849733111400087290b321654282859b237123ee00f80630e521c9c3958e5325c60df45cc8e96876709ac1e982b100c2007c03c87290e4e0ecc1d680af0f1a232c41d8baf1c92242c4cd8e7f010623ea5d7c26b07a60ac4030801f02c20004394872b01ce033448289390e8e4a5a1d9c26b07a60ac4030801f00021cbc394872d0766039c066807f010635fc2588e7f1253125c49443b387a60ac413587270d5a179c030801f00f20004394872b01ce0334041890512722ccc1d980ae973324145cc848d09220ffc230426b87a60ac4000872b079609aa4cdc3dd24b91dee1e98001056245d21bdc7290e562eec5d78571175109ae135801f00f21ca4393872b088a0dec0d987b51c92242c25b8e7f07ba19547098bb5107a058c45d8e4b13361dec6bf81a71b5e21d601c806686f709ac1d6801f00f202bc1bd878d119620ec43a8e85121612dc73f83dd1c2521d61e9826b075a01e4057878d11961f643d7837b01720ac400f887506fa05d400792b490eb394c25b85818f1e22ec418878b1192213c91e8e5686f7111413583d30562018400f8079000202bc3c5878f119222ec3bb883106f6242c2c088751cd632f42f3823503d2383c01d825700d132f6057878f117620c43c588c90eee11146e145818ad61ca437287270dde14746e88511197a10cc3468cc086f701e4057878d11961ebc3c588c90eee15ac25e84450172007c9538791115221e423383d30562007c72b85810a1a0dea43ac2b100c20cfc9328239005a179c0a48505086509ae25d826b0f6b06cc0da8e8484d712ec03c8ea7015e4b3403c8ea7015e388c22284b907a60ac439387b5054e39fc73583dd04d61a9c35f8e8704c64b44464882d085e141c741426b87ba0a9c222801f00f2179c2ff92e51d0e20b441782631192232c3bb87af107601a4239800304d605d23dac3d300f23a9c057801f1c46111425c82b10e521c9c7248e4d1c8e0f7497586a70d5e1afc72a82630f6a01b43bb88c9105a4b2a3dac079098e214c42a884f11762074464877b0f6a21d4034857d00060ecc0ba52eb888a179c2ff92e51caa20b413192e991924b463bb806c9d4f388c22284b909760f4c158801f00f21c9c3c5878d1666232446585e70eee213c3d786a70d5e1afc26392d11d0a394c73a8ea706fa098c0ba800300d14b4639384b91666179c35386bf0f1e22ec4188445003e1ca496892e71cfe3a1c73583dd04c64b2e965842ea5cf007c394872b24ce0df42b88bbaa5a31c9c25c8b330bce1a9c35f8445003e1ca47248e471caa499c13192ca9c4712e425d80b907a60ac4030801f00f21b943778e23015e0b6c34e86bf047208d419f81e90a3a4b3439492e7054e374474392d11c1d4b9e3948e551b92381c968c51104b628da711c3d3088a0ac4030801f00f20004393878b0f1a1e3c59988c9119622ec2f3884f0f5e1e9435382390d5e0c7c19f84c70b36077c0c792811c463722966ce85054e394a599c78f117620c43c688cb0f5e4b9496e8b331cfd0f4e000872b22fe0f4a8dfd1bf015d4646152914e9d1f0df43a28bba87a73a3c71983d3003e000439492cd0b32) (ReplayFast.packedGroup 6 0x1ca437886e50e5603645d98081159a06341ac80e911f624dc03d80af0f1e22ec41887a51c720dec28891b49767036400f8e011bce37dc2f9888e97331ca43958b989753007c94a4b4780f6486a47dc6e50dda1844729892911f50dee6f0837b1c7d1e467268e271b9201f419680af238248620b5c0cb018a02fc235924b00021ca43958791159a063401680f52336023c11a85e702d612dc3d38a45888a03644478e4d1b6601ec01c914a82d711ac3c88acd011e0314394872b017e00040c6802d019608d4932831f0bce466c22280d9003e24140b5919300f602bc3c5878f119222ec3bb88311b8505ae25e801f120a1cac05f872900021e440c6919b01d22b3406c816b00f602bc3c5878f119222ec42788310f4a48d40988ddc82d71cac05f872900021e440c6801f120a2b34074915d1ca5023e39580bf0e5200040c680e9159a492c04784b702d61e9e0db8de11bae0f4e32a8dc882d7466c06c924b02d624a403d80af0f1e22ec3d283d30be637841bdc32d026105ae06c888f1c6a39343d38dd6811f2b3437886e506b21bb4308872b0e4e02fc3948001031a466c074802f22f6063c22280d9003e492c3778905097a14742478493126e05ac8c9807b015e1e2c4648783109e130c260859b06f609a40478a450d0a2cce8ca8d92948b1ca46758571197524de00f89052336394c71e8ddd0f4f01ec19691c482d7466c22280d924961e9c494807b015e1e2c3c788c91176213c41884c11d1215b46f0816b1c7d24a68de8e568f4f1b9437686112336036447d807b0f4d23ee72b8e271b921d1c1968b7a8f23036400f924b1c020abc8d9922d096e24146fe80af0e8e1e2c3c78791119222ec454884f106221e47448da08f4f02bc3c5878f119222ec4278831246911ae00f80010e521cac15a80d908d637c4040818d0042291400f92571be2491c25c84bb1cfe3a141ee8b3288d71e9c235801f125223ec40c49298e5e1ca4396808100fe020c6b584b1125237da47dc00112891e9e00f84bb120a12e405f846b01b2000439486e50e561bbc3d38e4d1bee3a5c03d82a7159a06346eb851d01d214446608ba90762486a3d3c937003e12ec48280c5017e036415a80010e521cac47d8acd031a00b407482350bce4b944478833054e22a47298dc90f4e4a7247dc07d088a007c25d890501b20ad415f87271bd20a9c47d888f015e125c2f3878b1ad61a9c46486bf0eee37fc937926d04b601a249bc01f0976241425c80bf01b20004394872b126e38d47268df71d2e0aac03d8b46926f007c25d8905126e2b3495283dd00fa111406c82b50e4e223c05785e70f1e1a9c45d86bf10622f042174937803e12ec48280d9056a1c9c6f382ab111e179c2f586a70d7e37fa235c0d9056a007c00087290e5624dc6f88081031a0084522801f24ae37c4923924b097212ec73f846b1d092e66040818d0042291607380cc926f1c9c15a80d917661aa435786ad0bce2914153807b003e1ca422288191732241405789370f161e3c46488bb109e20c495584c31bfa3a5c249808109192ece00f84bb120a12e405f8a45054e01ec15a80af0f1e22ec3d2801f00021ca439589371bee3a5c566818d1bae03a494e4baf803e12ec48284b9017e0004394872b126e37dc74b8e35168f2b340c68dd701d20cb48d44a45803e000406c8a451bd202044a2801f1bd22b346e487290e560204000818d01ea369401c924b097212ec7268e5308d711ac599c4450a22019c562c42f14bf1d843bb4a459032036400f84b90976389c726890505560ad449bd24b08d223ea482c1b7037637745668dfc91f701f42228727111e02bc2f3878b0d4e232435792d4911f01f43b592e4803f036400f483b9c66242c39486ed0dca1c9c30885f319c91dee9678b468b0314142cc43d3a43a38fa135c37d065a2cc20b8c7290d6a1d1c67a41639166223a00fc163003e1ca437686e50e5a1c9c13586c702e2468c0b98611077a0f4c71585f323ea33920b8c1630e5a09ac3638171088a007c00087290b021dec0d987b5121616642ca86b5077a14142cd92628ef709ac1d6801f02c61cb4363858102e2111403c87290e4e02bc3c5878d1192232c427883b0ef6242c72486b5133624dc26192e11cfd1dee13583ad00f202bc3c688cb0fb21ebc3c588c9109e1ddc00f81630e5a1b1c2c08171088a000447d837d0ef523ee3948e570d6a33d426387470b36165472943bd8d6a0f4a135c171088a058c00f87290e5a1c9c13582bb0d521ab4365864518b61d2462c426b82c605c410e80010e5209ac0d987b50b321654282859b23fd09ae222816300f209ac95b80af0f161e3446488cb0eee1ebc1de88fb06fa38cc123806c91f7007c03c919e877b01e40b192b7015e1e3446587af0f1623243bb801f2512467a135c16304d60ef48a9829f1c650ef61358171088a01e4057878f11761f2c3c688cb0f5e1e2c46487eb0eee007c3938e271c92091c94f80690bce000c00286a502ea088c35783a5059909ae0b18e4282e3058c00f87290e5a1c9c135817123461b1c2c083bd03661ed44858e49096e1ad473f865519d90ef600f816304d605c48d1872d0d8e16041d6844500f21ca4057878b0f1a1e3c46488cb11761ddc42787af0fb220c41de877b06fa242c35a922919e91dee00f80790e521cac0ba8bb70006))) (q (ReplayFast.packedGroup 6 0x437686e50e4e1cac69c8d491aa235841be86550ed10dee40c800106f60544698437b897600041dd837b02a235621ddc00102a235421bdc17102a214ec00087290e563a3c6a441718002054469e416b9cae1bb437286111252205a047c08f054e0a94719408fa546392200fce35064639ba000c72b0002023c8be808f00021ca4393872b06f6020c00f818d005e437c248401f803e37a40b5801f1bd6379c1238171015202b404783bb02e648048ec84450eb90dee394872b06f60204000818d003200b40b5808f24960eec0b9832f232a3a4c5608d6f04260bec246865504f2361a246c7290e560204000818d01d245ec0c7808f22e605ac0b880a91b4a206c01c928a876f22a43ce437b811e000439591fb175105c604780d9091a05c404180010e521c9c395837b031a00bc24880cb076d0dee0b8816b011e007c6f38deb048e0a7c1bd81730be637520b8c08f02e21236000895882e3023c0b8848d24f624da246c0d7011e007c9344171811e0004395817105360f2a1ddc72b000247ec047417182e201ec03e8e4c82e3492c0b5808f02e20edc15d832f02e602bc3c588c90eee206c32a92ad1c690ede39580010796023a0b8c16b003e37ac6f38247003e37dc03e808f00021cac057878f175237a445d82bb0f96480c1e7416b8be2023e00f80010e521c9c395816b011e37c472d92570102063449b802f02e239fc248848f097212dc2498e49075a242c742807b03722a940574171803e023c92b8df10e521cac0408001031a03a4010802d02d624dc925807d02e238cc724846b0caa242c15c832903723a141d9c4bb04390ca6057878f11761e948c6417180fa007c0478df10e521cac0408001031a03d46d7917b031e05ac49b92471cb645443bc88cb0f0a46546bf84970115023e0b5801f00021ca439383290106023c23587a702e202a448284b70b32473424689410a0a0f5c2498acd1bd63804222842f148a20b20b8c7270e52020c00086e50e561bbc1db817122f6063449b802f01ea124424784b7092614741d983bb154a02bc03d8077232a35da552c78b148b2324427844511f71ad426143bb9cae29146de43b3831e492c7318dcb076636a47218e670e8e2aa401c807b088a09a49428ab3013635ea0b8c01f00021ca46f58dbf2366035c057878b0f1e1e4c46488bb10f6213c41888ab02e247341eb83e11bea10fc21785050a2216646fe43b7803e2b346f591b301ae02bc3c5878f0f26232445d887b0eee213c41888ab02e247341f083b682e3007c7008deb01ae1cb425b86c71bfa0eec0b847a789720872047c729065205ac00f8001011e02a448284b70b3247344a0850507ae0f845668df51bd6379c222803d048e2b14034408f82d60ca48a9837b0e4e1ca404180010e561e9c0c6802f011e12423d3d15306f6007c7008deb1bce480406b82471ba90dee00f80010972473401783e1154a37d46f58de7236600f421f80d7048e48ba194c32902d6492c5d48acd126e1e9c5d487290e560204000818d01ea466c47d837b1c9a36cc522c07b007249821bdd19b00fa02bc3c588c90eee492c394872b010200040c680f522f6063c1bd8e4b0caa2cca47dcba90e521cac0408001031a03a4566924b11f601f4057878f11761e941e98a450caa46dc0994a45a53a394a1e9c3d31bc123ee7268dd71d2e01ec2888794865f397472186551ccd0ca6194816b043a0ca41978acd128205ac49b915311f6397471a91811bad250600f80010e521b943778791120924de000919522b523ee1ee807d22a61ca43958081000206340748acd015e1e2c3c6878f1192232c45d87770ebe1e943e5881b11f6371c90b813291f71ca439580810002063407a80e9159a079c00a80391b52365c123832d229d206e394872b010200040c680f51c8636948a88e268f2314642cc432f865205ac00f8df7043a0f740b5801f1bd6035c6f38247065e37ec39480010b321414224842f099f4ba4416432f803e379c1238de903ce01f415080d724961ca4393872b120a02bc40d878b0f1e179c46488bb0d4a1fac42787cb0d5e0b2c166822304d20eac22284c308d22eea194c16b0e56032c05f872900020ca40c6802d08d603d400f84bb120a031419782350bce2912235d2b7221e390a1bdc0d91b4a00e496d432f82d6454c00f84bb120a036439580cb017e1ca40008329031a2b34074879100f61bc43728359175e1dea194c01f0976241406c80cb0e4e37ac6fb8dfd054201f44478445015e179c3c586a711921abc42784c70b3a37ea0b5c01f2496000439487270e5611ac0b58df124ae242c040818d248e00bc194807b0552195473f8491096e036474284450372452a194ce4902d711ac000872f0e521cb4393816b06520ac45cc8ba901061234248922117a10ca62358b6d02d6007c00087290e4e0dec2cc850511f6020c2468491092600bc1eb83e1154a37d47008de7240200f421f8435105a20bc41a88c9119621ec412875f0f9e0ff41fd801f249616ac8d98de903ce47649118015049e09041978329099e47f247dc16b0e5200041bd859908d61b943778ba9159a14621bdc6e508d61bb43088b6d02d6007c00087290e4e24141bd8083092200bc1eb83e1154a37d47008dfd240210fc3a38431128220c445d878f25650dee235801f120a2db40b5924b0002) (q (ReplayFast.packedGroup 6 0x20c421885e70d5a12ec2c989f10c362ec23e7c2b10e4e17fc8aa47cb8002039c39787290e5a1cac69284b1092e240c5cf8593038612ec5e847c7803e000469e82b100c21bc437286ef02a237240ae92b11ca214641a9850b04722d9c2ff91de8f5f04f4082479183d2085a3c7c1430a311316072848d85620b6a135c44323c5031641f8272803f031400f8df71bd60004698807d1be2454c1359215036e05446df426b800234c43c788bb0f9605746f38df11bde49041918b7e82d700040ae8d30803f0314000872d00f2007c6a48e7f1c66396c14f816b0d8e09ac90a826d0f1e1234735426b921638cc37686e50c220ef42f98169178505ae7198e5b053e00046a480790f220574735824502d606c43d7416b8e5212ec0e185950b36036c0008d4901c648543c5878f119222ec427883102d6481426281d904ea125c13547919cb638cc13687911cd51ebe0a88dd08f231ed40008d49053e01e490a878f091b22ec3d281511ba203bc193813084db00040ae8d4884530174114426ba3da35fa114c04d00e505ae25d87290e4e1abc35486a5018e179c2cc850523ad007e03c80c5000206cc8a9816b1aa2397406d80af0f1e22ec3d2815102ba375c00f928082e305c41d48b5e82d703140b5826d0de21b94114848d06a21d941358e268ecb1c9c395837d0ec909ae1358e46891b1cb4363848d04db454c0d980791cce38fc06d80af0f1a232c3d787d90002358407181b300f2395c94b81e704da09d413c8d9323da46c40c787cf1b7912360ae837b80021c9c3958d3d06fa195492a426b87a20c8c135432f8e4e1cac1979289169d09ae3a18b548453390c6788e6682d706cc37886e50e4e05ac06380c90d5a179c1148e351c9a06fc0e183591bae0dec74b42298e4e05ac06480c70d521ab405a80c1018a1bc4372872d037e070c1ac848d045220541354229838606fc2f380b50182454c0008d3d1c86389c7298dc9102e14ec077832d1caa4b3c3e38249045112360628791091a09aa40bc0490fbd205602486cb0fbf1914039416b818a000437886e50e5605ac6a88e5d1c9a0df40ae83511cde007c3cec3d1164d1e46729853b0f221e4e000920a8ed305541ac416b818a454c0d980790e521bc4372872b02d61da47138e2b01b60df43c984bb0b2a1e7440d827502ba0d4471783d122922c9c1b38b948f3b38ac71387310e5e1cb43958295096235cc24b827914fd1e4e3ce8e3c8ed303140b59153036601e439487690976165440c881706fa079c40d8275102a09b43ef887b0f26485240dc0e303b247b240ac1e706fa454c0d980790de21b94395827504da05743ed87d906a2396445d88cb06461f2c40a92c7229e0dbc59d481789761ca42cc850522a606cc03c8e43102e394240cc4bb0e52166428291530e621cbc3968295096220640d98079103635ec6c4881781b6205a40dc37d0e56035424b83bf14fe09e40a88dca903312ec39485990a0a454c0d980791c8635dc72880d3102f02bc3c788bb07ba110494c4769a2a606cc246876906fa079c3ce80e300f2398c06d80af0f1a232c3d787d904da09d48f691b1031e36dc3e7c0ed02d91da63ce8e52891b1cc4397872d052a12c4246837d0ed236343cec53b02ba1e4637886e506a21dea3b4c7290e56125c53f8b9f04f214ec731448d8e521bc4372872b1aee394c29d8497173e32141d8815d06a22d6a0b5d153036601e40008d391a7a350406d837d03ce02bc3c688cb0f5e1f64136827504f209dc6928d3500fe014c8d880df1a520274076818f02d90316062816b23a24a521bdc32d01de0aac394872b06fa079c5988b3d045615d41bd87ce82e31ca4393872b16722cc42348b2a82d70314064881902d639fc48591790192206441d853b03863a120b5c6e5018a032440c86ed0c221bc4395816b1c6a3a6c90481bf06b2375c1968b3716f60ea45a6416b818a070c0b880c501922064246816b1ca51d1628880d524350eee8f8808c86f721ec3d48138818b0eec1bd86f10dca05c41ac80010dda1c9c30880c51a9239fc719890b1ba217cc32a8b77064e057473540c58dca0dec376861107764a54378817106b21cac1be80c51c6a375c74d9209065a2cda062c3bb06f64a5437886e502e20d6424680c50e521b9437787908be325941d5896c818b0df42f887290e561d140628b308e8b1b9437686110e4e1cac3a28e3f0ecb19545a747458e4e1cac1968de107a61d92062c0b9018a1b9437686110e5e1cb4393872b16722cdc32a84691c7e2cac2f584b109563aac02490e28be30004393872b1a7234b470e8d60891b0df437886e506b21dec29d848d1d510eee1bd86f10dca05c41ac8e491c4e37241968e570dda1b9430889290e862dea1bdc6f10dca05c41ac837b1be2379c6df832d0dca1bbc4fa851d1bfa14443a28b6886f705c41bd82b50de21b941ac87290dde20644fa851d077639fc7198e851ba2144429d8b65146e088465d869d21c10eee37786e513ea1474395837d0ef60ee41dd8e351d2e0cb42888b2e8923371c1918dce87771bbc372851d0e560ee429d8e3d065a2cbc2858e9e84d71bc4372835900021ca43958d391a5a35242c9826a86f71bc437283591c9239347138dc9065a372439486e50dde27d428e8e530a2214ec5b2417182e20dec94a81510775123632a89f68777) (ReplayFast.packedGroup 6 0x1cac1c547d98102331a0c3c081030d06160408184831702040c547cf88ce023a3e5c6ff22051f1e02690e6800300046b047b3800235623d6c0011aa91e960008d508f4300046a6479d800235123c9c0011a811e360008d3c8f17000469c4785800234923bdc0011a611d960008d488e8b00046ae46dd8b7a00ca2c9c6730e7d124645787e688d7035c8a843d387360eee3408290875b01ec0d9837d075a05b21dcc1b3065a4a021dac1c30b310eb6139837b8fba1eca197c24504963baa136c26d1f5a0c9481f426d865a0c8c7df418d903a21020b8c8c90f59023e8c1801f80021cc436e86f10dca1cb4395801f159a023c1978353249605c46a88e7f1cba39bc6eb8e1700ba0f44593818d1c9a09a413682950522491402480dd03d20c5c11b807313b2086412f86431d31063637886e5003e2b341978353011e05c46eb8e5d1cfe39bc1e883ad1c6905c600f81610de21b94566832f06a6492c047808100021ca4395807d037a46548bd818d031e066c016802102e2495c6a48e5b1afe36bc07180d3007e0dec724865504f2242c04482b90f0e033411d88bb0976179c41891d31d090dee0b88e33065e05c4735808f1cb6091400f816124ae0c9c39481bd232a1bc43728acd06a6492c1bd89e108d2276a136c72b14e629c41d48a7882e3007c566808f065e06f48ca917b03361bc4372835324961dec234817108d60ed4394872b01020634010802d06f608cc13682b9064a4ac432a8e7a876b1cc4396829500fa1cac6e78dcb1b2e35a46e483d1007e034c13c8a9b14f60ed41dd4171803e1bc43728acd065e0d4c92581bd232a1cbc3968171096209b21d6c327048a27621bdc72f0e5a12c2197c08f003e00040ae8d511a9201f40de917b0336063c8ca8acd0002350469692111a4a34a415081b7007e0b5c044878511961e3490a42d7800209e469e408f811e0ac4030801f159a020400087290e5606f48ca80e7065e45ec0c6819b005a0064932823524f20b4c16d85ff04ea1f7c1d68d511a5a3494694807d036e035401f8497077505ae0178426811f007c0de80e7232a058456686f10dca0d6492580010e5e1cb4047816b24ae352473f8e331afe392432a815d121639ac15a832705b612c435f84971d0e09344ed416b8e521cac04081bd031a03a4073919524962b340b5817106f61cbc39684b105ae39346eb8d8700f606dc1d9c13101aa470a1bdc7290e5602040c680e9004205849258acd0e5e1cb415a80cd096212ec482826d1c9a375c6c38e9700f61d12136c26d0ef505c60b8849082d705743bd80010e5e1cb469c8d511a5a0cb423484b102d50b5e3bd83d308d205ac1968e270caa38fa136c46902d505c6192832d1c5d05ae0b88b40815f02bc3c588c925a9007e00f826d252a0ae416b8deb000234c46f880610de21b940b58def02a20f446df8353064a08cc4ec81e904a2379216bc26d003e4a540008d310e621b7437887cf1bfe1f1c6f2815d02ae37ec6f783151b361c8c12c82fd13a509b616b801f065e396c7248e7f0002352439886f10dca1cb4393826d1cd605441a9837b121619541d98e0f052209dc12889b68767242c7358e5b0002352407180610e4e01340f48073046e471c35a8c3113ce34721bdce5b1c920184398872d057208cc11c81e90bfe383c148923b04ee09444d98e8484db0b5c136432f8002352407180610e621b7437886e50e5a0ac43e387d91c1e0a5c024815102ba055c7418e6b062a0d4c6d7823905fa0b6c3ef8e8704b21c8c4e942d78f260df416b801f0de21b94395837b02ba05441a983b3065e0ee43b285931bad0ee63958e7b1bc20f441928b2687670ae403086f10dca1cac1a9877b047217fc91d83b9076639742c9ce6f1c2e1e721d9c72b0a76205c731923913ad0dee3c9837d05ae007c00087310e521cb43958d4106f60ecc4f88b8b05820f445418d45052207a43d043b380020ecc2c9437b800235046a8872d1ac21b1c1bd47a180020ae403087290dca1cac3778235046617fc19f923b1a5a164c6ac851d22991e4e0008d3d05ae390c39886dd0de21b943c98e4707a205446e4835302ae4ac418b8b5313b20db456942d78366007c8d980610de21b9416b83ad0f421f2c3ec827502a205741a9926503c249fc3ed88bb0f4a206c3b28dd71c2e4a0240dc1b31cf6378419292808fb3039c56447cb800235446788d608f43007c00087310dba1ca437886e50e5634f43e38e0702a237240ae815701de4ac49408e47062a0d4c6d287a100860bf44648ad115aa1e5c0b2810c8f8f05743ec42d7803e000437886e50e561f3c16b8e991aa239341be81511bae057474a8e6f1c2e0d4c3918b3a85af007c3e780e7056206cc8d980610de21b943e382a70f960b5c03f815102ba055c1a992650472078416982db0ef609d493a927f019a1f6c0e188bb0772205c3d29226902f14ec1dc83251ce90b5e397872d096205743e780e70562018439886f10dca1cb43ec829705ae205c00d801724ca08d41a99275103306fc06648178dda1b743e7872d0fb2177c07380610e5e1bc437286ef02a201cc1a9815724ca13f422e88158062109a3ecc0610de21b9492f815106a51f2e1be87cb07ba00043e78d5d08860df415380e7056246cc36e87290dda1cb4393872b05a649ac13a8d350bbe079493f87db1176))))) (q (q (q (ReplayFast.packedGroup 6 0x178c33e867f0149390e14e81e504ee09ba71fc5e9086138f635a82cc9c73071407d814885bb0b9c1ce831685ab0b7405b82d49c6b0acc1e74e3389764352715d041064a3eba713c5a90b91388e44185c89c3b16a48fe4e17823a0c5a709c55f0e7d383e2af84fa9c0f137c2a84e0181ea06126ffc6f30bb9201e26c88069bfb136427d4dfb8cde1cfa6fbc5c71beb221444f4df1860a1b542e644298cee1b2a20fc41f003a10a26f5c055094637a61f084209bcf1ffc17f4de58dea178a6f0c5830b49377643888490939375e2ac84d909f93756174910c9ba3216444185c70da613ba6e7c20d0635372e32385dc9b931c641a94dc789ae13fa6dfc4110a0536f607385a5038643e26dbc6f30bbe177402d83e3084136ce26b84fc9b5f0b9c18c4da990f21f8a6d2c4170bc5368638c814506a5366e2d886649b2f156c23f854e9b271c640a285169b1b16d40194d898b6a16cc0194d8789b2153a6bfc2cf1d4935ee1cb873e83a7076c0e980cc9aef04a418d4d73823e13f26b7c10b032d33c640587b699db0b8c1c2426d99e209b467690489ad716ac32f4d69825213f26b0c4cd0a81357603e91449ab301fc06f80cc9aab00641094d518e761cf42554d4d8ab615520b1c1630bed352602a809e9a8b4af45e683e121dd3506903882e9a7b06ec0dc8fb49a7341fc0db8fb89a6b0f742258d31886234b652f80689a5314448e991070271349637f86fb043134562db8664887f00f421f843114be019a67ac049013d33c61368fc499db0cb4193909499d7071407d818499cf1a042594ce58a961f62663c6b10bd21a4265dc3250261321608082e9030930c60728bc3809e43925e0c5d9084e156427e4bbb89be155c2c1854e976f085410b82eb062d2ed606a8041093602325d9c4550e4618fa1f7c67107dd1fb613b81e50fd91b762df86dc97631cec3614baf848246425d4c5670e7d2e7e03d82a72311031603d82a706fa03125ccd1f704e52e2e2b084aa80d7112c2f5806b14fa08921dcc32d22de0ee25bfc1531f4d2dde448886f0a792db6159911e96cb133429e4b5b83c64b2453e8222969f0b9c18a49f181da27c2466c2a511992d0602f81cb01992cf615982d296734a0c0454b338f0221042634b318ce619aa597c1cb056648ca554c3cb079a0e645544b2b856a0b4a56ac2b524d5206602f881895a316a42e64acd855247aa562c37d036605b2559c3cd15530bbc8864aa58cf60a5a0f6c289050a19ac37a81ed0b620c5c10c49d7839e275a541c5b70cd529fe26b8806948b0f642174a378d3203324fbc81d0fa127d602d842093e3010c17e810c93c312ec48249d7857643da1f7c5b10cd5080e1f78202936719bc335499b82e205ba4c3c49b01150c26184821892db04cc8b6822a8ecf04cc882876692cb02dc05a83cc92b300c42114487a28a360c3bb8837090d250622b806c926f43f410b4487890e01a2494c4ed021d241615d86aa9207124c26148cf907e1a4a466c1e7231e1f5c11188b904e5232e2b2873e8f9b1f343ed48c987b210c2149c67505210a3e149873b051d1fb614e87ed04dd06a60d4809c91830aec1e64357864e0d5a45dd1af102d22e618f88b786ee0f12454c08911521e1a45ad16700d922c633a8294915f06a40d5873e87cb0f941f186f8915b06d48a248ab80ca45a440b43ad83220eb2454d16700c91f3690f9190875b03b41d64357a3221f348828816869f0d3c375835689ab4774218432980c20ca2269c4d309a9229609090d6875b0a9c1d648a180f649fa44dc0d9130d17b615f85ec913301f44cd43bf85560efa44bc07725091f7e02e87de912701dc976416d80f205b2046c077011909be03d826e82df01e40b7417580f205d2044c077011111be03e846e88db01f4236447180fa11c2045c077011509ce03d827288e701f4239427180f609c2448c8c1116922364608890900b2304402488591822212422c8cd10891ee646687b88ec722ec3b1487f9176225a432c8bb10c91e6e45d879a8eb723243ad483991922292411c8c91071208641188208fff208c3ff47e990461fa23eac8230fa91efe41187be90e721fc439485f90fe217a425c87f10951ef643f87bc910f22bc450487d915e224a424c8af109121ee45788868edb233c3b64879919e226a434c8cf1119207640e88ac90cf207443e4855903a21a2420c81d10a920ae40e882a907f21ec455483b90f622623e2c87b0f8920c64548878905b22a4433475f91961d7a413c8cb104d1f0646587c08db322e436c481b916e1b623b6c8b10db100563b680148ecf1d9c00a47638ec600523afc75f00291d6e3ad8014902f03bc8cc47e780c249923eec395225d12260418488814b01fc05240a180fe02822efc6fb0bbd0c6637f831886371bfc18d423380c208ca245c0830915123e041848e8ccf1c9c333423b80c208ea11bc061046d08d603082348473018411c438d8e560e3227ec6fd09f9154639485508cd71c9c33545538e52154a2aac7290aa9153e394854e8293017c0a4409f80fe027a04ec07f0139028e03f80a28bbb1bec2ee45e58df617922f0c6fb0bc1178e37d85e28a071bf428144ff8dfa13fa27dc6fd09f5140637e85008cd31c9c334466d8e4e19b2332c7270cc901ce02e8072862f1bfc18b431d8dfe0c7218ac6ff06290e4e39583928717) (ReplayFast.packedGroup 6 0x18ce38787050e16346a314c6290c6549566338c6d0d0a31ca633c6890d0e319a925c7170b5e181a621c0e505b52bee22284411e0d261657d8c430216261231bc63318ca18d450c46338c6e18cc5294a1587ee0fd450a48a9806e22a22a5c1030a9533d606e8cf4a48f13642a8524583923802920c5bb006511b61ed849508d946fe1558323237d22a606888a8a47f011c22785c507f948f625b854d0b29466e1cd919aa4770b4c33d82da8d4f072c1e646a58d4a032c35352398dce1b7c37686f3118a48d61588234a4670a8486cc0db0d724362916c055013946362f9918ca45315942805227833a027a910c4cd09dd48762a6818691c7084c2f148dba4ee4a4474c48d191c6234408588daa43313a437c52178dd21bdc1ac521583724a723b8c7710e4948462ad84b0a417481c044520980f6079c3af52038e320d62900c5671b6503060608021033e0e1c0c251ff8de61402433c57b10ce1eaa863c269218d47f61cc8186a3eb21843ff83068aff1eac433857ea3e31bac28e47718ee213ba8b8c0d7048e0a7c8a287950eee45c28f7c1fd23db0c1c8eccf8f0b9d2d6e15291d88f9f09045ad47a58f9e1e928f4c83323c244148f580090265478e2d785dea3bf1bcc3738518a1a31bfc86851dd8ca2193c2d785e28c1f0aac8b5460b8c1e1b9c305466588fe19928ebc3dd08d93a260d88e88a3a707ec92651d183fa173a698c013000a34c28e5c493084d471e33b85dca38716a42e351c19a82022a8dec67f0e7d46ee2858f9e887f0f6421f51b9847a09047764de79bce389a8dbd2c5059546d617081fb0b52389c3889160a357135c28c51a9872a1cfa868c39d21a1467e12382412015466e33f820d2333379418a51958b5e1832402c73710091a2e3be88330d151d763ae8224a3270f6421d842ea31b0ab411251898982472c4294bc9856e2f228c0c0b9016e1ab28bec4a322f70f84244517981da06440b7454b8a9629aa8bac8c5046545ce1e8825f059945be04e80a122db0e6486851698a7605d28aec1b101de04e265dc1b701d632ea8adc3e90df14556152822aa2a7068c700515181ba01ca8a7c4b90cc60fa4245514d910e1962438c88710e1170e3fa87ff0eda231c2e187249ef73e1c2858f7aa293018411a8029019944761728165223921ae4358194a287021c86a512f89ae44a638c86f8a21f0fd447fc5ab0b8d1b3e36786d111fd440e1b982dc82e71c9c0b982bb0d4d3f162d78fc4a1ef212c4444de98bbe177402d8de8a1cb16c43334df78b5637dc32c50e385da046c18d50df8b56220443c8658a1bb1a142d68658a1af100c20a8032a1ab066489484f282d700640b5507f83f20b04141504980aa0292541c083150540e6816903f0caa411a7f7c5ab0b92379e6f3888a9fdb01fc33f820d052d3fae1f684fe9fcb195481c4fe3864a3fea7e2c6430bb93ee60fc85ce9f2b15847ca46d98db23ed642f84ee9f5b19dc39f4fa78ad212c27cac6791ddd3e4e2e48f8f90f61fea7c0c2e106013dfe38a85189eb3157c6d94f3184f609dc7ac4eeb817e02ec04180811dd6165c2a94f2f9e7209e48064eef810601fc2584ec383f234962d585c8927b1d4c3a4893c927716ac134865a922311a429e4873810602042ac8872921b16ac13484690cbd23fe27888d386021ffc430487389b2155203ac075101920462fc86f8901b24743a7894a900b349414b44998cf60a521d7c88710210cde43d85c6866707e4713407580ea243419b88ff075223f203acf8f12763bbc05d80bd078a0ebc49d890d004e0524058808300ea20345dd81de80eb1c1c172812f010601fc04081651e5e3fbc1c1880f100a216c199836510e6157c2b080751222243c08384cd093213ca439c0bb0162077a1d7c0bb004e052477583af1019204e7cb81911ee120363aa89128aef203440143af8176009c0a4814b1b6624ec48680bd01020f1403a88d311fa059447f83a902a63fac1b788de80eb0ebc03a8337874a0ec44914075825e3bbc0b2870705ca01fc03a808107063dfc7f18f2f101e204c01f880510e61d5419b891102a20a94266852f1d8614fc49180d100ce15dc8d543af9dde02040b28fe51fe205440a982a7075e01fc03a80811d3e3e047988ec506ce00fc06891ac80cb034494580649f1f1d5447e4eef8eaa2352775c0830102137c2aa4eab806e019c9418892927724ec754c7551d4f1d24491493b83b224743ac893a921b24043a7890c9d4b3fac7b181911f1d3a7e7c98fed03223da274dc2b11d2d28be02a80a0944728bc51183f3142d3a6603d829d24b13a5e0f482349d2b078c3ad4e8f8be610ca744c0ef0f293a1e1308e7520893a16073919c9cff039c73ec1c3019939d673a8eef049640da73dcf6d007e3e5273ac25f048a097476e4e6f8eaa30ba61cc751187139ae7338e6b0e961d3c61b4e6b9a461d5c61d4e678ea21d2461cc755187135a62b184d71ad1398e2d585cc9cbb033472dc081221939663368673091134b62228d2d0865395e22284328f0720743f044718caa0aa406a849701161e0c3eb882308de11c40098d5d02d209ca494c0451251395633986668f33114c276879900cd394e07580ef1e151ec615983cc8f331e64087416d836205b43d881329ca309e40f392769c9b016c0194e4b8b72392638b86f88d5302e405b86a89c8f)) (q (ReplayFast.packedGroup 6 0x25e44cf884d19221d3c5f8499f8cee34343a6927b19f525e633d8a968b43151c940935715722fac9ac81fd07ee49749ad888910be16843a7874d24f625e22d0c67924f616844cf48d3a59a26a227ac8d309e94d662a386770e724d62644c83b10692fae2a38c890e9e1d345f5535d89961db25f5c67924f62faa644c67924f632243ac8bf4a6b7042c99f8e6295771d545fa4ab98a8e19ec39c8abb0e92169455c4abb8cf62aec54d49bb83f626ea55dc67b0e721d6455d53578a8e49ec58b533785c21c443b64d8d8bca177c20d8d8ca6170b8417f52b79f1e0c1a946d28d0d954a6e94d86caa4ff1c5c1aa4547a616151a55dc5a5157548ae37b8392a2b718b488750f78c8a1b0a814c49d21ee1732426c3f7010e21326b7c49d21ee23fa4c6c2bf0d061b1a4bac0530149151e9568d6f0a8e25fc95b9357256e35bc2a3915b24fe48ac233897513521d3c4bd85ab03fa0fdc9a3925d09162204018801d07c221e410d90290e8219624bac98d0e9e25d293fcd6f2599456e4b1874f12bd35be2ae839924fd151e2a3920c990f0f9c8ad4547a56e4d5c2a34ab9959e1d3455c4a9d8c824cac30586c9249649f22a3d2f7256e119c54e8d6f0a8e1d349ad8557190e021c99b8cfc990f1d34643535ba56e4bdc6b78467153a4d6c99845479ade119c95b92f7153a042c9ae873d0a8e443416f82ef1926021c99b8b7526be0c043fe87bd03314d7e1af8a54a6bb35bc23392b725ee2a74649935b810e4cdc9acc5a519fd35be95b92f708ce2a746b7874f256e2a626b7d2b7159d2136085849d108e213442d87bf09e635bc26481610aa12a763aa8749153a2fd40438c29266f07f41fb93369987148c2968cc2a6af238c9aad3470915238e018801d11c54d1e06580b9268d4d4e2d6868d0cb14d46043849ca69f0afc363534d8dc21cfa65ac74919694d2e3ff8304a69312e4066534785a64a9a471c3e907c2238a9a0c5e30bbe191c210532980a6027a95bd2ad2616483495b9328a53f1d4c94f5329a5fe4bdc99486fb26824d160859343a6664b363aa92cca6834d0c99893450e9e309c1fb934103f628429a2cd1307ee4d040fd8a64a6871d543a48bf518520fdc99e9341a4ba4cfe444888b0ffe217c99d8304a67b07ec509533b8dae13ca99cc70518214cde92e90f7093916863ac874d13062fd408583f70b414cd61af8a10983b1d4c60e45a18b4213d2999c9a90e9e2602998cbf30e9e324a997c36b06da2832996c36d13fd4cae2d786410bbd270e1b789c2a653155c6bd53278aae1692992ccfd0a3e3332991c3f722294c8638a8606a63f1cac1778e4aa63b10e4857531b88ba013c23152b78aba05ec95b531989721ab298bc56125fd4c2e2ad930a9567061c559531585de0f0c1c5531385761b1a7bccf610d723de26bdc72b1af54c4631c8621149d4c3e2ba853ca61b03241e6530b8b4a4bfa984d3090e9e1d2460b530998321d5467b4385a24a0e12983d24925fd4ab6982874f25594c166028755197149262b085a4a41b48343a79248a5ff4bfc981c75326031d543a48c20a5ff4bec3a792fd8eb2340a97dcc3b0e9a307a97bd2f725f31d548c452f7964a1d3c57b52f5910e35aa979c01d04314bc60a5851aa5df138401952ed828a146a975c4f325d3217c44452e78de61b9c28952e3881a3f120e2c1c501f6061a970c8bf0fee216418086d709e14b6e1b4835d13d531a6343868d18d130fe2938531187d4b5601982f725a3138c37c4afb88862bea967c4cd1ac2448c27752cd8e92260a965c0db015d4b261b4836b14b94b1e36d873ea54f12e43634cffa54e1d3c3ac8cfea54f30a43a68c1aa2631d3c3aa8bd299db33b4898924c99534a9c3a7875919514a9e5fd874d1809197e448889f0cbd2c5e9538b170e9e2bb2637c3f5222d319e6338c6ea56f154437087291af54ad61ae8f80a567103c25a52b18836083c2f1524fa49e1d2c3a48d1ca49f493c69052af837a033260ec755183947d68fa84f4a55b1d2460152ab8e9230a2953c7590e9a2be2952c52b0a5a147c62952a3994e1d24654529f8e92267a94ec52d0a3e2c3a94cc1bd03bd4a5e57b91898e922be28b9c0d9231145be395916e9d0f018c7434bc180b62f02035c24f00d52e7e0d98b9e818b06cc06248058e662012345c0d90d153cc615091729e5f3cc47974e3d81b638f2696c0d91a5934a60dc8d2887730aac1dc488f81b2223a94ac6f50725467e07381dea2d3092c8cf512f836a45a2742c6fd225d261e06a89869a7b0acc742416d81de05b269ccd3d1a714a2e33c86ca91430a9c45045ed8d0617b2911c2a92445225e01b8896a47b072491e521d8392487270bc39d1c2d4a2633a90e49793072c5e448c1839e2302449c0d111254a16394872b031600bc393818901922f340e3801ea4df0ba49374d9b8ce2366a2a5c1c90a9548e62fd92389fdb0e6c7f65103823a440a8a8c04922a133960e48ce4a50717cc3ae52818e761ce493fc17b0aa21bdc886527b8e72169293cc1e9046549be1ca838a8667186c199526d856208e2935c02d003208620d4c0df035134c60f48236844f34c411352698dea1832933c5b10ce2177a72cce590ccd499606b875ca4c71bdc1aa475d9a621d72930c1e3047e088a8aac1e722a9497e02b812ca4bb0fdc731481390263fc292bc55f09f9) (q (ReplayFast.packedGroup 6 0x515e1739128a8ab11ec25552db86de0d944f541798aba139c0bc92db28a74e9c2aa52db8aba4b6c2a8848b02f243fa93dd3ef24f632820bbc1770aa151462f9843ea89f4a9c95e54358e2e50ec37c4ed39da650d2594c3a9165151364fe944b86d62702636cc6d0c462882a1ccb9704d230d24fdc9eb13f60e9450952d7a8724b5c4ec4b87970e3b248b48ff8a8932c3c964ca4106d2303a58fd2c9163d32564e38ae915cf0db450149c5992a2b9c1b789c4a88f41f4811827720cd51161aa80ff0df1510e690826917a54b4638c92d0a883177c37a831482330464019543f85d60bb4019543b85e250eaa1ed1810d8d4e6e3a78a98970f4e6c5c3543b85e600caa1cc3ab076227b2a1bc2b9046945068a0801e938f0dac4e35435972a0ec45a954338ae232faa18c1790aa9281e871831b05d600ca4e5ca0713954e6e129823d1da94dae9cd936b14ca0da461d542f9df641e41239044a85b1c6427182f30df150ae2b192fea85350a4601513f8e3244fa7d3c09b1f4d307e08e831c8a631bdc1a8452b8a622f94601852b183d14c6298852f0a5a2f72772cc3b17ce14bc6024b87a06245a47724b43970e0ec45a1542994660da45834ed387560ea459d4e759cea098c12f824d1da5509e07b80f90df1508633a87270e7d507ea109031049e3b929cdd39b1649339e2b48ce6a5b715742a74c4193aa4b6c5094aeda83e4bfa503cc41183e0db450349cb962a272c1b78aec818b079c062542594c20da461b54238e06334aa10c24904c23b5256dcad315b5507e37d92a58cea0e7c3938ca695b74a9456d8af706c6274a653c5630e7d025604a829495a7329c569541d884e117aa0dcbe70a523042628d0f31a8a11d487d4c45988a14bc2918c50988b31142948c98a8332f5c2948bf6a3b3476417f541782ae117a9e4d3c9219550565a9874f1705504e3a78b24a82307f40fd89b8a81f16ac32c4a1d8c5a18bc3138a1ca81b11a463f540b917e1c92a04c64508b94f5617093d4a80f18bc5075405899a132c60353f387ee4fcaa01c3f726612f8e63b874f17c5500654c874f159d4ffe63c93fd8e9e2f929fdc1d925fd4fe60fc8a64a7ef4f5c14153f5817216629f9c3f518794fc61fa86311f714fbe26684d1193921c643890ca992f149c64b52418b7249021b0c70706c14dde9bb8032a71b0fb49c653ed880a14029f5c05b08464fa60188216a7cf1b5c29f53e5982e0da4523538187da4e029f1c3cd05760adc305535da6ba22029f0c67909694ebe2708e4a91b74ebc44045c3853a236a1b0c2e106c21db436c85c3117a0bfc2e28724a7bb220c42c8d2527ba13c29e4d3c91cc526ee0fe89baa7bf4ba492e47758eea2202987c469261d025e0418096937726ec53753dd820e07d418d53db8b56196a9ecc28127af1fa444553d583fa3fba9e9c2210bed4f464388658a79f00c427453cd89e64ba447f53cb8c32389a9e4d12111014f1e1fb9221278b4ba42e74fb587ee3ed29e1c05304254f0615c9174a77f177402d8212a77b02e42cb53bb89c2434a2c8c4bb0b214ee627083eaa76f12dc95e53b589c21be29d9d165105d4ec6890853ea75f44849c8516d85c207dc8b653ada1ae17729d5c33b07154ea62349352a74f12dc24553a587e2445a6e5c6771b954cae33b932aa74719dc2f253a1909221729cfc1ad01be0282901c14524054b3e23492cea7231334865538f803600c42104e498df616bc7244bfb880e178a569cad306ca0d9c4df4ad3937a0dbc5694ad795da0d9456b453197f614c45eb5335994e4a969c8835d2669329e1b5836d06c2276264ac36b06da2802620c36b06d2293261fc4b70b2d2d265a4938e8a4b31049528c3f0a4931769cb838a988331049cf8c5c98833254653852918814e7e291852f1899317662e85211991149664e8525188d4e7638087070e062dea9cdcaf906de27529ccc081071d4e5e17a82f700654e56040807f03594e4e2da81f2a72327a41b48b52a71f2dbc1ae8c1e9f5b1bec7d653818ace4e029c6c4c909f54e2e26b84fa96930d841b58b48a5c719f497153898df619f46e8538782c21502987c4d1261d4e161f0848ea707014404e5381823e140a9bfc67b1af54b269648c32a6fb056c2314dfd8ab237f29bdc41709f54de6508875914994dde38b85bb0df14dd602880e101394dce2ba856f1991271e1b789c6952f0bbc54b80f522194dc62a392ff26df157c2d2536d8dea0e2a9b5c36b06da284a9b4c3ed0a014d9e2ac84d909f6375c9b2c3e100b2108a9b1c6770b5e19042ee536197ea021c54d535f8e2a1be29acd2b71cc54d5e7c98306a68f0bbc1e0838aa63312e4364488d913e22342fb48e38cee238a98ac2ef07253ed67da88fea21f0fd48878fb59f6a2222983c73d0ac6061c886528187ee4d6a93dc4cb197d26b60fe81fb1359306e3a98755183525fe1fb92ce8a8f151c4bf873b0cf24bfc95e80cb091e00bc06481d90b4145b61af82fe9ba31cac8b6497f92fe4bfc686c1d9268533ee689874f184d324602d842497e30fdc6e84beb83ea021414b4ab9832212724bfd30712fd2ace06f809c952f0bbc8869315030d267e1b58a0892ff063c2a392bd091e032c064802f268e25e61cb85a0909b4a3498c45a1830e2acc1c745478a8e168493d8ca88b43151c23392810b4225fc33c87391642) (ReplayFast.packedGroup 6 0x20c2588426a9ef1d3c66f4dbd8e6a1ccc4a849c1a98e1b0a4a8cdbd0d9524b64e0810b12a11b1634f86c491eb0114a7b48d78dfa1bfc49688d7021623d28a3c0db228d559e2db8666a7a71c449e95565aa4649b43624ba98dfa0e7c5d4556383f60d7cab0c2e11fdd0f1615b8aaf0f960f12aafc3e70a922f324acc01b12b1557602880a4aab70bac18a55598cfe08348f155578cfe177aaaac45121094dee2b2937aa5a34b4401954c78976531aa39c1c928e530ae11082e506612e3e54a8c2b04d22e3a7ecc1b1036a3f62962d21304a64b12aa9c4d72939554637e87290ab21cfaaa7c5570ac6061aaa6c7390e7a0a52a5dc0492975552ea3483e1003d1dd626685ab07ee171c2348774aa933d642af805909f5551e1d882e5070124462688910a86716dca1954e98cfa179281bc5670a01345634b8d148a631ba4298500b985e2e3c1d88b4c9fef07a41a382b70465343e06880689a0b1c4411094e884ab343c12a8d0520f208f482242559fee095412190309fef402c1248ff89a1f343c12f8259049a3fda687cd05047e094481b4d05a0223ffc122901c95b31594281461d87e6171a30ac61d1a1e294c530861514b129d652989d303fa26e252bc1f703f22c6230ecd0514ae294430e8a4e94cf299c56c81f714e9299e0fd81f914cd295e30b862714ad3416311862f0c6a3412687d5471a1e187c68355478c3618ac68c55458c62343a492c6551249550e130806caa8308e411a8341118954fe01b8088aa7b12dc8bd553b8a6e061a521c74914854b1696282c8aa7317ec37c5537a50a1deaa9ac50b0a6554ce1ee8430aa6300dc033438385ca0e0aa97c1c90309451e15191471c7954b614e82cc9f3f3e8c1918f9e905720ac3c44cf9809a0864109867f0bb932ae67c8cab0a5a341aa95d2391d36178aa94c3e1274d439633890e4aa4f1cec365552588fe3532a91c2b9047154862c285a4aa3f042c7c0551d824a0c728dbc0d7236e01a210dc05b102a086aa8dc05b043554661178212aa2f50fc0198115062d54561ca831aa9230dcc17394912a0d544e09284fe85bb04a416e55118de615442aa83e9274d543e1988335036e04caa47c4b7091147c637b91f090ef1bfca47457b8af605bc8c28876aa1b159425a550b8e7a13f2a73c5ab10f6539c2e4550980b651daa83c37328c54496892853ea4cb0a7c9324c419882541c1af836916a9541e57c836315b954160de818491f7036c47d4015906e00520d1c1a3030d540e4628236aa03036c16584c310821fcaa55c16f2956019aa7fc495247d53f62859192a9f70f7421754f981f648723ccc0390f3153de1ec843b09da0fea923c559248d53d61969096a9e716dca6f44d583c61352078c0f101d613c2a78c4111b9553be171876ca9db17cc76a54eb85be1db2a74c2e5074a0cc2a73c1f50521539638b94a10dea0d62a71c397071553869b694df8cea199aa6ec67708223f126a2d2bd0cf23512a6dc219042e51ee1cd82e706e60c5a71ec2a31c7950ce337947a99cf026c6734c1f873a307a6b9c5671ae54ac634092b09b4b19f46d24293872e0a4a3c2c5570f09503633f9432a5530e54a0644af855e4aa2256c4af0e7212b2798c2a124b21fc479844d58be613548c64e8980f23a22a6cc04d226d535ea4592fea9ab217443d8fb8a9a7220c2e754d18216494aa67c12524ad53361cd873ea997016421054c9a27a446c92954c7856a39fa94dd29b0d8512ce03f80830965531604080830aa9530e0a38518a983051c1aa52d1a8764b42a5fc13d06a952f637486eb020952ee06e80a0a97316cc20485dca96f526c3a794b599be31e42908cb8a937526c60154b3a8ee155256bcb4915ad52c62f285df0b661082a57cc2f0b5a30d2a56c6f50dce0d4aa55d1850ef152a61a881410795529e30286f8a94b133427954a3839e0f2aa50c7170c1950ce2da82070bbd4dce2f58a1a99c34dcca198ce0a8b3516461d549fa0760904779549d8e3251c60a28518a84716d4a3853b58e324ed2319c6332845526e5f28521181d512ea4d836f2895526e571836d13f952663a4936aa92f2bfc1b48a26a65b4cb45725495a7ca2c4aa49c213292307a489f4aeb95d60db4502548f85ce392a772c7551dc9523634d866684ff09a413f5419a832148c2978bd88f0b160c70342d78f260b5c3c2548b8e560e6465354898856337aa43c7ff118e1c92a42c40909b61402a38c67728e14186830907704f23da2803c6770bc6016480354839e5e41647a7827d200551de0419476a8e7073c1c650078cee51cc9a04f559eaa416c7ae827b201d3d56803827704fa3d52803cf3d04f2401a538c3ab075229c2a40c0b1017a0b4a310c6390c42296a894c4df225151fe471848aa8fb0ad4333547b8d2e199a8c0c26907012a7e54f8b3c9583460459542d785ae2b024c3c041130d4efe37a81eb277d5036174831699db09a46764d55805a355265fccbf281a335aa3cc3e709d151de1f08032a8eb123c2d9947387c2178aa38c01b00624d02a37c0eb026551b6070943ca8d719541375469a39a007aa2bc3e709114eee37d94570df64b449dd54679df241dc1239040a7eb02d49fa546594b20da458e5463828a44fc6e49461856e08d261fcc3f0aa9517e15d86aca8bb0d641ba5443a8862b3aa2dc5111d1151665e983a51705)))) (q (q (ReplayFast.packedGroup 6 0x199c9d384c3092a361240ac6fb0dfa006c40a43b98df61cdc37f867b1afe04ee03f95af052d011e09d8159027603d407980470dfe1bec935802f00320084013802d0db61b8c37e82d1059e1abc1dc8adb02260c7c1aa8353046a179c6a581c103be55f421289030076095c6658db908a62c326dccdf31156374a481c6fb0dfa37046f18817088a10fc3d58e111082240c0b54ccb8dfe095ca268cca9a97036402343b98276011c16886ff0df649ac705803b07721abc0898cfd83be39c42cd8a308773032409d80f301ea37b437f86fb24d6382c0238021004e00b41678d3d1b9a1b6c37183531cd208cc716824103c60ee2665c6fb0dfe319450f81fb15f904ee09d804700c61bfc37d926b01d2386401d8a4f063e04f40af8dd90f9e04c4882877d161a32ae06c8066961b011c01780190df61bf421b842508a3114474647cf863e02b405481b70f9e3a0419d8e36949f1bfc1ba8adb1ce104ee36d86e10276292e09f85188277011c16886af0dfe1bec93582750276166c51e8d9d007628c251ec0391463036422b84c7158e019a09dc6fd0a4a10dc37f86e30dc204ec082813d02a62b6c25fd5831b5504ee94c818f033a225cac18d62808f1bfc37d926b003200b416882cf008e01cc21b813b0d7e1914618823502ba054425f44d58dfa1bfc26a8a310a3e149c5834a3189aa1bfcad9957e89ab1bec26a957f0a4633f40fd8a4c89ab1bec37e851f0a4e561a25fc6db0dc2146437d86e30dfe0d5456d8e0b1cda39e47388dcd1c5a0f6428585f309aa2c340fd8cca82770b440238021004e1b7c36d82cf0cf61b0c25f869d019a1834361813b0d3a00b436d86e30fce28c40ae8352946300840138d3c897f0b3c023802d0db61b8c11a84bf1cee04f41aa815b2b0636e225fc2cf005a08d425f804714621b6c371815106aa056c2f595831b3d28c637f837515b617ac71644bf8dfe1bec93584bf008e008401386db0dfa1b846de8e191956054428c8dc10a1628f225fc021004e36f4167802d046a0b44023867b02a212fc36d86fd0dc2146451e8a4f1b8a37641218a31149614b452c4a4f8d86008401385110a163a7471b90f913ae07240f182431d020ee46fc4a3d99a218bc51e44bf8df61bf45278cab048638da023c0192b6a04f4017802d0df61b6c37186fd059e011c21284bf0c8a08d41aa875f82b2560c69344bf8dfa1bec023816b092656dcada813d1a560c7c0748021004e19ec35786c3298e355c0dc81310f56210425f859d1aa5011eadb95b5027a34ac18f86ff0df649ac69980e90042009c33d8d4b008e56e436194c71aae06e409887a31a7601ec0f283d90ebd56e66a5845f2b6a04f4695831f01d21bec32685e707b210c44199105026a142c6a955b7803200bc37d86fd086e109421c8d4aab6b1bfc1ba8adb1a8556ce2918b14ab1b49c42614a179b7a077a496c92d142d3a8674d82969cef1bfc1ba8adb1ced2016018801d1009113eac6844f089a3a82ac6c4372b664544221958cab6719ec21b87372b6a56cc14b55b59d22115474655b38e6a1bec37e841f00b612c41f08424a85f036496f92bb1c213ffe3ca91e91df700442174edd9dba407482282411df53b7676e824f04863b2276ecff904b63b52763cedd1ffe098c7634edd84ae096476e541f8722071c1c54e759cea507ca1755b1839215140c453bfa77e0852594c3ab16512e9e5b18ba7074a30125d6cbad16d20e9460849bf937e26b450453958e9e28225eecbdd17ce1d6462f4bdd8e9e1d345ee4f2d81ca24d602780728a8737a420f449f893e150ca9e49319d522032497c4d726bd23b6094892e91ab2354476492f873a159c9ca491786e636ba489c0831365243e48785230a5a24d2487c92f0a4e24c2483c0bf017a1ab2278c4cb0a4613c2480c67d2b61235646a89171226243c4808269010601fc04080871ea63cb42348165120d37fe2088dff1c1d56c62b28417096536fe2af8dbeab5f005c0148218a7a311a49e8853cab5b19e487b4a838cea2a0aad5c6eb0dea181aad4c07f0931569e1ee826aa90701fca4152698dd649a22e2cf0d0b8a3c62ad2c5570aa93b7e364923b0d853b4676886551dbd09ae06a826aab470204ad0c397071d375604083951ba9363633e8d8cab3f19f42ee51ff8aca105c8ff8da4aa5f00bc2728d4d2a5e153aacec397056644340e380cc87df020c1f7559b872e0a4caccc2972b2f038404f55958b4a564e39c86c2999f1d2466755918ea23032ac7c3f711fd56362228d5aa7af0a0c9eb85ccab1727f43168a08a5931d2460849c7a8e2271c573d2c906d62b9a4e3c6ff161e271c57454718db61bfc370947115b5560637e86ff2b022c0aac1d58325fd517636d86e30dfe34f45e8945cab1303ac09a5583ab061bf49565587995a07ec5195583ab0656160ec9344ab071bfc97b5581a53a2c2a44ac1fb12a51dce3b98894aaff1bec37e86ff194628b40fd8b04aafb19146de4a5f94be53ea0edc78f03b655b2abdc5a922c345842e3556d8e6a55b406655798ec22092abbc4a3084d470606a94fb092e4702abac1b728dd55ce06c92ba91af55ac46b5569805655a2772c7491dc955c637e86ff188e2bf40858988aadf1d54a0c478f8db61b843c7556d8b1216925b7cb6f0eb22d4aab5c6db0dc2017c28c55698e6a1bec37e8733002e) (q (ReplayFast.packedGroup 6 0x235e06d86b5098e167478e47eb89260f7478d83d70ca64e9c2cf8f1e8c7f1fac31f88d71c79239603d8f108c7f18fc46bc26104be3ab4468c15d1e2918fe35a82a301b617a4221863f10a6229c263874d0d2918fe35a85e9088621fc3aa863e8fd717a422182a30d6a036c3f787eb0fe6478441c88411c7e10cc663869511f6131c1eb83dd0ae2194c2498f1b274e3c7a45dc6af188522862208f1c902b0554756881188923c723e7c1551e2917f62fe88108f8710e42228f028f1f28d41d489ee8ebf402c5e383a516f5151e5ba8c29074a2efa26ac4d516960ec45c644d587560ea459a44bfa0160eac1d48b36889f113c5398a7b07622a6a227ca7114f20e9454343b99da651621dbc397283d0bf601192c0834f300c4c0810b15ed05dea1d8dc8811315740bb406b89a24f42023c49b092a3c6a021c0d5092e563404440238046010c3af8023008656d418f86db0dc6350c02383551a6e017c0df83b900d61afc6af81a7086e0bf425b8d4f0be60f74218883522b2455469d42fd9aa61cd437f85a51aae16744e541a78df61b7c36d86110c9901ae0118043008e34dc6a98d43089e356c2318723049a287a023c0610046010c02382d1059e19ec1db8d531a8656d439a86df0dc61cdc37e86ff1d423a6c03f81a71a7634cc0af8d2728e201ac17e81bf10320d1c2d281d92a42351c1c584bb096e061c6af86671a9e34bc32a837d15c10ede02180231aa611046a1867b097e1b0c6ad84630d3a1c8c1db83b90f1e314a25fcd53088219144e383b78dfa1bfc282850b0a4a34ac0ec814b1a4e55c429189c480871bfc0218adb06ea0dee0ab84be808705740ab84bf02a2055c36d86e30e6e1b8433d835506a614641bd85470086454414b404380ba07041dc831f02ae1cdc168867b076e1b0c61886451d42010c26a4547ab063672021c1d900d636d40218dd889ab1cd467a81df249212dc255404381d60bf4021818f033a0764086806b0f2e22ec6fc43b783820ee405f82d10cf61afc34e81d10972285ca1b8fa710290dee026816c83a31afc22e416d8df61bfc0f48218804b1d349b540238dfe07441ba831f004a01fc01180470dc60b4416782750d5e05640a9816d0b3607540ec837b076e0e448bb8a3d1bb21f3c74080eb01b2393c228c07b25710ede39a86e30e6e1bf437f9505030e0e2ca90833b28ba234446b82411b8a142c71b437b8e6a1b8c39b8db51b4636541bd8d992a0a061c1c59521067651746cf956b0482142c472437b83ca0c7c40b87a30f5247dc8ac88a1076d05b60e886ff02a605641ba831f004a008c16882752b0636d46d18d9509aa07941bd818f033a366440b816d0f520df48ac83b79b5a0cec5d78d9e86f7467c94c81af0382366409b8dad0f4647dc45041d18dfe1bf40238025034e008c168827503a22b6c12b837b037e0514228818f033a07640358e4f1b6a37e40f2915f13e20edc3e1445184ae00ec0ef859b08a23524249844522e51146031845f1996115c228437b8dfe1bf42a341d18dfe1bf40238025034e008c16782751c8a07946d58985031e06740e88ded01da2aa473488a106f62b124c2c02300760b443578985037e33f24c2c6ff0dfa011c0128547834e151a402c01b013d151e031815e834f069c6f9446187ee132c9e6406b89aa2b9cac04025804607d439b8aa48047111406c802508c2201433d86af0a8e01ac0118d811b9a4aea011c67b004a1184402854700d6036437d86ff0d5e016c10c81e91ae2008c6c884c310a617cc8f091671b85008e01284610df61bfc02d821903d235c433d87350dfa201421384b100460364ad782d1059e1afc25c8d8f10320ee469e824f1ace06bc3078d7c80d71bec37e849300d6240e02d842680d7124c6ba80d90d5e360401e8495257636143bb87811082240c35f84b91b1e122ca198e9b1ae2079c152806a92071d846ba807b1b22240c1548d8b098e45141ec8573085d151e0128461100a1bfc03180470e6a1b7c37e86e10cf609d46e984b5173e125c24d8e8b112e063c92f85471b62199c35f8e9108ca26126e9c0d90df61bf402d8dd2973f0344755454789164e9c24780c90a8e06142a84461804a35b401b844501a2019c3c0884104ea225c0c78eab09261bec37e82d10d5e125c24d8e151c220f8421380591b3a131c0c8859b2532378a012c0d9050e018c02386fd0dfe0b4435784451c421afc70f802508c22e7c4c28d9d1be7014409649858df61bf437f9571130a18bc4964b9f850e0b3c06c8e050dc6063c0ce81a71bc60e446ce80ed173e37ca012c445050e01fc37d86fd00aa352c70a8e6d084e3524012818f033a069ca638de31b3a386c07680390a7606d4a554e6d8dfa1bfc249809b098604b44298d9d22ce21d2710c287088a036470282d1059e19ec35786c31c4239b46a58e150caa0f7473c84931cee130a73cc6fb0dfa107c40a8d490c8a06740d382351bc63674701803901da019c90487789a97015437d86fd1a9539b61438e051c420aa433d86df0cce111406c807b00fe0b3c3578e11007a0f6473c8e151cda0184a288e029cdb39b425b8e7e9cf3125458686551cef214495f846e9cdb1bfc70d8e6d1c1a34f48bb9371097939b60dd914a9be745dc7064dd3a3963aaa6e6c7811082130a6dcc0590259352e1f09576961b125426149038dbe) (ReplayFast.packedGroup 6 0x3c448b38b36914f2344962432981de01e40d780c70651210e1548f1090770c7c119468f86762dd478a4227863e0364347877722ce463c41d8f09044e3c3c19d8f170c7a3c42113c44b049e17ac113483b80c61a3c3bb87611076112c309833f1e1e118c12793728d1f111406c954300da4b7c789824f1e1a3c3c0f4927d067e1a3c784483b9d5a179c222843302a61ade3f98f088d1f036415884431262018418f833b06820ce411a8f170bce06dc21f8f190d1e3c3496f87770ec246bc96e801102611a3e0db8d651ac62b8407484511e2118f60db8b368a730e6c89d43db85623a6c11c8b351e190f1601d84590b8a1e04420877f10761ddc41c876101b20f1479186b10bd238fc26384c30c7a34b497283d91e36127425b88431e3e21e42b8868f0d2a0aa46b543c5807611642e287811082036425d8f1f0d6e14e212cc3db08dd011e02382591e41011e07180471e460f14789881d856a4a4a1e2c8a7078a235a007c0e31785002e2f38f1100f60ac478982b91e460a6c06580c701b61ad46c19187103a461434886950caa1d1c78d8f1f0b3214dc2a68f0b1ca60df40ba4009836e0cb400491eb2436487c007822a80130024005896c982b0adc5e3c7ef1e1d2efe35a92ca97673c245d7c3471e2d2e665cc80e31d592e662ff8f21019e00ec225825b00d21dfc07387f11e260a7413b86b90595131614e84c496f7141428888b6947b06e47848151147a3ab24cac05d01ca03320ebcf1f028a1d840eb81dd088a3c742ce8507132a1a2c8c9842f105a0f7c86a853296eb112c13184cf08612cde03d82a723d529f61118a7d00d92cd612b82411e2a0cfc7874ae187ca3932543c3d1036e3c5419f8f0894f746447884a73853a3c4251ec8a11e26036c129803b00d21dfc3f887770ec223ec79184bb09723c7c78d94fb142f141c78e48fb9e26094c06d82a30d6a0b2c468c2771e2115ce2b984c6916f052478443c5878a3c3c0718bc31e3a3c64468829f048a0c9ca7e8833106a44148ac8135001e088a1e2c2bf008e3c8c071805d057217fc11a82391d2e3c4401482f11e1a0a3c78e815d02a209dc78a8f0904a2142c4d8851b13ae3682023c8a702a23c241e28f1302ba3c543f78f0f1e3a0a8c0718bc31e3210ec8c9882f106647848fb910510a6011c18f83251e2e3c440e082b7155e08cc78681e1098b09dc45b9276808f017409a81371ca606bc0db81b901023c5c78f82b7019a12dc02388fa878b229c6188f191e3a10ec8c98833106a4784882915910a6057478a83c51e1e0ab42f983270456003c09a43c59e2a30c478c84c5063e0c9478b81c1078a2b6a262c0e322ba04dc78581af015206e40408bd11e3e12dc2628f1b0d5e2c32453c8d70fe7142c78e45c581b201a2216ca170861096678e80e300ba10b478c83d90fe62a1c789804d1e1a171479186b1147a096446845c58b8a3c3478c83d90c26117449888a1056a531c78f8507085e20bc41394ff247e3c6c24984b9229e20642f0851b189d10b649880e3114201740278a87001a0f7478d8ae1114e12e453985eb085a3c3c15c80cd035e070c0e08f1f1e2e16749198f1302ba29ec78a87ab0e46215429a4a73914229ca570c04f11423c8c2f48ae114e729cc2194ae18c7e3c4c0ae8f150d6217a45438011106620d4882883b1766093412c81511e1e3c34784927d0a162b1618f8134950f22845438f230c7e17a471f86b11e2620d40ae883b1e2a2ecc391824d04b218ec7878f0d0b8249f40f494da950f2284453842f14e7142c46b48a79262038c450805d106620d48f0910522b2214c5398a7b1e26229c5384a7b81c601740ae82b5298e34f478a80cd10323c7c78b81bd1e12394c19291a694e720cc41688a109763c7c283859d02ba3c54391853494e3036c35c84c68fe718fc79186b91142036c3f984bb09723c7c78d8507161a436ca7d47f38c7e3c8c35c893101c6228402e80db0fe620d48f0915910a6131c453c59d1e3e070c066829b05723c4478781e70bd6092411247f3a9fa235a3f5c7ef1e1e07a406d8839109e20743f988a723c220fc22284c70ae6179c74b8f11056e3a6478b81b71e121fac11b833f1e291fae12e83d12a5915ce22292dd25ca10cc3f58f1b0ae61a9c78f4a3d8bd23c642e2843d1c7e285e644863c93ef49e47864783855209bc3c1869093e312dcaaf49ef80f630523f7c9c71d5a1fbc12288d08fdf1ad415685f3114227bc3f788a71c7a1d3c34a49ef8be6478490f8431002646324e3c0db055a091c4c2c4452505235e0a88f088fdb45ac78440ad892606bc6b180ad1e2e06cc0db8f0b1e121534a7c80fb1ba229aa056c4b7015202b40d789e128be0f2c357865306ee130c7888b9910a11a9e35388a710724784427843111f60f5c00983d909261fb478c46a785461ad406d86910ca6235c21891e110a6131c2cd923d1e1606cc0d88f171e120adc1a386a691af06bc1eb90fb0a9a3c2c0d981b11e2e3c2415b834707991fb625b80830c7e3c8415186b52a7a4e9c2a685490ca63c2c5e081b303623c3478b8f090fda3c3c2f9823d0d2227dc11247ed80be06bc35a80db056e03340a980e31e2a3ab412e87ed1e211fae1ee8f1b07b23c6400683d70c7e3c8415186b501b6360c92c80af10824a4424984c70fd6235c78f953d0a922f047868e431e21))) (q (ReplayFast.packedGroup 6 0x5d407e8f0f018a3c241598f17065a0ca41a54175865205d221ac7ef1e2505d60628f0901fa3c3c1a5832d1e2e05d4153c137079905d60628f09036201e405580e9063e0ca48e240fd805a05d407e80db246a3c4a07ec175005a03f41a54175805a05d415b832904660c7c1a541758652179c78b82a71e4217ec2ff8175069703147848079036203a405591c482eb031478481b100f202ac074802f005a04dc18f834b1e26036c11991871b06032c7889185106e0df40ba85371cb22f3478d83dd225e10d42c08f1e854f03140b086130afa0ae419486031e1206c403c80ab01d200bc00c8021004e00b409b8d651ac6489488282a7234e457478f8505097616642739435046515f6a5e95ab0c0e1bcc08243d1865a230478b434b85620a9e016883a8493486c07ec31f046d031606280fd1e460ad478982b91e1e0a9c15d8f171e2209248c8833d8646054c78a42a7848e09143e78eac8493031407e8f2301f63c2c15a8f1301b6092403c80ab22ad03f612480fb1e1601e405580fd0652461a07ec0fb1e16031407e8f1305663c5c788837d05623c3c0f38249019602ac074802f23ee461413981750ca6195429b8bcd1e3503f607d8f0b018a1fbc78782b71e2e092406d8079008e3ab401680fd01fe0a9c19e8f1507a2451a19ec0fb1e16092403c80ab005a0cfc11b85e7102a479a153cd651ac6098412e8f211e2a0cfc11b86012a71092606280cb016e03ec78580ab0042009c05481b503663c7c78b89d7008e34f415b8f231d5a3c4c787824710224a0a062c0c51e4609240138021026e15f406682a71e1e02ac067804711424a0c75640c58492009c01081370afa033406780c51e2e0a9c78780fb1e1601e407f80fd015635946b1833d0ca60d2c78d83cd1e220c7c0f391910f92487c8fb92bf23d609cc0b488aa8697198c1a586f8867b15f40628f1728be179c1248027004204dc2be80cd019e0a9c78780ab008e22843ae8eac8493009c01081370afa03340628f17054e3c3c1248f230fde3c4c4ca8ead04963c5419e8964849303f407f857d004e35946b182a71e1e092479085fd018a3c5c09b86ab079a1afc19e8f13048a3c521a5c34b079915f60628f17054e3c3c07d8f0b00f203f405580b906521f444218f23097612e478f8f1b036a14ec4508d5d244a213c418859f098e1d2c2be48438fde3c4c0a88ead04963c54597839105a51f461538f0f06523c440628f1701f63c2c03c80ab01d204dc3e88f23097612e478f8f1b036a489492c91a122b244bc45c91908fa3079c07d8f0b015646342f987d113de20dc0da88431e3e0f745ccc4b71e35210e45084308457093c03640c581f63c2c074822b1086468406284bb09722e6478f40c584560ca407d8f0b054e3c3c07f80fd004e35946b180c50bce17f479082491e2206cc05589ee849304dc124824f1e26265475640c584560ca407d8f0b054e3c3c06286ac97333c6c897837d1e2122ae3298cc6818b194c0628f1090870ca407d8f0b036601e4055922484570ca479182a71e1e03ec7858079015606cc8f591e124b245642f988431e2a0c8c8df822b24c21fbc12580131e1a3c4c7568431086e1f1a421c2a71e1e17cc07d8f0b00f202ac0d991eb22ce47840aa88151b863ab2153c13d054d0f3e0168234854f00b411940ab8156210c7914139915604e2055cccb053603a401680ab097612e478f8f1b054e08ec18f88a1079e3c2428891a71157441ca7d43cf805a332c14d82a704760d1c6448f16854f02ac25c8f1b07ba12ec78f8ccb01d200bc00c8021004e35946b185e70bfe3c842218431105e46141538377272e44bc67e81031e150a9e05585e709723c6c25d8f1f19960a6c07481371e220a9c78b83cf17920c7c347cd291e1102ae66580ab053600bc00c8021004e00b409b8d651ac60334788829d054e3c4c78b89951d5a08d42f385ff0c062e647908f0d234a49f478a831f286a0d1c347826302063c2400388ab1e1533f630194a699973c3c1528f10998f0f742394cbd8caa3c42644c2a71e212346468832918a720440334c4f855e47aa4a0c9411e392f0e78b81b702a63c225bac329087d0f6e22283db037606e478b8f0905662dd42f38bc296eb0acc2228b751787039c19482db0d5e3c74283859d1a3d2dd62f98f0f068e49b21edc44506520aa403d9225228a360c8828777106e2dd45e185f31e1e3a6c9368f0d063e00ec03483db1e12144477d91a6978701ec154832919792dd61948d83106e45143bb84450bce370a59ac43923c9291611a8f1103c227ce154946a891b27cc2468f0e93e7179c2f98e331e4525b603d82772409229e8f4842e8653036419443bf8872291209bc96d1e3a04dc787850b008e06f40e08ead1e163c5c06c83be895f035c909444781ae0f4415088a68653011c7564137837e011c7848ead03823c5c0e18f1f037a3c2c0638137046a08cc22385e7063e3c8c40b82af0f520ca441f80d7095d04de0e08f17037a3c2c09b81ef1e220e4c1be81d513e61d644f64137808e04dc4b6c1bf1e1104de756896d026e070c78f496d9d5a02d4063823303d23c3412982571e263c54169923b052e0e6c1ba41378a2206bc18f8137220a1a2a223c0c7046a17fc7908233063e179c0d78f1d088e0504784850b1cca04da257c4af1e25235e288843291a3) (q (ReplayFast.packedGroup 6 0x3c340f480bd00c200246b28d6304c209747908f15054a04e430080c4854b011c22f423b80f600ec129827703ca01a43bb877f0fae1fc493b82c9074e451210fc5d90c9904e603080471d5a00246b28d6304a609747868f1503d234c41a080c580b617641848ae0812f018401080db008e3ab409b80971e4224c413086b908b20334062863f1e46087c25d84b904763c7c78d831f07a201f409c8f09067e0d1c78a8f311e2d04e6288813929f6000c41b87810401031679085e7008e3ab422c802101b618fc79184b91e364b9441b87812a85025e01080471d5a04dc6b28d63018a179c2ff86010bf63c8c15186b5044e08ac129825d1e1a3c543f591a524f20cfc34a86911e2e0ce478486530e8e1be40db8f1f111e3c6c25b8549012d08ae06d80471d5a080401a8007007a00ec96e8f191e1a20d42ec81e90fe2085c13a82ca844f1ad40238ead088a036c3bb87810ec221042b940c580420afc0238ead026e3a5c786803b04a608043bf87f111f608d410f914880bf0a7421a40219e263c441158f1b008e3ab4222822700be3c8409b80c51e1e48e4158914900422f4433682db0c8a249479140c5818a011c75692e5106a456441791f700be3c840f382a516b6223c125881d1e2a3c8c5e189f305664a82115c0471d5a11141948227018a017c7908009026e020c5e88f0f04563c44152875d04960b6c40e8f1505663c8c78b8bc3166e478490f84332446141418f832d116d08ae113813701062f4478780471d5a017c79086bf1e460ab4153824b1e2a090478686c11aca358c78883db1e3e08ac39f8285061a08544ab90e50bb212d49d3422b808e3ab478883db1e3e0ca4062849f0789089e062805f1e42011c75680cb04561ce439e8b91103a0b6c79186af044e3c3c75086450c820f3c78d84b71e3e0f6c78843cf808e3ab42228329026e4b948f08853098e2c34261859b1e32124c20f856703bd089e13a80471d5a3c441ed81e7044d0a9e0238ead0652261212dd27d052d08ae5c880cb247609d402f80c501963c840238ead1aca358c40e82db1e461abc39f82851e223c340f283db044f1e0c78f86551731080622285c4818b017c790881d1e4603142f98f0e831b115c2ce8b330b89059e12081e30076171410087c50efd03162f3805f1e423c4409b80c51e460aa403d82b12292011c7568e9b1e1a00ec11a81e100120ca41ed8f1f091a12dc3608f1b07ba2e4413a8ea1148a0e5c1cf87db0fc247dc0c28763031a461c785816711310316158929280bf24c402f85e7099e0f3c2f5805f808e3ab411580611e1e093c474822b018a1c5c030861324d2017c1aa8047044e3ab2062c22b018a030c15340c5808e3ab40308f0f049e017c1948f1705560312115c931008e3ab40048d651ac608ac127825b04c63c3c7868f1524fa07a41a0833906522b841e2c43f1e3108ae0238ead04563c3c788832916b6463c3bb806d008e1164756422b890e08ac4988613026e2f44ad580471d5a112c49880091aca358c1e28f0d24fa07a438b8ae11e3210c401e88370f021712243c931090e0f3e78783cf1d360f14786450d918a08d21e2c047078a3ab2243c22b1e46011c75682ad0652112c3ae422b9262011c7568137056a0334194845909723c6c97288370f02121c2678d3500763c3474d822b1e1d133e0238ead049e096c7878e9b1e19121e49880471d5a12e478d92e5106e1e0425d8f1f08b20ca41158f0f0c0a019c0238ead001235946b18003007a00ec78c8f0d24fa07a4570831f068a1a3a115c04704563ab221ac277059510c621c88c886f33c3c19487ef1e4612e425d8f1b1e3e22840238a171d5a133ca7d421f857e3c8c25c8f1b09763c7c45083dd00fa07841948009026e087c0f48f0d1e220a7413b8a3d12da49648f585c30d724a448f08e43085e10c432b8b7b0a1e143428881631e120de45d743d1837206ec5d943cf826e2512124c25302eb039c78940fd848e036c45a40c59e1206dc3f640ad8546036c788807b178e02ae78e8449234a34c478b833f1e12142c0db8ffe804f16c42f14021857217fc8a4400b856208d42f38b7480130f3c194804711423ab4267800b1e1e2284013802104923c8c0ba8f1f298e3c4c1e780471d5a49942f58f210bce031478480ab086a002419488e5090e06dc78b89e10d7612ec07e8f0b005e53ec2178f1b002615340568488879f0924791800b1e1e05d478f8021004e011ca638ead048e3c4a124c00902ea3c7c01082491e2610d40058f0f015617cc0138e7f01ce228425b82db1d1e3c6c3578835107e32f4348424980162f1a004c43500163c3c0628f0901560ca41248f230be6002478b82b3182a3c4a124c43500163c3c0628f09015603a415d8f171e2206dc1968b468017031478487f3008e3ab412485e7018a3c241e782b11e26036c0558f1100f60adc78b81b723d6478407e8f0b020604046b28d63001610cc38a844b07a109260628f090fe60f3c1588f1301b6031478482b71e2e06dc788807b015603a40168248879f10d40628f0901d200b40238ead088a0f3c2f38433106644145628232886b031435b43d18df217ec790434b8bce08d20bac0c51e1206e428880ab01d20ca4472879481fb05d479180fd1e1e031478481b100f202ac074832928b6471478f831f07a105d607e8f0f086a) (ReplayFast.packedGroup 6 0x1f5e3a48a628fa71d2c53246bd8d7a1cfa3e8c2e323b11f3e2d880b28f9317fca9147c5881a53a23cac6171bcd0ab625b82ac8f0706140c581c90a9d1d8e24b8f008ebb1d743b18a248ee7403412b8ee68ec7288c3ae83f114311d7650a8a228d83037c05146bb821647d235bc4b50ab62f3425646ab8c8e499a354c6470bbd1a9e1d283b117cd1a5607687988d230fdc9e6465b81f24bba1d7cc2b0ee64f4a1c0c65b075e0e02347c2e710ee4dda332cd89041a075a331c0f5030d195e07a81bd030d18fe028809e8c1f07ec31793568b8b0834112c7390e7a08942cfcde50635160627384e521a5143e56b850e8afb19ac14b84b922f915ce6708d028a8b3b741268ec68a1f2d2458a44cf9dba3b1c125823f1d9d13163398664869707ec1a58306891f00b400c8216891b4fdc2e444878cea0e5c14b43e987d2123a239c98d04c9116633c90cc88971c9c6fd44478d2e53ca21ac69b146d0f7e71187d287b70e6ca1f831a87a30fdc2e343cf8dee1bcc108841d06361cec2f143c5883248a21d3c6972b590de6173837302420c621a6c2e706e636821a5cf8f0b950cf60a28321045e08c41a3833d09c214621a3c2e706e636843e581d507950cf61b9834106790d0e2dc86068683015c026815e867b00cc08a94da8653177c39d8b4e86430b9c1b9913e861307ec7f742cb85ce16bc9dd932a85930e6c6e742ad87c22f32153d1fd07150a9633d86ca84e7020c03082b92691098604184b71cf9002e0058f5f1e7e09dc7ab42498dd21bdc1a9423b8df646f2115d3530b5a2232062c0610189089e26b937a844b102420e84f9140d088e394855b043f1bfca66420188162b620ebc67f0bc5068e1ce8d76831b1e6c087417584d2551a09cc523264504de0e7859681fb19d433540c18b7e02ce23f8b308157082c095831a812f1bd43738350808f0aec8ce403d89464e12010c0f50345002e005905d04f64042005c27d04f24022004c05528ed001635286ab097219aa001c0030042039c5398f128007008405980b1008e3ab40048d651ac6000c0028f0f007a025c19d834306923c5412e82571e263c340f480c500163c6204bc021008e3ab455782491e19017e1749514807b02ac3bf87f10eee1d843eb8003000a3c3c01e8f13012e0d0c1a480c11e1a3c4401080cf1c86017c32986af0d6a1aa479140c1804202dc05980b1001235946b181e9018a3c641a58430812f008405587770fae000c0028f0f007a3c4c05b81371e22025c5578f0c812f07942624005807a3c4c0608003012e3c240238ead11ca00140dc8f1f01561ddc8c789c71e46230418f8a7a800b00f478980c1012e3c2401080cf008e3ab48a291eb235a45c43bb921f000a01b42158224818300840238ead048e05d2001c0971e12008406780471d5a3c5c0db80c11e1e0cb400140c181fa3c4c0608f17008e3ab493e8f0d0076008404b8f09036e033c46840fd8182011c756813904a6091c07e8f0d03d23c3a09cc021019e011c75680971e123c5c0db81390c1e3c3a09cc0c1008e3ab409c803b1e1a07a40108169816e08ca09cc0971e123c5c0db80471d5a008406788e5235903f601080b7008e3ab412382331e1d03160f48ae081830c7c04b8f091e2e06dc01080cf008e3ab4001c8e5228a47143bb800318a5025e01080e7012d02ae01080cf008e250475640979e3a025c28280c10eee1d8445094fb1e2602ac787829f008e3ab401080cf048e4a0c791918f016e04dc932842f0bea17bc003801307be088c18f81531e2a3c44190832310363c5c44388c1119a3c7c86e818c8183011c7568f1301563c3c1238021019e2502055c097028a3c4c01080cf016e011c75680ab0eee484c4fb40ab812e05142828021016e02ac2f3823881571d840238e571d59025e01080cf016e02cc05880471d5a002409b8d651ac6052401e8f13012e3c3c1a3833f069a0d1478b8f1501563c340f48ae11e3210fc2f38e968157011c2238eac812f00f47898009026e052401080cf0172011c7568247088a077403687770b2e075a01ec0e700433c4401e8f0f008e3ab40108247053e036c222875d0bd63c842f389c71e460de40f380971e2e0aec05580c11e122d0404080831e163c6c1ee945f01fa194c3ed883d04e605a423940c18576002409b8d651ac606c40dc8f0b1e3e02044f080cd0d76030439f81a1015b15140c340ab807a3c3c03d80471d5a1114010829f048e036c9614097807a3c3c0f3807b008e3ab42228021053e091c06d92c3008e3ab42228021007a3c3c14f824701b629f40db8f09007a0cf4787403d8042036c0238ead001235946b18061012e02f414d82b9056e3c8c7888f1700f61ad4222863f04763c8478681e90fd600f42f38601044e1a54348825d0e8e195478a8f1f1e3603143538b351e3100f60238ead0042036c04b829b05723c8c78882b71e2e111411d8f0d0c7e3c84056807b043e34c478c803d027209740558f148273011c756844501b60802056c09705723c8c0108f1100f60adc78b829b017a036c0238ead086e08ec7868139086e036c0238ead044e179c69880ad04030804917877f150e1fc471e40ad9a6207a403080471d5a002401a803d00663c642018791043202b429c42278c7e3c8435a8227045504e60238ead0042036c04b829b1e220adc78b84370476)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c5ca1a860900de19424d7c05d078e3574886806f0ca234b212ac1610f0a33d415b82b31bae05440ae825486af31e42908cde84ab351c005c64b0c2a09540058357136226e429189ae9ab716f4242866c9a9f1dbc07181c103bd351e0268bb686af429c7ea908d20de414c12283569553038c0e081df01c6070402e85571552033404194c50de61bdc1e5866b0e763972554c4831a8d198637986610aa91dbe0b08aa90ede1b7c330855d0e52070439f839911b239aa3b7c16100ba038c2ae8d5b1552020c02386670cea1cec3b787e11a9d35761e3939722192aa62ae81c10aaa1bcc33682bb1551356e05f84830aa615544eb86f30cd9353e0ab939e9a8f155c2c285529a770ffc5224d35a20e27ca447c07b053a47aa343c687111d34be2b086cb096203846944d158cfe191c68a940d21ad123616081f90919152e2a592452b6213f2696c6eb0dea1822694c4b1245a12aa40ac4d102ca2052690c73b2656190414286ca92a31cf439d8950998f12e48bd461d8c3216a430e45cb8c36172a62bd37b0de63692615c36923a51ebe17987ae973b05946154947985615de2bb8b5a927307240c440c381864bfa499d48724a522ae5948b9c8f6f038c11441ff8f8207fa1aec64323c5030e1cf839b0f6e030c3aa835c870712e4244435d820e3d6497b874f1972042c4d440c381861edc66383a505ca315c1cf839b1266504c1ae83010fea202c455838292671d543db40c38f6e030c47cc74f0eaa2e0a45bc74f0eaa251a061c39b073e315c3db8cc71a521cf473588f90b4a0e5c2c58933116e162406181dd1a420332499c7191eb2052c8d548f9828a39ac38c851b0a32162c2c486f7072e1cec46c835911f20ac4168914891f3018439d86c705723a5c6ac828e91b30f2c1599312916f23644a58933127223e41b588b69a2b34542ee4d298e9e1eda096c02f003a04b2690c73b1afe1a7c3634cc7872e44c43dbccc71a421edcaa99334998f1cc41cb87b71a4234a4697839f18ae3d64083827506021fd44058cc71a6a26046968c169a6b0c043fe87bd0e92260c89e8c189a5f0b7c17082e31d0a2c9a696cc3b02ca43a4aa98ed297bf18bc31c8bde9a531edc7ac814b23bd34861cd92968f6f1cf43db85a4916f0594a68911b116d34566c4820f0bc933c6a0693ac95ef05942668cf08f6f15ac62b839f07360e5c68a8af718821eda57bcd1518ae0e7c1cd82750e922bda678d12507052bde876898115ee305c6018b5302ca22dc67892429a2b315c1cb856b073e0e6c13a8d1506b634843a487b793062e5c57c8c1910861eda690d0ed13022bdc60b81a70f6f05943db4d15872e162c06181dd0b1234540a28d058e32341268fc2cf0d8d34560668d0f9d4e2472061c1450e320184061851907961bdc9014d058a32332e12482b7138d322605e943b1911331e8768749172d22ae3a788aa982b2d543a48b528be317c41d8cc150762260a65ed1131b71322638c919702ed259e3a48ed287630ec44b34c5b89ae383a3dbc1930f761edc3fc912127ce0c0262bc73d1bc24bfa629c8b71971312e7698d2298570e941c14c1587520e944b54bc98dea20aa3b9c773170d0c261718308978f1bd417993ac93870dac4e14bc38bc6009ca88458d89be4a640ef858d0aa12ece09f91de975f160c92445479a920a3a26ac4d50a8d1e0e3c1855496d31c1c3808b689733496c6194b8b99c233da091c117024600ca2fbc7090bed2dee14f8e50925f1bf44974b7588f654ba5adc3631a092d262ab952082f300b40bc4a63848e298a12cc49504b10f3e09583ce84471a0411146a98cee1aa21a1c715068502ae1cd80aa968f15949f642d79d260b5a5a0c67917152cde0689530966b00dc6874b338a0e464a597c5591b0d195e0cd8656963f19bc68a4af389ae552256bc07f2ad12b163229272953b157c2814a8780ba536253ec2f3288929ee33b934082f300640bc49bb85f626ea539c557260d298e15f8e86948b156ca2a4a3d8e5244a251bc66f291918ce3808632944b18b49884a2381264aca2b8cc4b18b615c462b486790ce51ba50bd54d0429285606f8d48940f037c91349f780ae44da4f9c1b1251d27be13c953e834b01541f084a3084502b60e480f5034a02b24e8c54d21f5271e3749262938319dc34e8a9c8f8711043e1498d856e08e219bc5a90c2e148c19b4985824a36ca4b6c7111855232633b88c8866f0cdc88a494589220a0a4a0c123082613fa492c22f03e523ee38a84d70a2523a63408d7a91cb16a49e948d187ee0cdc99148cd8dfa384a464c6470d950cde19b885c918b0fb49b148b98dee0bbc1788185296522de0858192916b107c212805521e522ae67b81651351228658f932f13a20dbc57946878d0e34643468d1c8d0f1a1c3448d16911f346c69186851a4122361b99517024244ea2fbc5ad0d1a17da421cc050216260a3b9c77304a209147fd483f881a372a41ec9c10d9520ee2b284fa8a2b13647ac85830296145241ac5af26bd20c6171830490570d4c1aa82b70a19206e33b85de902b11a44388658902305941c147f38b520f423f7c2e72775009e3388026868305144ab83412876524a3f6c2e511651fae89d8b4f02421e421fdc04107f620ac04547e181661bcca924499893208522a2c6dd1365133e2a284ce865b3fe4809832d1f45) (ReplayFast.packedGroup 6 0x33e2074c3e710ed017616283170e763f12021c45b008624c421b804d02da07a402e815102f248d4698823528c250dc364831f018e032c14d86152a960a242ea84030bb6103420890d7285a50ec074815d02ae0d4ca5e8a0702d2044c35886b91ef2417c7de908301aa35da089c0e90d9218542e08113094204c409a81b70342471406a8f5c826b42ec83e85e9085904c67eb8fb70bd2180a089c0e90d9218548728c9b0226166c0c48537033e04c405484c710a621448f092bf026a06bc1ee91d71c7e125c79541358a1604d2098c13104d505a60f49461009a49bc0b4821284d709ac0d7cfd3035e3efa135c07d21b20f7403e8fbd1e4a17a4135419f8f461eac95f884114e2131c06a8f5b1e9a22647b0417988b605e4192805d126201c40a88717009a067c201943b02ba0d4c02389c11cd51dae4b0872392a60da44c0463da84a2c8a31dd49717e51146291852d14710c96026817903d2055ca6d419f8e2e07a492586070f2208642dc839b111905e622d81e904660ae4ad58179009a05740ab82c482f305440f4845b00ba329411982b90536032c0638aaf24fa179c0218931086e01340b685c10baa103486b82890c0e03a40bc819f0d6205740ab94bd140e12842168fb720fa41dc82d8f5d036e0c9406a8450885b180c0d090b3085a425a301cfcf1f8210b61ee825f0859128603d807d20d506860db80db015e3cc47b484972141067e85d8fd720e2430484781b700f654cc06d876a82f30a2422d85d50c0e4394208840d0bb6100c2e086c92a963dfc2f3843702f2044c67a819f0b36068425090892106180c7b044a18d7212820d0c59b0d620684250ca7110a621fc38e863a834305740d08723186e2e041b18a608343142c7d9419f8d92165c64d86b90d62422469c8f7900fa569a089c113297a067c0d0873e82f31b247bf85e7094205e42cc81d9193618f435c86b10b3a424231ed301199112863648cf509421ae4358908921063de4301cfbd00fa0f740db826a894333743a48cda858b07a43c8821907360c5a10eca6113720b1450841af8e461a1a081cc25280e30da030c2b92b55010e0ab804d03d2128415c927929b607a425094370bce010c10e843702ae18f4030808100fe05447be8fd11f763ec47ce8f292a66036c01f82790322482c41740618bb6100c25082b924f207a4a1b86030086087431e804d02da01745e390d700c23fdc07f801f2869018686b8403286e180c2f382b9086e377c7e88fbb1f6250b4030810300fa54cc06d829d1f3a47848f581af1fb222ee25d85988943010c10e863d02ae01340b681e900ba1b242508d5f046a518405e80cb2a96536c2ea841121ca435ca16813d1faa3f447dd8fdb1f62195435a8d1d19aa148c65844a18086055c31e81e9009a08cc5578d31016e56ac0ae84a111764aa470b839b013a05447dd8fb11f963ca413c844e91772b6c0a88fc2894356ac364804d062e084c10c85d50bb610342089321052a33d40ec8adb20f242b485386b5193508760ab81e9009a0f8410e88bb046634c406582890f220864a79839b0916128c250829485130f8414448bb87c2055c0f4804d1abe08d406594db05131034872848a843b0f84026805d03d251dc041816d057212e493c821d28762cbc2068d5c8087055c0f4804d00ba039474d927d05622b24a6d8d5f0512100c20680431ace12e48e64043809a18f493e815703d2536c0728ac904ea3a6c6af8603050e0ac40b688bb086e01740a8808f1efa3ca47e88103007e3e740c880428c7b055c21b81e900ba04bc46b927d04662abc6988ca505723dfc36485e71aca32ec285843323c228fc7c58f8d0c7a3e6251fd5892aea42f4840815d0d6a426466d8367147d32ee7cd90b902ba32ec8534d658f56472441b8d650a1610ca46bc31f02ae10dc0f4804d00ba235c91a823528c250dc05e80cb29b6100c20690e521ae122c0748d709aef06dc2284d719ae204d4098850b036e42e26b8c7ab239220dc6b2850b29f641b4843863d21693596846906f217218f606d863c91af10dc02e85e7046235c43d588371aca235c219850b2186038c1304d719abe180c18f8157009a05b40f4805d102e536c6b895890a163a8c0818ff49ae336ec0818f829acf020c25c8489178e0182081c4030102435c08194349abf055c6af4d65886654cc28590be9ac703e408a8e490431357e9258d5d83d20134a6d416983d2013402e95a3072e49bc62e838b043200bc2d982ef0cfe33c40b442d981ce0b626adc1c30b49353e27b90f49a03497c6dc85e2895312a46a44cb781fa12e4a6f4c9b9936340466d851f196d351e33a85bf0ccd35061cb88b0854f0a9c1c9406180c200cc11a823309ce3922597c4b9286e45ec2738cfc9553060c273810492e30efc6a08bb4915b01e445645f1888a49921d8c5f1076225c22e5c5a903f6172a543c56f0ada31524d8c5bd0b7e048a465c6fd119526be9b88b2e8edf0c9c7f1416982d201ca330c9bb13aa07e40fd8a6e84ab013c213406f82a24752005c1610ede055c0ae872902a2375c55480bd05660aec15b87e121ca33d46ad8d4f0aae1e1403786f30dea1b7c37385b70cc204141aa83c7150e1b1c6bd800a80df05843b78aa90576356c6a790e50fc20adc05e815102ae057439486670e661cec33a866f04aa26bc05e805d1996)) (q (ReplayFast.packedGroup 6 0x1ca426c86f88c131e9416b44a98c1208c46e287d717be36d44988dc90d3a379c97f80b51262184c4a881d91ab6117423187390952010c3658aa5258137263eb86090462184c6e487d717be36d430482311b8a24c43098de7016a3b7a304cdc50fae2f7c6da89310c262d6430481cf1bda1a7c6f34ded9b8a18240e786130fae2f7c5ac8db512621b241598de68c13184c3eb8bdf16b237146da89310c121a7c6f381cd29c9379e2cb8d2d83ba0332304c7170c1234b404b815306b137163eb92ff0c2636ec34e9594994736ec97f47698ed20d4264bcc97194528b65158527145936ee498861303ba56540ea8dba9b6b1c5c30981451b6a4bb47bf84df1b8a070c91b43c387820f0c0664de58e661b2a6f1c7491bbf1d545094dd38e92284a6e8c46917d1373e3a48755142618bc6144bdf8eaa2f7a6d8c6791a5d10660958db0880b159420c84fd09f6101409144198aca136c66a81230832140a6e6c597039215526e4c0b91dbd368e1488da30529371637986069b8719e43614bdf97be562a6dec9310c2619e44fbc83d2491108e579842318b514064fb85009b771a7c0664b598d3a182a3ebcb590c5e189c3eb4db5828a24c43098f7f0de64bb4a50858b0b1208c4066807108c536c608d80329b5b10040914c4d85e652fa5acc751250d22961cd82e728f60dcc4528314967f0e5ca704b2991564ffa2b7c5710ade15d462648ab8e921d545f346a3824a375a2b4c561197506b62b481ac8d431a8435180cc8d4f22ac59f88ab0d4e2e12455c8ab074a2ca45ac4dab85ca0e1613483849b47014c10c465f84d2197a630c2e10f290dfe1bf8c60870b11a42688165070a1502486cc9b08b121ae435854090e321c44864da1910221e49ed4d9982ca432a6cac125122d35ae1348d6a9b230e6ca8e83170416081437b8b471acd363e05b90ea9b1b363424b84951ec9363684d849b1ecd1d8e3b1849509363ad26c5c1870cc6123c02f488d81c2028a246c5a9010e12322e5cf8f0b9521de0fc83330582222c3ea88768c532234314405d911a01720b4c88d02d104d6446813484d72234135419f911a067a4d8c88d136127de44689f6824722340914d15911a34524a8c88d12a132264468c8899e322346784bc7911a2f1a1a0c88d068122e644688b8907b223441e4545911a15122e2c88d0b890cf6446833c8597223416543db911a0f6a2c0c88d0b011996446866484c32234130465b911a196a0e9c88d03a536264469240844b2234112468f911a1a3a21ac88d08690026446800895c322345704d87911a5422023c88d008d05de44681769b0b2234ace4d83911a55b26c0c88d286935fe4468d8883b722340ed4d7d911a4b5262ec88d18b935c64468dbc9acf2234a8b4d65911a531a6afc88d28ed1fbe44687ee9abb2234a1f4d59911a50ea69ec88d272d34e64468d8c9a6f223486b4d1d911a39fa683c88d1a7933e64468d7e99cf22346ac49d7911a275a66ec88d21f1229644688a499b7223486940cd911a0332019c88d0065335644690c891331bfc44c4cc9a762220265dc681043d32c636e94de994b1bfc1ce844a97e32fc4a05494782ca251a0d6c39f0136339c0d68467270d31d662880df1a5231d404e4c9b8ac219e49248c5101be06a46948c75803a43ea632c4671681176e2ed8d2494370ccc0fc82c10bb7176c4454a1985ca1c1c44846d98c5e185c50d437f8c462862192c5ab08d213341fb832526461b6442e837f25e9318e2348df692ff119c4bf4bf9805a4f3a5d6c10b1a02000a5bdc88d2a4a060c6cb847f0cde151433489d7012648425b4d36d01f92d2e052904900a6009a4f0c67308fe02cc33485b713c12d166cb86f301652cbe62393f318c91b7644686dc92e3156c2c9483b8cf243ba3e6c40510751dbe3e68b7a824f14444b84119911a049c08c47638ec63aca196c32d0ede3e7c7d241298252068c37b9036964708f469b4acb857e2b26043828294e31a0c9e84a6b8c3646d2528c61b238528fe37b92569473155c2254a1d84823ea24efd33b060106be0d78fc8916f16649b7488d916e22324aec5f3203d247e33d821e911b223448f49198a46445246bc2531db5229e0d78fc691330e5422c488d8e9224623ecc4d90fb1189644686251a0e18c463546258c4a186c632488d943e294c30c8a5890ff1bd437586f10dee18349e095aa90ef186c86247df81c624d428147ab8b6a07a42ef4637809601ca315c65520e918a604092ae8c071cd42d245db8fd209fa2eac5d5143a18dc631863914a117562ea8c752a8a29822eac6290c6e18ac50f44e58e922572021c7b702ae010a006cfff001a229a250c6451cd510b62a484b728ad0a9e1538a6a817702ec6ea83ca80bb1c6428c91df0dde1bdc1354043808611740f4805d1a620134a6d86471cd50c96234897e858f303c61d8575182d0b1616082c715950a263828b68811b125c2609271011909ae9da92d080bb0574026805d00e21f7c73541af8a22142c85b4113822606bc6078367140506be1b28363148106863a88a0e8227277c5b3836f168901864b38bac80bb010c0f4804d0226017417380610465067e09184fe82f30b9c1b9835282db13445fc41698e521be409ac4e709ca00ca098c13116e627941b78b4a826304c45298363184d04c61b383651411044e02682190b5e) (q (ReplayFast.packedGroup 6 0x353e2158af09a7349b4a9186c68c43091c3104a8d955e49ba545c7290aae247a4ffc9ff03f22a345f88a8a93ff28045f889fe935b26b44df81f914d13456234914d10b92b7e1728ade994f1d245fa46238dfe188a480cda51202329c8ff49718736438c33281d70dea02aa20cc6f708311896394897086ff0dfc31249ef81a227ba661cc971a7118e63238638998321cc6d64b69872e2da2651c3e31a9d0b6615982d896eb156c5ba4c978b6639325a3c4db168d15f62be8666867b1c5419e43af8e220eba63ec72b1af922e617988b88c1f0db4307422b8d1a08aa347c6ff0d1d2efe1518bbe98bb01fc6c2457b836a15ea62ac6752b353126158954097630b9ca8345c59fda1712332cfed0cc92e8e9cc8c5c97271d241a24b63917e22f45afc5ab099653ac9ee4b598cf62332585cde7091603247008dec96130f944fbc059084d23b69958e6a89c71be41f284f72995068e7ca89f6825323b409484e3034502ee05e80ba96032c0462a852318912c06294852f193d0c460fa831126d2173a20cc2eb08320f146ae416d82da2fda0d6c3ed03592b2e60484f117f9283e0928f5882fb05f473349e793ce283c1b38b50900b0e545c943618a46132c1b046c982c20652296c52d0a462c2a27ac2e109e918e620893a28c430a7c8db425ba25613c4660417d842605f412d80b50172273212dc62104b618e49718dce84b705f416b8acb0c261884065867b0d3a2d643648bb10466201412d4add83021552565c17d0cf6184c565929a8ebf34541cd875e959705f4498861326060a946dd81c319f12ab69b885528ebf08345378115063512fe25f875e955316b4234865e94f3330c64b4a6f8dea0bac1768a259a6e372a0bec61302fa289421486771c8928960be8a249413282430b862f141527b617b8aa8938313346cc49959c0e33ac28d49939c020c5a362c31709c7104c2008d5c874b2d7c5fa83a51745093ea1c8a9a82fb05f4109c1d9260504661ce81191aba0c5a0e5c1cf0396146a0bec2d71262373c10984e30c724d8c20a84031aba19dc99582091c6e27041278395221a060c0be85991945093e31c8dcf25c624c43a482d704264cac10493632092270433b86130d961b1494692c1132a1d546f1920d068a2e5c54d82691d62093c7a0496ba5b6284c1b38b5492c70594967436586ce0d944f64945803a027238fc75509cb1d245aa42138c72184c6e794dd25c64d8c99583ed082a07d410981e91cfa0b5c38f912d128a0d9c272874914dd139627287491559139627282e11cc925163a48a788e3f19dc3098e790e3e0d9c3a4871d12d6258c5808b0916221b2c0439115057e251442e496ba2da1fec3fe849110be25ac4c99115133125ae35d8c7d15961b2a38fc2d70e921c7c38e8b6312d61aec56e4e7d8e2a465273cc7490e3e1c744aa89d50d7628d273bc3e5084d197e172865e9cdf4e8424e4e6d8eaa2fba732c71d09e9385670a829089eb042c27a4e5d824a017a727c0df0529065e0b081969b93379c6eb48cb8d02232a43fc10b000518e66f186391155138e995820926c624c42d786fb0c261c5443f8dc91c9e0f1caa586f909c62b82727c72b26564d8c02d85af0df61c547274e578e9e3152729c45925fd39462ab87828d8b49f436282329c9f0f946be4b718e921d4c5b8487f8dfe184c43f4e4d880e567a71fc0990961388607f83529c2708bc1a84a05929e27b40b28a048d6f19dc41f840d0b661ada678c4e31c410b5e16b8e66994f16cc2da8418945b19fc678445188a228b2254c37306510b5e31084a90c260b5c38b932b1c4638fa311c39d194d18863a48ddf0c4639ba1a2c75526c24b3216bd303095219dc498861305ae157ca5c83450c425034708ccd51bd3048c92b4d2f8abe348625d85a48c43184c25486770a034a3488f86ca868b006420e8e130c2652e437d89310bba1bcc37686e70a010b5e25493fb2606184c16b89f50c4212a433b86131b6e4d8c2d79559197a37a421484a90c26492c34e932b0e2e465402189311a0e1c5c8ca801f1c920ce41a2815e93eb19dc37d8dc3251615844fa8d2109724a6c9338285089534868799141051611624facdc30df64d8c995869d1a42101c22c8e1128d10b5e25493fb2606188437d89310c261c5c9b1932b00b627d4017840707c60f844ab9049263e46543478043003e2a7c16b49f5a6c64cac02d85af0e2e19dc37d89310c2618344fa8d59045e370c9458d2f02d21a5c34e91f91a8939165c8929a9c7f184c2314e3da86e199a71bc9310c2634dc6bf85dc9c6705041a74e238086465235bc4ad0d6e2e4498c4e218e32530a4fac677238e27d42ef4e1fa74e4dc270ad3290529384e49886130bca177c20e8d7e98db1edc0af46218e9218846364e118cee1cac39791cd11b210a42588287258137ee3aa92aa88cb4124a5d846491331cac44c4df98e9230ba426cdc30cf221346974dad9bae36b46fe4c238aae1cfa4e6c9310c2619ec67c86ca933f267c4e64a099846188c5044d098062007410b46d98db23422254c4a9144b28943a48d089bdb491c25b8de69a1329543118d0894b7052c1a74a258e921b6630b862f14b50dfe51286d9144a0dfa6f3c4d90ab203d63c180f50aa9372634e86069b8b1bcc2a74db5816a4ef25efc66f0d2e1b0a3ebc6fd0df21cbc27e47a58dfa) (ReplayFast.packedGroup 6 0x5b4061852d0df62b6c9818f95175e492422c883d18a2191c1ba91510f3914b60b680c3068a19e40be813b260649240ea858919f20a440fa87491bf64bdc6209560868b399c3aa816d260614b42fb81d90cba283c383817d0e9223549569309068a2fd4266846912d61adc5f3852f07e21dc235bc6770c8e1b2c2328f7717224af232ec5570b0626542c1851b25e2054c954452d9cce1d540b6930304261adc2fb870702fa19742968749255a310457c9309068a4d0c5fa82e12a3e133423487fb0fea21243b6849d118a52ba296c16d260617dc10986b718b641249c2874926120d145fa8c4108d214b232ec749188237fa2fbc7550bed04ee33d813a8bef39ac0b6930302fa17dc44e891903b2083432e867f28ea1d243af932b284630bc11b92ad17ea4c246f188ab044211a42979050923339ac0be816d260617dc44e87490e0e4fec35b8ad3255a2be4966884326120b84a8f84cd0fea1ff43b6885f295e2314279489d913a39ac0ec8a8b11ab1d249568c29259a2fd4984958f07ee1334234888111121a44890884b15724e42463c52f17e122763a48af91852558c6f146b78aae2eec2c19371132919762ab85830cba1f2c4ca465d8aae160c4ca851b029e017a2fbd30302da316c735936f0a2a19eca9e855f0dfa030c46685c7a6fe17161e3801e8a5b0dd47b3450f8ea6306c58b8a910a1e4f52293c7530a1d05b63aa816c8a473bdc77e86551dc51406323883f0f8a16d49e186b689e34544618829885eb14b458185271609048e08f83971cb60bd409143018abe29a4281845b10090b261068fed0736466c18a8403082a35720b6ce670e9225ac3a48523260605b418085012832084c383817d0e4a0b2460888bf113a21643a486770e0e4ab4265911509e20fb40839363115617142e3889910762d048fc84670d8e1a0c32c865d0b5a2e3a2e3c8bf10b24e942158bee8b8b19dc2f1805f0b4e1fb45cb42c9841a4cac608820d117e21644b8891909e20fb408382c903ad140633b86470ebe1402291c30102da19dc98182130e0e1a8c2af81250b8a373c92b94850a06132437784dd07da105c46688d5072a336c402932b0a462a3c6058c0717d22aa45c445238b8e14a429145c792e62f845c285c70b5a2864423452386b61c1c0be8725117e230c422887d0bee171c2158a951cda148c60945c795122f6c5ea852388d24d42180cadb02da4c0c109870702fa0c0429185c70cee191c280452382fa4c0c0b687490cee373c1ba8805020e304433b8dcf12661c1c39290a7117e19043fb8f81118d0c0638383750602148c2e3d4190e4a22fc46187f710b221f44a785c717ed253e956911507da4d8c2fb951f118f353c57145238e92148c459c8b325590c061ba87490cee1abc3838dcf15be201408392f906021ffc4638725182219dc6e789338a5222aa402c55f0fbe29a22fbc94f0bee25f22e3c97715d1148e32390a682db05b41b2c74912d505b60b68dfa86c315842559249096e0ed20b6c36506c21c1c0be85ab0ea205b46008c0d1c6e132c29188bf117a1fb44028b5e82db084c981836106ca05b43a4870702fa4ab449985ab1106171c69283d122b60fb4455897b17d2148c4ff416d8ea21c1c0be839b02da30046068e370a462d8a0b6c7490e0e05f4956816d126722fc39288b38a4630420b6ca8b02da0e6c2d5817d110622cc69282df03ea24cc18d497b8cf243bc918845e92670e6c2d58a8b02da22cc16f853d82b20c520b6d40502d90d961b093030e0e05f42af812509fa140c26483ed0a7a0d941728e8102610d961ad87dd06c914f66fd81250e0e157c281874907da05f447f888110f6448446187252836049435182010abe13f4264936f0ad64c244998dd10a7923566ea88d492674c244888bf486c32b6c499821306c22bbc4bd8bfd15ca042c3fe885f15950d86499817d25ee16ac1708fef03f628041b08a0295cb2bbc4bd951f17f924ce56d893294d3495c0af84dd03aa05224afc39705e924ce981870702fa257c45589331bda14a439288bf0fee2f5c0838a691cf237ea499c7510abe1c1c56f8933020e495c28184c907da3a12499cadf0abe1bf43838bed15ca2ffc6048aef184a14a49bf893317192ffe2d585c7271a1db2572c707111621ec3ff88c315c92fb638387f5117a2b967c087250a522ba24afc2132606157c383817d17fe257c92b850309920fb47428a6985c24bda4afc10712be25ec5498e65282e1ff420587bd0332021c5f6495f820e39fca0b88891116102c3de87ff1f02257c5348ae5010e06625ffc7510abe1c1c5ff92570a0613241f68adf1d0b37ec740c5ab22c12b7e2af86fd05c22b7c9bf8af497ff041c5ff8dfb1cff23fc1f6941697ff222c3ff8bd79f024bda164c6f5059125c65eb842b17fd17162e28fed041a25c41649485083a35723afcfed0ebd39f6654929f2a3e2c5a4bbd51f12ed39e62d58883116623fc2648fea85eb0bd488683b70cc539967c08aee9987325c66d8cc29c9b19fc10f4e378e4a148cac84e078cfa4774a744e0189b2514c9234dff8e924bdc6fd93d5153537b65748a8f27aa30223e2c6470f89373e3238dfe95bf0b8456f4dcba76e007a522c67d080e29126ddc1fb26151b4617f86d10e4936b66ae83149b3347742f245f7844217dc4c14d85881235726bed0fb26e1)))) (q (q (ReplayFast.packedGroup 6 0x319c2d6816316ce2cec4b48b8116ba20545b541638b5a269c17281631122187c4084c6798ce34620b1c2210b5a058c44886851023203c40847d382da1f4a668c2371a62556a389d32519591c463888b670e1e2de2388c7110e2633425abc3ef17ae009a526c1151339268e6138a111346300a4cec20913391eae33882370ebe1eaa32fc16d16fa30cc32f89a49347268c54c4a25870a15da4b1c9631371268e5a98c2d181e2e5417287110b524d74199445188a22934520851f146526766bf8a2492df05b49bc49199232287a4b1ca4714ba254c52089e913f236ac513465f99de2f2a2bbc99d1316265c4b789a312d226949f784690e1e197a1c2cac30582353c6c0896305ca33bc86385770709258e5ab8b5d16ce2dac5be83f10a42258a677ccef128e345a6c0cbc516762ee45d08bcb044211a40439033111a3d22561ca7713712ad6323895094ef29dc5618a8512b6251c55a4d4f99422d846578a33128e2e92543d2571b7e1bcc5434cf3891e280a32fc5ad0cbd33a636391f9096a016c5014c4b8856303a622d48918f12f3e62285e2934f2e543ab8bce9023269c5e78c4b170220446794ce18cfa1bd46ae841b0bc523c615d88f099b728e497f4c85993a32bc2158c46965f500c95646c595d22cba27fc4d71b6613fc39e86c498ef1ba437586e7062a1cec39e85e301ea4e3c6af4385870a2f125cecbc5134633a45ce8b78977b322c6858bbd13422dcc6718abd1b5633321c2c9a319a233a46468385158531d65858c871bcd31ce2e68e630b52345a637c3f7279131a654c898116a62fcc6078b95182e36ac6194c678eae30b240ac6851029317e2d483d08cb700cc32d80f30a2d31161f29218988351b404e4c3f8e921d54a0d4c258e921d54984920d08d22fd22a0c4d10a81308e05d8096983710d43334b75826a2dd2609c083016234a2604d3f50b32275c71948f191e2528c2a849139812244a606c033090a1512604c6f32989301e1fb957a8a8305942a0438182da0ee454c8c2d18662d4c61d83811729300662d92ac97ff4d9c6e44bfd919a4bfa5fdd10d17c2198a5fbc679081654325f7cb9705ca2d525f6c74f18590f461fb92eb07a102b6056910c97d30e2c1e68be18716071c8864bdb888a3ada0ffc1ff0ef12f5e20e8d8497ab111475c4bbb8d4e018421584be975f110498e4ba7a0c6408413d8f6e971f160c2894b8d81964c325c5c5bd13652e26616874f1a352e163a493fc96eb12141f54b03ab320a42574cae9160632b25b1cdfb19f52d7e0b68cfa96874d0c3a78a99010e2fca596c3b90a5e2c165d38b4307520eac5964a3f824a28fa581c3f107ea322a574c3f307ea31ea572c8ef04d22422571c74b16a1195685990670caa42ea56fc16d0771164e393859295971ca46114a3f947e0c5a55cc4451dfd2aa66af89b28d231334348447d88fa2cc21c0c2e504d21a341c04a95987e15422b9cce10ae62e2c2b68cde929f414c85382452119012e8a8831d0532012c8734945829614622b8c72f0e521cb4393801f2a9615c2197c32f129e40e412e894495232a4422b844d1dd12a46aaa8eec951f0ac48ba48d591aa2972544c9d70d8d24be39385b7125d2a1e32785de94d34e1400f8e93156e4ca2510c6972acd23163e486c68f671104510475f8f9243922f5c8c50ebd15be2b787b28bd317ac2f4904694c350cc872864c9443111477c47d38fa6298250cc0050ccd280e333866901061b7246bc8d723723b2c123900e91af40d446b8ffc93ff111476549958bb21f0a4bbca210e92287a315c5d912ed148e7fc8f4304f640b2197c32f048a091c291432f865e415c315907a865f092c1974993a8ce25f64be824504963bb24becedb04ba40d2191c97d064653d47e04323864e0c8c7e3497d9c56412a4bdcc4519ae32cc2908c7092e311144b84977a7d210922b8c4b52579049e8308fc1214a3da4093909c8adf15bc2b88a8718bd25ce86f8d2492e310e476b432f865e3bc432a8ee0800700e401b8002929f40ac7f29032918b495446249459da23b62499c05900b60c7248cca4108562962486c4390f4123565138469148d23166348c76913b111421c8ef49093032c907480580fe020c256479da08e17ac856477187ea4f14637475f98ce31ca35bc74914511a7e92486790c8a20f2332c55f282e140a32ecc51249117de26c8e0107c215522cfc2ef16ea356229ece4b1b1236021edc39b07b505b60b6871e8a5b3d64402450f8da613ca0b6d20d0eaa05b20d6d12b2442041c0d6450180fe0a5a1a2c6790cb905b6287816d068a14049fd93030a5a399c2b086ff0cf22ebc9248c9b078e077439f858918a22514a34452d868a4c0c28088991ccd143e0b683450a02030c28783db9fda08341ed8121022a19942038d5d0a790f6e106868106360f6c37a8bfa87b708347f6831b07b61bd4958452ba256488408383ed0b3d143e0b683450a024c0c2878e668a4f32144c9450f8d02030c37f8f951132492422c81d503ba433c1e38589107a1b94aa58cf9019a494428c869f02a2117c32645019cce0d140b6817d0cf214b428786fb044e084c2808527175e4924628890d15a60dd4918879c8a4f14ac29387070e4a22fc3fb8e7c8a1f14b41a2867902da05f42fb850f0cbb15845d78c75249117de296817d03b2143a296c3450cf2) (q (ReplayFast.packedGroup 6 0x1cf439d822525fd053e0568b4f0e62053c17386fb271e41242719007155231dc3a48c250eaa2e4c1278f528663447ca1e42eb8b6a16cc1b9891706f204544e081f118450abe46c834e846f1e3c50042258b4a46c40ee82610961053e6ca80ac8237316c97f40f18bc2178c33b864e815b046c078805f0f960ba41ca872b0df605b42d8802724ce19c43af8115029e04840f98d5f1382366c1f283e30bfa1c6c28d80ad0e7d03c608d8035120204ac0b68653004e0fb420687490eaa1d446f1871f1cd64ab4455896b17de1c1c995852f0e4a30bc45f88c3117a088442c887d10020cc419a84ef222a03c436984bf04424f4ca8782af119e1ea208dc3ef02d900d601a811b0eaa1d240b68dfb1bc64d0c38f8e6b25fe2fd454d82250cde283c60283f71f722204444886910964d442338669163e1a0c4728c2e82371d543a48035078e05b46f1871f172639ac5a5926726561aac3af8c2f17ce08847a2811b165a3d2a112c6d90c5e18d4a198d108257184c933817c823704941128984806b046c11b8035025611c45a1874f05d62cbc6134035823608dc01a8e6b14de4cac1d2c74f170a312c5c442c598f6021c5554237823600d437b89a919262b3c04382371a260fa41628cb907ee0bae1e383b91e72412481042c5824a30ec92b92fc846f046c01a82eb0dea26a46498acf010e29945c183c7077230ec3ab8d230cee4cac2f182371a3641241108f448237046c09583a505891376337869721ed0b163a482890db225ac6fd92ad0eaa22cc162412b806a1bdc092812a823700d408d82ed05d605b401392671a6e184c1b283ed0e920a245808725117e216445592ad0eaa445c6084381a93e404a08dcb5702d900d601a8019014a13741e383b90a9200d400c84dd02360454735831b005e4cac53d85a70b620e042748ab525fd13a61dc83c7014a10843a78c93159e32e463c83f1174d13760b6830f023600d400c80a5005a08dc3a48de30e3e1d545c98c2f044222cc7a541638372219a08dc0350236438c26e950a806b00d40b1955d09d20f1c1dc88ed0a9315242388b431e7115264d48c93159e0fa40438f3889d30e9401a448d92d62e1c6ef4163806a0c6c1e3816311da0e941dc8e6b25fe11c424684d58c8a2542246c41f0d8a4082238c3e90e9e28444fb8a9887d3344c9fc8ace874b05b4187d4331cd50b165f88bf482c700d4351831b0e76058c476812b099239ac5108bbd18d24d0c906930926621d3c898816510e22b3a0b1c31b0e7605b45108e6a8257495c97f406180c214a435340358dfe1c6c0b18729006a04ac1d28b09058a0f1c5af816d14360ee44d192ad079e0fdc810874f03f22b3a162c0350e36058c09583a51cd60b1418743cf8e9e2992187c9a30dfe4bfc1f48a38858b0d941e3955d058a0c3c5c98f62861f1bfc1878cda874b1c6c0b1803502561bfc1e383a502da0ee41e7942302422daa1d2c71b02c600d437f87ab02422dba095c7290dfe04ac3d286dd18e900d60b1831b0d4600d473583a513464bfc1f4c9510c261d3c4d48d1319262b3c532848d1a350e960b186a3006a0f1c16286c107d10b1626a8b05058a1d241fb83a487d354143a48755268622cc40942c589aa12fc0308337160900d697f816306361a8c1e3873d0e761c6c37f82c502da0ee41e79423156a2dac11b801d006a4d547288581209224646ad818507d22b04998847112f613a4a218bed0e9e16b41c044e9a0ca125c7a744719ee242ec83390b31fe2204c23843e987d2510c797939a87d34164801823d205d0f3e16a86a5043a1a1c84142c586361cec394871b0dfe16c437c85b1264e1524335416382c60b1438d86ff079e39ac090861f0e4e1b7427443cf824a0b121c2c6472745058e162871b0dfe04941e7816d02c631a44b1867728462b0ca3a82370aee0e1446486471c890f3e3938b7c858b4bfc18d82c51cd60f3c1f4861f82da2d7c956927b12c6187c32f43e98e7a1cec38d86ff07d216f40ee81d50b4a10d4a47866887d31cc439d86f928f219aa1e7c2c51cd60c6c1e3873d0e76495c3798d5b03ba306c0b68cfb18d2258c1dc8a7703f21d3ca219002858b0c6c398873b0e361bfc1628ab5079e2f3c5be942307d205b411b8c6912c6289453b43cf86362ad41e387310e361bfc92b86f3079e1b0440d8b5b0f922984936816d18d2258c1dc8a771e5e2a1e160905889d31be42748c8713650b1618d87310e761c6c37f8a8716fa058a10ec2c504392df633885b1179d2dbe6bf81f302d11a3e09a868e83e307c46bf80bd04692dae6bf816896cf2e842348bb896b72d6c37c4b5d82ae118a5adc1f319a9286e5538c8d191e289c5f98a1b1741200e4a98a27010e26e2162c2c5186e0b144014b3b9916338c2348d0a93ef07e461349c1822a048401949a79b4234924a3c3b7030d236e1748395221a2f846c5489197e630cc2348c16901f13344074815810e11a4814481193ee240c18d480f87ee4582401c2c315311fb633d8d1e8fa72df41b18c328b031bcc2c085e28e2305b45b7461f8c3e2de459d896916ba2dac30d816511b6563a30fc5ab0e22187c3f682e50fa62244616880f17391fb65e28bab1772186c7da85070ee91f4e17285ad0fda2244401886f16b6305c4e089808c3f2e844c58c8d17e6251c641416382da1c4493d87d30cbe) (ReplayFast.packedGroup 6 0x2f9c26e87571a621e3a239c22108e617c23c7c2211e8d1ade95482e917f5111e3aa8ad30e9200d40fa9189042a05b438f8e6b05c2111c3ca8c2e8c6b2564a8d4293a902520a0e3c293038e008c51c41c7838e315437a801d0b2d00d603080351bf5121e06183a0825704ac14b406b8aea01aa01ac487006a329c1b786b6806b4c0c3a48487006a18d46ca936a8c6b1d543a4848706b600d416b936b169e0d1c9568c1114260e6c1fb813929aa2a6a1a3c34d068e0adc19044e587ee13ca243c4e509071d5465341c7890e31541c894e3052618d400c81c7030e553c65b8585090637123a8c08720fd139627280350eaa1d246f1837307d20de41cd80a517262a6c0fc8f3689cb00d427282d70e921d4437e92f90eaa39ac97f92cd0abe4dfc54d878f23de474408388891096495c6eb93510de64c2423389b308d248323c7c3ed07e60d7c4554751806a0b5c3a492f90eaa4ab442183f7142607ec8f644e58eaa00d427292f905ae1d245cb8c3505c64cf47f744e58eaa00d416b8dd30e922be40fd8749172e39ac17187d10f2a0fcc3a88c2e86bf199497f40359bc600d41b3871e806b1d54653875509ca378c3178749006a0bec0fd82e106be0dd480e87950ff621ec2e783f311561d5e7358645185d00d66f1862f0e92260c272870702da1c9c57c89231cd64bfc337875717ce137461785a90f1e00d45f7839b1516233460c880f18091e3e3e5815900bd1d5e0b6866f0c5e1c9c21b83f30eae0e6c46688c718091d5e491806126c200d454d805f1cba07e4aae841f1e75040e3aa816d1412040c26e89fc8ea31374455461f8eaa1c7c97b8c2f0c3e2a6a36cccf51a92117a34fc1fd010e3cfa2f8c61b11c916f67ca869e86bf0d7c6dd45bb848e17c2175c5bb05d511f62de847c8d9f136c3e640f781ee358a355c45b1c4519c60928d908c772dec4f08b44893b127431d465f82ae1f7a31cc2f1178d08ae384822a8c6b038462e463398920d6230fc1fd18c117de6a98e5f04a638622cbc0fd196e12222bbc3f70b9d154e04080830aa503c62ab8de080c303c40304541828e20aa046c0d501190186109806089d3282c1b68af0893b270c996406189d2018220bc41706de0dac46e441791e60db4470412b80a22c0a030ce6b0256105c31c80612aa630fa095d2ff0e92165c20b8577025612742fb86330e4a22fc436861f184a1d5498492cd182215045cb461f88122c2c6eb449d882e1d242fb849d157517de33b85e18bc61bcc707449d8aee105c2af86fb26fe04ac2cb86330e4a22fc42283ed0bc230945c9849c8bc3012c2bb84170812387c20e855f00c221cc2fb8d7f0bc200ca2fbc1830bed1786177855f09b22d2456e81f3045a07748a44597882e554c030458189ae067a2bbce6b260615261f784bf21c914ae66390e4882f105c274c04b2931105e274841709e31d243aa88b289d339ac20b8061028a13a47724417809604ac20b44e9a3be1aa2238c84315f1105e97b92ad02ce4b320d0c75515ea0db40d041f18dce1bd437d8351076204f40f843b18de61bb45e443359b92375c6fe83e116150c2ead295290aa10bae17889248513165c25d86c6831705148ef4061a7f601820b3c10b0d9e4b84392406189d201840b380c311da05b49338027081a1c9c37d8e530c9d059e0b6802700c216c42068417016655bc0258adb025605b401384e900c20a2439288bf10b20dd420b83ed0ce216c40b383c7212e2c14910930882cf0e5c2be406189d205b43389267004e012c2e0816700c2030c0c5875f05d6105458142eb95b60dd40618549078e09d417584f108e1062e2748061018605b4338857680c3059c0b685b100c20cd4ab7406182da499c3af804b15b60dd40b3802709d215242088061078e09d42e0847118621104295897682cf05b401384e90a92012c93385b10e4e1bec0b3818b0616137c06183b1271e444c17c86f90e2a336c32743b189d20c2c061818b02da19c4aa8430b809605b42748167004e15241ba8adb1cce4cac1e38bbb212d062e025816d09d2059c0138549061632f4889818b06ea2b6c50a83c7212e3a7c1d845778e4e2ff22a4cc5500aa121a0b3c27524ce009c2e0843708b60dd456d875f203241040b38ef88a57404c81d823d20e513a697f816d1cce19c42d883ef0952138e36384bf83aa077421a430b82da399c1f785b10ce2009c204830a895351f488f448d82be06fc0a4430b8cd6122405c80c91835075e0718934815b1bac37b8b8e809702b47f68e6709521bd453781d717ae3b94025840719c1012e25482e7015a3fb437a81d717ae399c537816d2aae1bc437d932b0dee1baca81867f073612fc18590070096366c35f8749091912fe97f80ad07360c741ad8e6715161d24733932b09520b9c9ce812b0e4a22fc42c80ad1fda1bd40eb8bd70cfe0e6c25f852b261112fe3aa8c04895302b41cd831509520dcc0b644a9a5fe399c01385b1015a0e6c33f8a8b0af911c6779903b202611040b343e986e62d3a175cb2d0d4d02b69fd80ad01e34cac73340ad815a03c41b987ca81e302b407882eb066b1aa473540f18e9203c20a7cc31287a24d2078c335015a0dcc48b8379022a0bac07884a90c9e053c1f4834525fd0fa63aa8c2f17ce0f962158c10866b02b41b98b4f05d612a432780f1122e0de408a814f146e))) (q (ReplayFast.packedGroup 6 0x3e3473a9231009a3d7ca6d86dd19e6078450c905d0576031c8408185075a3fa2157c1e90d3e39aa002d2ff00e204e42e0835b169e1f2c6d7873b0736001420281f3018e20c40a582ae906308b434f41f38e7a447c8938d210d5900161ad807125fe00141bc8daf022a1b745a7873d0e760b9c501866b03e6357c25c803316ea30242d2400580e20de41ad8daf022a1b745a7873b25fe38f4501822d097e0012391ccb31a2e317c64744058c2a1012230d2ad08c2186234fd437046a0ac489344058c96087416a8404879f0f3c50844058d4a1012232c23122ed1016343909280e304e403882f191d623dc1b4891c80e34bdc97f81d9080a184c97f82f100e24dac09c835b1cd61d3c33d8dbd12a235c450886c3093a2b2c30d868327ca2e2426e824911422b9c2d5806a880b0bc403881390e464dac97f874f142207ec20292ad034e211473585bd171221f4713440582721d3c50881fb1cd619ec37e855f0cca4dbc6bd83ed2aa620f45ca85cf15ce1914171888b0e162e243ff8e1d10621324083925685e304e49b5887102724dac3a78b85142207ec433813926d61d3c50881fb170a01c4735867b25fe1c8c2e0835b0dfa157c6bd8b9505e21274aa98bff07e62b9c9f285cf0aea05942688cc885e3157c20292491ab620f417888d90c9a1c5c709407182721c8c9b592ff0b820854a0888071cd6210c34f86131b7a119424e808700e222de3a78a1080e3097c12682631e6a3ccc75792c1172201c45e8469f900e5044391936b0e9e284434f92ad034e22dc422c49d07ee211245bc5bd17120ccc43ec889267e1ef41f68199010a20ea34fc5c1042a199431386c107da12742e780870d3e222c22d87e91d5e0974141484382724dac42188718e9e2e143188a10908739ac09c880728221c8c9b5874f170a210c433d2ad034e0fd4422d33f0b9d210e9b58b8525fe170410a855f1086127436080871e7a115c32f8eae908719e42029249107a006c01682f10f561932403c9b906d22a62240c10b14650d56555810b12b50cd6403833482f30b9c1aa817885e70bcca6043eb890210041f544798ce602e423c8d2890574f7c272480f907a4dba223c46916ee0b8c97b4361971218642238361170918b62658521221d1866a7b8c0e888f31e466f8d1b06c318643b84337962a4a74583425b99260fdc65c424f9a5e1b1a10bcc451a3504e609c80170052096c2e08217049e105c041807f22060fa401a873b21e5093e49e81398b8204e4a4c834d06424bfc15b8347067a3a5a09cc25b05ae17041ad813929321bfc88187490eaa4bfc7358de318222a6c33c889903f21f7c956824f0ee222ac2de8361185e0fb419b424f8e921d545cb8de3153607e4735867925fe111c565920d049e176c4d382bf0c591f7e33c85612206365451f86a3091e326c25f8ce88f9b476c69447ab9b122492380c70126711ea62e089ac8d431a8472a413985ae1ea4a4c9103006a07d43a48755255a2fd460883f7278a04e23d4c25b0b820d6c37e93030abe1ea41738d950fba049451f86a3091e495c28187310dd203146ad83510796032c45b47a9a606096c2e081d9042a00d20a0c1dd02811a3e394868e8f4b01fc14a41d783ae057a274c4e906d60dbc4e74795989a00ca390d4371d361b1a12dd3030b82096ca4c834729220d3405d833c849305147bf824919964bb40e585891a59096ea4c839b07d207d41ad8539024a041c98182d71cce2a2c39087951506096a3cace670e424c0ca4c8a8b07360fa40fa835b0a72049408382d7114a096c3c7c72701d22c7a390d49907360fa4102835b0a721c8405e80bb046a296a390d3032932399c0ee839b07d20d6c29c82d702822a2c0fa8125020e096e390878f0e92096a3c7c85d10f605fe692920c82832a2c33d839b07d2081429c81150242440c0bf86dd1c7a1e3c1a7814118351e3e0ea88d886ab2a841aa471f8bfe4dfc38f425b84b630141b78a348eaf0dbc4e4471f8e2e49fc1a88611028247ea383c0c701921ab2135c0cd1b0616246c992e70dee09aa35bd43306fd18ee9fd81028c2f1b9496343df8e9226ea1b2c03125e5040e1b2810282ff0e5435b41039cd605fc37f816d0e4e040c30b87490eaa378c38f92ff0ad211642548a9b03f230bc30f85a9044222041ef826510d20afc2f8862d8d06449a30fcc2f14260ccc54d44a98b6e1a5c33984a90d8d185e30b862d02da040c3a487550c3e22aa317c2bf2515187e1d38c2e82ff399c97f861f020605b4393943302fe232c0618627098b22ac3a4875507cb0f94617417f820605b430f943302fe4c2495692f70e921d5438f84cd142629ac617417f9f2a1584339847f098a4464258805501320a2c36387e10a8a05fc21a461f82da1d24a19861e8c4b16dc05944c58d02156c23f86250dc21b7c2a78d4d098a072471f84348c4f102c33244838d0656b2239c47f01fa2da4379863a888f1584339847f24220c3606f8d288207170497f8483061a189c316862f02050c36735816d0e4e111c01a81f50cde0c341cd8a8b119a1d543a48de30e3e4c24956896b278e0fdc29785cf17ce220444584dd10d21f542398c2e861b05b43378727088e00d44ba8d090e922e4c4b58707119a0c341898f6d06033d6418047078e3e1c1c3a4896b1bc61d540b692ad12060fdc5f88f750a5e) (q (ReplayFast.packedGroup 6 0x440c0128097027a03d4108812d149a39aa0bbca5914ba16b41b4412d898a04b20a3c89925fd03d6012835b012e2d3c97f8147027a0d6c012809701ee05dc3e5804b169e1cf439d81071b2a048408a94b11afe193c2f1900714f60fb41f180f524f63214a00933122864d0a0bbc02506b62d3c39e873b012e1f2c09e80f7024204546bf8cc30bc61034203864f13824bfc6ad822502962364116834e827b00941ad809705ce0c5c97f813d028f2ad4735413d825a378c1b788ab0e920f9209ccc7f0a4230f2096c3a5042d03de1cd820d169d025e0028b6280bb4e5452a4025a7f6009402e8097000a087433f86fb06b603dc09c80c3028a051c096813d0682178ca31820f03aa07743788d0504d504f633f8415081a176458140f78cfe1c5c3218fc525c60d742d7940d0c7210543558a2d027a0d4c0af8a15231603da09cc139093a0f2c9b58e6b004a0db402e8097000a087433f86fb0c8e2ad43618acb0d0606a425f88a10b5a01aa09cc005043a017404b835b081a07c432381a0825b1b9c1d8405da7f604e40c58097000a087433f835b00ba04b432081a0825b05142d79553075a177202ec1450b5e1c5c37d8227256201741038c6d025a196c63e8c89294605da09cc005004a08740c585af055e025c33f86fb0796068499593630c824dac103820f13ea04e424e911308420de42a18db7274a4c7c58f88571ca22284890930f0351062e04b8005043a19fc1ad822f028a062caa98cf11a02075c1b5422f86da0abc21583ca834306843a5936a843b08741874147a81a19fc0a385e50bba083c1174147882a100c0a38d36804b00944e541f1a81a19fc1b085e50bba518410781f087973254a2443ad997a075a1bcc9c5285106a60d4949486c319fc2ee85b306c10db62749465185906860d0863c86d731b42f142358cfe08d4a9580b71c2908be37d86f30dda16cc11743618cfe17742f286e7041e1e52117c7191ab215040194147828e08bc6448234868319fc2da82070bc50bce7278e14845f1c6417941f39c421be204bd499012d06a6575836b0ead04e62af8e1119aa102427d4097a7f604e202ed32b028a1bec703841b012e44fc117805c827304e41b081f31cd504e61b086fb06b604e438c81450682554c1d88e6b0cee1aa40d442738fb2198c92b413986c24bfc735867703ba0754a24876b02720d6c13986c1093a021c1b68b91223e2cf45e8928d069e14c4323815102960abc5ed92570a4250a21b6c76b28922324157836d28520fc41bc84cb22850de60858b0f08562c721b6c4290cee1b1c0ee81d50abe4dbc32f824f0f860ed4066841d081222e42ec82b927263842139c67703ba07542b08d2911c609cc5c88b3d17a20db2139c1dd0cee158469488e303aa1b1c953804704e60db68e6834f1f5a04f41d085a5243a4c521b4ca4114ca289c523806b14b90d86002830e867b4fd43e6431389360662187ca5316320da461342afa8960a4e50f8afd06d22f9210ec99f06de0db457741f38e2e4d8c320932b232a016ca8c41a999e2178c68081d68283014c5594139900e29b204bc40708363562002c00502722032038cdd51212252c5a7891d01760e6c1d4829311dd001603885c125fe00141a3833d29210016038910325fe0b9c37f813906b6001404b8539073622940838115024204945a780310b7207d4347927b1cd61e3c0a08179a55a483441593308283158422c861523f24a2c38f9250812f001497f807105ce04e42e0835b012e050489d87eb029649fa0a0ce6b0b820c3c0fa91030e7a0e5418984d5028225d49f585030b821b14a0092ad0c324d0c90693311cc6021c4448f5110be510c9d28b84828313543ef873d1a1232449f080530351025e038813906b6170497f800505ce1bfc5a787cb1b5e36541bc873b0e6204543d5853d1b1200cc34783e307ce19ac1e78e6b282e2d043628097204a4014448874f2885025e0fc9400800b01c488192ff05ce04e41ad800503ea025c29c839b040a041c09281411cd619ec545927b02f20d8439081f30c264a34361870717f60f2c231814d069d07ce3918461266105e633d82050736440c17386ff0ac215a444c86150c2e1c848fc835102f20aec9284141828239aa04bc00503ea01c488192ff0dfe04e42e08d09012e0c4c090812503e6101415780b727060eb42e0821d0c2b11642d286790e523142157c5c1055e1ab425d85a5075b158410e42af8b8210141578459223e4942157c5c1043b109ca0b836083e717042478d090e4e39ac3378a3908b215141c18cf2812f0014038910305ce04e42e0835b062e025c20281f3224e47e415741f38b8200141ad807125fe123c95482e7062e025c09c8405043a07cc06580c70e7a440c0fa8683057614c44a886130b4a16643c1846712e64832157c35b0b8201c497f8005091e4aa41738317012e04e4202821d03e6032c063873d220634240fa9127057e45fc29882af0f06119c245884d1076184c1f68c73110221e4a008b89241a176c9a98bd2855f1cf42cc85a4843b07a434f409780e20b9c1ad83170e764aa400292ff055e08741d680c70d36449c8bf809728f90eb695482e7062e0abc39d81790dce12fc333436186c24ab20bcc2e7295205e210ec35b027201c4881800525520b9c18b82af0ca61cec2e0848f0c2a192c10e82d5079e) (ReplayFast.packedGroup 6 0x7d400185a50aae158c9248177032606bc956810b13160fc44c441af83260fb4013800326de06bc62381ed8f6e1f0a0d7d24926de16942ab8003032607b41f69363004e083c63581af1146492461e8927097e31c49d48c78841f49249b785a50aae000c0c981ed004e06bc430843b225507b66508c8307e231620c9c5a50aae064c60b874f19ed064e9b78027000616942b19249032606669a292ac832707d42ab85630e7a1ce40d78861294a26446238c7b06f253241838ba50ffa1ef40c9819902c2021416291110f6e28cc57d86bf0bb2190411a820f1522513c4b882470ec506be0fa87ff082e0c1a0bbc6c51342338c65684cd021613cc43087ff060e0c1400282e116e5009e00185a50aae158c39e873926de492401386c502ee26846458b1919c632b4266810b21aa450c0428297157905de924936f0b4a000c01393ff0d8a155c341817711ee274c5898aff0c62318c25f8b2082ef49249b785a50ac6000c01393ff0d8a107c2ab873d0e7205dc0fd8441204d05de5198953148e042c26690d5010a0a5c4014139845a235a07ac1af114d009e924936f28464caca1b80030b4a155c2b1873d0e721a0c07a86bf02ee009c50a8cbd001e0a640e8813913a5074609c8a3312a6200c43f41398882235a093ca2715fe07dc55340278d0649249b785a50e721cf42b1855700064cac07a86bf02ee009c2f1944f25ce1f0c67a815d02a2105c0938d8d027232120bbcafd052630f44c48c4718b2042c2668177004e178c63885a708d2196444f88a30ff2216c3df831313bd05de4c48c3d07da28548a18299154503d634186cb24ce4e8c2ef83ed1e5a169c9738afb24f62bf461e8989188e3164638810b1a2a13ca001c23103da49242d281d10ac6285407a80350e7a1ce49b786af0b3605dc46486cb053205ac22d8db90a063b340018a3082ef08c40f685a50ac649240e88a1503ba075407a80350aae1cf439c86830d7e2cac2808cf9097e1a742318ea102ba054428d841702ee42a48218243203508c62d285632492074450a81dd03aa03d401a85570e7a1ce49b7868304621afc59584630a0233e40ae8151097e1a7428d8ea1082e05dc853901904864102118c03511921b2c14c816b0c2636e428185311e7a3e1c8078803034e0b041aa41eda49216942ab81d1198e158c50a80f5006a1cf439c84370b36141c29a88630ec208f4a7d81ed05321afc231815d02a2105c7df41ed83ba2cac46484170a062dfc80b41d183ba16942b1924901ea00d439e87390b360e1422f845d0db2105c0ae86bf0532140c80d90152032141c2a140f58b4a155c92481d1198e07540e885af0b4a158c2ab873d0e5e1ce49b792490c06166c02d91f9056a1afc15f8437223e09d4231804302ba055c0a881ed0a36105c2da817d139a1a74118834f138e0e8c07a85a10f5e05842018891034e3e42201c3d50e9e207c3dc85388463105c02d83cd0e3608c410c8403174606241dc8ea5266516d673d90a3011a3db20e8c1d10b5f16942b1873d0e72492446482f30429150e21d8b33106620b429a45418a9a523a29ec07b159914e64d48c531649140e2818a748a632bfc5838b13278e2c62281c50314ae5044536450394a6295c55e44e9a42243cc88543c9803a13541e4872b0b8a007401780311abe24321e4c01d09aa1cac1e486a70ec91356395915100e602e45588570898b083402544c39cae2f62218c4450861127622089fe88cb54f42d244618c8e22aa21ccc7917ca0ea45cd420f872e19dc87286bf0529081e1078207006510c60018066882f001456d44158dce1bd431994ac82ab055423143fd87fa4bfa202cd3d07250ff633b86c3229e12e48e3917b01061bec4a88aca87cb0e849df8392876328444fc83a914c90e963238677074a178c61886c6874b1f1c363439181be4ca21b6c07b055247921b5d26d0c022a3a1b4c07d23d509ae3c488410f0e20a48f083d9086209ac1fe85e70d5e170432543618f5226fc57781f715250d76378873106350bfe17f92f684ff09a413f8da927b503f61c886f501f90ca63a78b52861f172c61542f1a2a24f8216dc1fd15a10b2e58094b4856f034c44742af892a226a135c439098508f68d787610a223bec90a423197f243f2117d2a922220862116c22d045e08c411e850b1d7908c62858eba845f094c12391ba844b031c112422d8a163e8450e8ebe835f141c0d74225816a0b6a10ed2d713f508265f482b724dd07ce2ab8657221907c693688c483af2fa4159926e831719f486640978aba2a52012c6a50b1e15cc34390aa800b025c0128dd5000a02ec0c583ef1fda3aa409e41a1824a36fa09ed48111d624744a5890911de04f41d48a868317239c48a836f127d025e04b8024827b2b944a14097882e0bc2012c025012e068409e86ef0e560d3419082312946364a09ec1a1012e009417386ff06b64ebc0eb82cb0b5e50b43f783291b5e190c09e8059031600ca0ebc097004a0b9c37f81a1275e0d6c1a68321114a1fac1ca84648353191430641a1812e009407bd491068e4bfa07ad17f0529025e012835b01ea39ac04b80f726c619040d0872b24ea552c54f8428834303d438b80970b5e009417386ff1cd64cac9b1805b041205a41ad8e4915c2328c53e81f3255211920c5c5af05ce0824492413d969e1cec6cc40f5804a))))) (q (q (q (ReplayFast.packedGroup 6 0x3d0a067c0cf207a41040f68ed508a62f72067c18b019e149482040cf8a0a083476a868b220a004c0cd80ce841b016400980728337066c94c41ed802618da0c5d04108822f74a0b8b5d086e41042758013081613dc200845b1daa03247a18d730c7d032606480fb8a1607b2064c68b01924414416903f0a6616748218541019f3f7c0a589f31f5503262248a5f166d02e67448faa81630ad425c8818811b0354ac6808a804f126c1fd40138026037c7a14013804e02c405c8013016e347481880e31daa05cc0644027816202e400980b71a3a40c40718ed5006e41040b98493092e126c81f903d2a52194c013904705461ad459b877710721a4c3a68a30804f124c0098497207e126c81e83e10a823f7ca9486532a7a10b424f80b1017202dc68e903101c63b540b9902d053a09e4046802704e102361bb837d11e240ea009d043002616748204013a086037c7a180e301ce004c046903e8027038c76a80e7206205cc067801309822144903806f1125004e073903101c63b540b980b90926126c81e902d07c245ec24586530026009e01387da802709e414e83e104de390c0f080131ff2361c273818b056e06d40dc8fdf01f63eaa0c5d1e122ce10bc0c58511178207b60a58faa8317298c59a408d9daa00dc818817300de02320b9c4412081041690e8fde81932e7c037c2792059009609a943100650006000867f0df643cc145818a80031bb49fd867f004a325caab85dd081a00048fc915108521e4c3a286b917c611543d640018e620004796829480031ca437686e50e4e1d140378bcd0972110c36186070bd60002037c609003d009637692b10e621ca439393fb0cfe009414b8e47077600f404740258e5e19fc2ec84b501324fec8fc867f0e5e176425986ed04ea12ac012820d00de4544971883f02e6083a037d5370f1a1e4c06d878b0002079c25c80470eca0df40d985c2804b176433f93fb23f2009434186c700de468c02187a12a6e1e343c98765121a036c1be81b303d901be2ec93fb23f21bc4372872b09260414064815d00dd032634186e50dda184494291b30e5654dc3c9878b01921ad41de85f323e50416397867f09561a0c04c93fb23f212cc94291b30de21bbc24982bd019a098423a8207020a54dc3c9890d0f6a2efa082c15102ae0412107c6f10dda1b94393872b22a21da4971883f02da1a941dc890a841b1e9c021800083db17b41b640c9921a2efa012c67f0e5e17643948727019200940178bcd0955009633f872f0bb212cc10682070bb207040e181bf03aa1bbc372851d0e521bc4376872703da0d4c0b683c925c620fc20b802483db1ca40ae87c308be15ba03bca5900ee30b20c1c183181905ae2e680f590be143a069c005060d01de002836316f1013602680d300ee4ffa069c0d301ea06bc1ad80d3009a000c2d285570ac61cf439c936f24921a0c36588c90c2619140ea837302d607b467d416b85d244340b5818683db0ee45c485a903da2e0c53283af17a507b62d483290e9e28441d78b94835f034c00185a50ac61cf439c936f249206bc0f6820e82d705ac22f420f91920bcc18a831700ae3424a0e41ed8b4a034c001873d03da24cc22f41ed80060b9c2d28739035e1b2c3e486eb05d21bdc46480d3009a158c39e872f0c060f1c1dc81ed126e1dcc1e741eda4920bca0d7c0d301eb1afc23140d3809a000c2d2873d02ae05740a8913b062e4aa48f883c7077203d430c40778006169439e936f249210dc06980770f6e055c0ae831c81a710dc02680030b4a1cf439c80d3035e038c49a815d233106be0d782e905ce0f1c1dc81d788822ae20d7c31502b20c6a069c003086e4dbc3db820d0422034c57d404d800616942b1936f249200d402684370f6e01dc57d84c5042210dc069c62b0f8501362d280d30e721b2c0d785a50ac6492401a8003032601349b7832109e106be2b18103115623246fd419985d22fa2069c0d3115505de17481d681a7039c35f92490b4a158c01a83910006155c9b7859b165609d4262820b08ba05ac4818cc700561514231817d02da05740ab80050b69013600185a50ac6492401a855726de013407380d311561afc59584c504161174663816b120600ac2a2846302fa05b40ae8005214d034e35f84370f6e2bea026c5a50ac6492401a873926de1b2c02684370f6e265403bc437083e1f0a026c5a50ac6492401a87390d96184c0fa855726de22ac464804d0e9228a452a8a35278e2922026c8ab119201dc2d28563249200d4001873d01c601340ae8157176e44ec0ea95a9086a05b203bc5a50ac6492401a87390d96064c1c885570d5e166c03b80d901a6091c0bb8f5c81a749242d28563006a0e442cd86af0aae01dc06c81771e9501de7768eb71e0a3b6c069829f00ee131c42788ad228a3b140dc81c51d81064e2ff82b91d2d05de2638853004f459c59b400382ee009c00188aa82ef169400185632492009c01a87b726de05dc92485a50ac6009c00181ed006905de20f85d915f5009e01381f5000616942b1936f249205dc2e086c525ee064c495898b18f64d6c25f8c8e83274bdc9b79249000605dc2e086c5004e07d42d285630332064c0d784e50da64cfc2e641af988e06bc44587ff060e0c1400282e116c106be731861d19661a5c657419390ba218443d87ff1be105de97b936f004e) (ReplayFast.packedGroup 6 0x27c0c789290f2e05c40d5805b257a14dc0b780a903621e6401f405b873e38b4a10404f801a3d0c0098e2d145e127ca948d49008f0e7ca10403f9f5600b60a88ed4804f00347a18083000e004c0139043096e15340e480cd007e063c90e8189005a006401781012552027c04e89d129c6129c1cb89d705664a246d1403fa08200347a18027208612dc2a6917d207a001c7c4803f1f5603ac49487970ec253f201fc00d1e86009c821819d29f1009e0068f43033a009c0068f4308ce0044820859d0ad6001c7c48cf50946129481e8ad909da16944c74027801a3d0c2338011208216740c78cf50926128c81e844d004e130442991e11665009e820800d1e86063c233801119ea128c81e844d000e3e2402284930b3a058405380db206205448fc8fab205a3fe428481e502c6134c43540119daa0364008400d800e3e240068fdf0322002a006c467007e009c821854d1daa410422484b701a2002c0c794f9220200347d5403fa082110482080071f12002c06a818f03223f7c0a88fab001a48f4821859d007d003628580071f12004c716859b007e410c2a68261243a168c49c829b005e0034a4790fb036e164c1c3903a807f142c0dc823d019e218c3a48534804f3b540688011a08240fc0038f891daa00e422b859d00ce28c43bb8761004e0044599903c804f40fc25c86b3208d0046820859d1daa115c0038f890072019c3c088410982124c8bd85371daa410422b80071f1200e4033877721e2167451885070e9615e2005c00b2062011c76a822d00de225a005c047045a011c01382751daa00440038f89001603b47ef808101d63eac07980d5007e004c1088b370926125c8b3903f07c21504821902d01620b64823903b037614f2023c0071f12002c075803c804f3b541168896801700440038f89007e009c1f080f900163b541088b37112e124c3bc827522ca043c08684eb05f6011c02d821b084217642314047810a148a005c0112082009c07c80071f1200fc0238493009e043c3cb879f02e2215400590430a0e1674299400b87c2001c7c485412a7a4e9c7ef853722f206cc005903a809f4104027850b0079013e06a80f3004e00441f080470926013c275842108b6022c822808d0d621ae48239031056a310a046c011208203e406a84c710a6219438e85348117124c82080130b3a147c82182610a820a6c7ef81510171011e0089041004e03e406a80071f1200fc009808b011a1e1c3c491e10f36210408784c109d6167428f904308660984023845b208a1ae42f482b52061011e02384c2804f410400880d5000e3e2401f8013207e125c04587870f36043c0138ed501f610dc49a40fb800e3e2401f9041207e125c06a808b0f122104260851f2381009e22b8210802340f4008844d2081004681e80071f1241044c387870f36035427689290022009a079c0d5000e3e2401f904101e640f422684ed130e009c3c38011031903ce82086af01aa001c7c4803f010a11040468493092e40fc04183e101f6127c2a0842d2a7a3f7c27e8537020a3b540798430820b0f8402782550842191c1fe40fba082110435790430b3a28c42638ed5109e08f401ec1511f55002625180131a92001c9008013094635241f08055084e00242ae852b0079002600984a31a9228bc07d8105007a331c28d8d47027e0022082c4df033a154207dc013094628bc02a83e1084e352457693a6808f37ac7a180d502e60f840a885050106004c7d5851b23be12dc130829b001a3a240db8fdf207615344e880471cb103e621b8013126a08b2079c0071f12064407687770ef205c4903816f000e3e240c881b50366410c81d84b71a0e08d2067c0eb0a2215fc90a40c996664ecc4944021aae62b1c1574007800e40f48208231019e166c21d802109d6157c27d80f902963eac285953510c61d848d7823d29f627cc8218105207d008611880cf002638bc07d80c91e864e0c0108fab01e615a46f94021a082001c81e843b0a160084a0b84c280434104285812f01923d0c003903d019e146c2c1858b004207b47ef40fb802608c431f8f4301934104003903d087608c4067859b0316035412184c11daa214c0a691e129fa3eaa003d0410462004c220800710a6459c064903f01f63d0c59b820c81f7128c31f4007800e066c820844100b208c4067859b02ae3b5406c827109823d0c2498b372996109c3be8463105a176401a80fb0a69066e820844107c240fc0648853041a033c2cd80d904e2066c26040c9a08211048f080fb29f5001e1188013000e0f84367903f1a923d0c24b82930419001e2759041088208c406780131c5a38bc0ab8ed501b203244299167000e2cdc96f8f431ff24e0c31f828d0bb2102c22c8650819303648208441019e166c13884c11e86124c0644293a082115c59b878110820344067859b098109c611880130c7e4104067859b01b2115c96c42438462033c2cd818b2ae62b1c44d4235a05a27bc818423183b2033a116ced508ae4102108cb3701a22ce2099c2f5066d033e0a58fab2082142c00980cf036204ca0cdc4971e8504ce0cd8fde819f41040678437221204cc3bb815719563b52099c761235e10bc0088132841f459cab9420d82ae3b52003d0451daa47848b38b3700ce01b47a180071cea133c96e8ad50bd107b669a83be8317004c249849b0c7e)) (q (ReplayFast.packedGroup 6 0x1240ec80428093016c0168f9700aa05447e380eb06b6009c19180e3009e25340248f711026541494c81bd00320bb4293807306321cec1cd89ab091e021c4ed840d21dd01264a688df00b600b47cb802720960bec1ad923122a233d4024839b059219c418b803d13ba35741b8906702120f5c904880880ab016c0168f97004e412c02782fb06b63bfc9fd803902be01d46758ff100f203b4032807d20fa11ac3bb877922ca1f04088805507360c7418b820b20ce35741eb920880ab2acc0a08055204642bc0f182031d2901f617d8065037e039c0ef807d05aa47e455986c10632006433c86f50292306c1a240659f2e3fc407680391ee2204c032407d84ea0e6c18e91f91ee2204c454405b86b6016c016802702960c8c4ec874f13d5016e016802706b6016c0ab897d02960c8c5aa811d022a048457188fd16a605b408186dd0cde04c4a3e84c5223d01de825824520f9016e013835b00b6055c4c9405b82ae013c016802700ae04540a5811d2a0a01dc11f824b1d963b148fc805b1d6d01de07383631db63f847d780d904c601e40d9881720a6472440e8c4f20a9016e0d9807906c60aac1258ec101de0eca02bd04b04963bfa027c02d24dd010e3a689e2805b009c1ad8965078e105c3e5804f00b6264c114802d008612844a7404384be093481a402d80fa0d6c4b283c7082e1f2c013804f00b6264c11492a9022a0ba470b8057072a02ec021899d0262040c03b808b005a0aec0cc408b8d061a343e9866f196233ca021cb8d120a010c045836306de2de43448b808117022c3a58367186d022e5a88689169901f602d896b00cf2e0c1b18c3a80b7016c4b58a6480b7105c1ad83c72552052c735835b078e105c1748e17072a4aa45fd8be917c204543ee804f0e560ddc0138a4f00b6363c5458a7308b21b047d6875d083e41a48428fcd209a3dcc193876e80b70d6c20b83c701764aa43e58057022a26741748e170262040c45b404f872a05da021c02d0566310a016d055048a423a013c02d06b62b6c013926f043a013c93c81e91a6249f402180bd0572179c83e8eff01ae016c1cd820b29e6359c0b68a5d005e19546c3843f215d016e1ad802d15b6009c937821d009e49f483e9279016e02f40f490671d0644cc13c8f7100a6027405087910232325c2eb90d0809f0d6c0168adb004e49bc10e933500b6019c77f804f0076419c0f2907d288e07fc257406786b62b6c60f802d004e49bc10e8067288e01f411980b722660e6c14783d30c7e0c7203ec35b03de01be0ab831880cf1f9c15880e5003600a401882d3073636b2016c35b15b600b493e804f8fce0ac400d8029006236b41cd911e805b0d6c56d802724de00b4698805b04ae0944027402d86b62b6c013926f005a013c128825f00b649e4021806705723bfc783864514c22b7a02dcadb06b6408c02d83b9009604c2033c35b15b6009c937927900860ae477f83b902da279ca7982c3089d016e60f902302060ee2027c35b15b6009c9378eed20fa010c1dc8c1f009600f60818130805b0d6c56d802724de097412b8263211a416c83e900f0f9217ec1dc9279211e0dbc4b5836702da02f405b80c70e8e2c9c3af86a10cda53cc845837d1a1215047f34027878e2abc3e54021a9da3bf200ec5610ac600d2009c00b171100464dc8a5d13f2140c67689d2801717cc3ce400782e6004400380d90059001e004903f001653ec41b87810022001c7c488750059002e008800b003a004c0df81de803b410400580110b3611040168009207e001c7c4803901b20084033903d0f0221042608493092e28547a1400b803a3b540c78505208211242839043007a07640058f4300aa009c81e403da082141c821801d1daa14140ec9041089200440df803d002203fc0038f890072063c004903f07ba01f40058f4300fe06747ef80ed01b2009c033903d0eee0f8c3ad81e1006500f60c7858f0016025c0ce8f42803b0544008cfab002200747d58009207e00f40b994fa807f12eca2f403d800e3e240758009207e0f74009882f10664afc882846f242a27ccaba90431fbe40ec04089d72071009e0e18009207e55cc06c87770f0210fc411884104b211b458686850a6e1644823401d9f56124c0038f8901d6002481f83dd00fa004c24b84951e8640f402a8a15145e281c0c78fdf0362007406d9031050e41048168ff90a1644240f28766803b06c40038f8901d6002481f801d0f4647248c2836902de0a6c29d90430386339c25d9047055240b200ec1b1000e3e24a3780118a164102006cdcd0b1d00260068f430022012400e90432082001c7c480130a0e002404f8493094640f41df957911e9002600e90432082141c00880071f12009c7ef80ed001a3d0c0c780c9207a002425180f90b3a130c2bd845b0a6e411466385e90c1607646624011803a410c2338010803b001c7c4800d1e86410400e8493094640f401e8ed52ae61de441388f4807b00740068f43094640f42499041000e3e2447a88250ec253f401e401d896e001c7c480271fbe03b40068f432082004c027903d007e028c05094bb031e007476a89290d2a12243cb80a90a6e266a01fc04f207a00347a1801304ea00fc00e804900a64e9c76a8ff90ca6098414d902d03ca09bc10787da807f013c81e84b7000e3e240138fdf01da00347a190410026) (q (ReplayFast.packedGroup 6 0x4cac2a4803f0cee1bec030874918ae002c00bc34500a622ea005c4170cee1bec147937f0522454406182cb0016235c11b89d502ce2552000c6770d8e1b0c323807900c2005c5c884b70001005e2a481d903aa01ec2d186770df6166400b805380a62b2a03dc589011901e633b86c703aa07642a4807b0b1201e4046cf9519f20d1203cc6770d8e07540ee807b0b12160c2d181d90a924edc0478fad0186121c5b6948100fa01e40c3802f976600ba03cc6770d8e2234a4084170d86191c1c980790dea0dd41d287b300a101f613985e1083a1024202407ba6562e2433b86c30c8e1b1c2d181d503b2152437d807b1596161400b911f16da52041d082b1001251fc015816119ca0e2403e9393011737f42048de880fb016430c842b170900ae91595a4802f07540ee8677059e33e4314801700563e544398421178501ee03b856b0a921bec2cc8b91096e4dfc0008b990b5a186403d8c9319ee2f4c268844680f716b4346930900d64cc203bc7090e1e337a031c7b308720e0202ccb251876324c4d48c790a7232e43dd810b07e21fe442d92b513be00145c1405380120e82028cc3d154626240438c470cee00bc5d68afc805f00640178d5514f5013e0f9805e80932aec6494045950a2b3c1d48a9880430144029805e8017235c55c89768013011433c855b0e52015c0058021042a355437d8fad0f9e00242a99371155a153c6a883890dd21764062919500ed00262ad87290016011433c8057004208547d680091aa2176421491f909610026024855b0e52002c022867900ae008410a8fad0df61f3c4ab808308ee27444f8804f0ba6190400482ef147a36d403c4009882e05b4698896f06ea2e2438882210011013e10a93bf07ca04dc94d86fb1069012633c804500160084394855b00ae08543e789570092013c4e89370809f0114005867900421ca42ad8057042a01247d687cf155a16142c389f1009e4efc94d83e51c924f8a027c6790bb219049f08053188101266d885d9168100862ad872902f60e64024873e8017013c3e7855b0cf2013c39493892656015c022800b00424dc403b4021a656153402c400b8ab619e402786fb00f605b43e2938926561ca402b8aad082e0dd45c4802100c6022c37986e700fa540c003800b0126174444e8a1e81174cac33c816d17120dd420b87c5103636942f183ed080e106c046808b0126001c11c898d017a1012049c24112b9022e1f6808a811b1f2435f800722d2022e4f48a1f12a6274c519844109e90086027932b00f6156c33c816d0e52015c5568b8906ea105c3e28eef148a20f40f8808b0bc6106c007802111821012045c07d0ba20bc4010407d91824a5203dc55b009e4e24995804500ee013c03d841b148a19e42ad8eef0e524cac02b804526e22744202803f011501ee0278a450cf2156c77787291f5a4cac02b8d5127c211dc9b889d128da01e61e1931480b3156c03b404f8e52156c33c805700f201ec23d937113a227c4032805900fa0bbc98a83490782013c37c8cfd0bf61b0a03ec06526e227c433c807d2aca4a2c54786050d8501f633c836b118901ce53389bd135607f44f24059808a0164394855b0cf2015c02a405b8cc2295455f81f71635016633c855b0e5201e403d805726e20114039807d107a156c04680450cf201e4039807d00b201ec394805726e211ec4e8931507824f8423b83c301262fdc511805a8127156c394867900ae01e4022807b08f64dc44e889f100ca016498a82ef0c9a17f4045cb6d0d8d0166046855b0cf201e403d872900ae4dc423d89d1008a01cc03e93e1011623042028059107a05b4309841706ea024c7ee8f3703223e12049c961134a26844b4956312a5022e33c86c7008a022c4b28b3c811719e42ad808d0d8e022c394807900f6015c9b8847b13a201cc1c982f701ce19e4361855b27c21b1c6188093082e0dd41968fdd202640047d18ec901de03646bb4093829202b42c6408d811619e42ad872900f201ec02b937108f62744032804500e6128c9188093011a027436380e122de006404b409d808a19e4039923111820e4c17b80978292160c3e1845f17b9024e03d86790ab61ca403c805726e211ec4e880650e7e11dc022807300fa0bbc98a83c328da024c07082eb0e2e05a4a9385f90d8d0236022867900f201cc03d808b0ab61ca402b9371011a03849ba89ed246211ec4e881df0f0a0dd4246408d808a19e403c8073246201ec251808b0ab61ca402b937108f627444f8807d0d8e2304202809300a20f140ef878508be12742618139125a3dea045c55b0cf201e403d872900ae070c9b8407d8cf2156c609407b8cf2156c258804500e60c3203cc6790ab611fc48987e101822cc4334818303021bcc21a854f012613a203bc679096251b4694407382f6535c032c7370091016e21286450661015e37f91a880ab140c3aa8360808b19e42ad83970e521cfc7d68223008a008c3718397027619e414a94e301322a22027c3490a190126371910c8027004c00340458ab6154c022855b0e520e5c33c934d0a9d0116239822326e1010e0029414805b0fbc05d813c804f13340d6401580b600b4013904b1f2e010c02b8077047e09340a880e3204642e47e387c718622074075843720ce42bc85d807b03ce0f648e780450029010e016802706b601540a8832313d6) (ReplayFast.packedGroup 6 0x157c00580c32aa6089c62d8515270a014c11d400b98b6030c2af86fd00321454005924908960ab4019400b803214543408f5918b6000c03a81a500163144978400b80ea020c00c86cf0a2a2bcc7ac8c5b2aa6030c26b86fd0e4e014438a85b7125e002ca138c7d08320be2028cc5b003201d400181a5010614543408f59018619245948afb13620a543e3805080eb554c00c80c31196014e39585c480330064001811b09f24d9497f8e6b0067554c06186fd0b8e2d6200ccf5925fd002e87e85bf00a1000e53f80c309ae44d4001938b1b8e37f4a898739003200cc00587a500ea16041a0812b00a6285a03ac7390186027c1b2829900a7027436c400b89ae250453f91352b2e000c6e38dfd003200cca89955308be056c0b68417001500ce9db845f029a146a00cc4d70006544c6fe8dc714fe030c0098e6b003204ec4d8858100ee4ee401982cf05a233e40a182610a3500ce0018a7f01864e2c39c91351162027470a40138062014a001c4d7128244d453f95530802000c33a80130ab2014c019851b291e477c3354033827e07140198d5f01fa01d2029c6750b7e028a009c0a10007135c89a8a7f000625040618b030cf639aa001c0130802135c4a080c31746014c498840109ae250437e800321fa292c0194003a26a000c09f8117297a152c28d40038e2a29fc89a8335270a554c0098931080210441f684d7128200cc102816d17120ee420b837525ee425446a8b3b11220c3c00140138026072c89a8a7f2aa625943d885468027072c200841109ae250489a80532aa61bf400987151efe23ec87e813f198200cc87f80750b2a02a47ac40138396554c04b80131eb2375c05340138822135c4a091352aa6004c1e380a9824a257c10c401389f2004c20891350dfa0cd49bf864a812f004c20084112aa6135c28d85130dd6025c09283c7024626bc3254097827e100426b8941226a554c0618dd7078e396c04b80328027072c20884d7128244d453f9553018602a40098db31bae1ce4056851b038a08bc5588e351c2902b66eb8f590396135c4a091352aa6030c2ca80bf109213fc10c926b012d004e0549553024a2a84231814d0a3600fc20b816d002502a69be81cb2aa63d646eb80a702aa146a053cb8d0b29014e53f95530186135c393872d0dca1bb437887290e5e1f5c9c59385003e2adc89a80530c7e0a5a029c7270e524e1400f872b00a6072c71a40a38cce0e0c33540a181861bf4a10409f8b664ee204ec0dd08bd025e0f589472221024e0fd83f706061fec3fe887b02d5023e1fb93c509c90236328864d0d2e2982045c74f181501f603e8755259101f60b684f1260614a403e86a3024a440c1b98d9524ae2a7495481f509920fb43a488ab034208043aa920d26124d0c6fd8bf5172e05949e4407d8a5205b400284f1260605f43a488ab0c4e1d549068e6b25ee0d7c5fa800103b24dbc1f68dfb006a15ac47f81f511024d6489081071222375c984407b83f60c1c1a580f50ff9003623f800d1b2d01e60fd94d2803b007470f403d800a00f203bc4db07d501c62b0847880cf00140894063809a5652030c70300ed0166002896a80af001499a40538e5229a2028c6750af9013e2ab830a809707641a240458cf21972017c6b70ba900b6016869b0fd900b61cb8be880570b8c0fe924d0ff61fd4443880b12761d0c8c0401d801235f200cc5b129e100562b088e8801f483499884692611001e45d86c68003001c00085d90c8e1edc3e1846127fd001e00086770df6001c2d1883d0d961b0c041808f0d7a0a14a4040078cee0134361400396ce2f2a000c0010096000c002835b0f960ee400a83c703b2010c0ea932b0cee001c2d28019005a20f43098647001e1a8c2c183cf06c6526a007cb890a9219dc00783450679003e1e7800500ce0d8c1108c33112208aa003c0010096000c002835b0f960ee400a83c70086152499586770e7a15842ab855f0b460c548cc9441063a3344a3a804d0dee1bac007864702960cb41368517079e095c11f8ed112f5000e00081d5000e00ac39e85a3009a000c33b86c30c8e012c46c801c805719dc0008017000e012c0ea85a511b20064016883d0c8e00769ff8baf001e075a00cc54915160f6c6e58e4c800f00040258677000e005c1dc83731b5e0fa40388157156a1ecc21c40178e56015a003c73d07d20ee4001c2e9009d00060ea81d92656152433b800100061b1c2d2936f24921cbc39e8557003a51d45c480070a0212f467c4007a5ee19dca3a84170d86191c363932b0d82447c1588017029e05740038d8d024e257200bd11f05622db4360867728ea4cac37d801702a605641ba92ed242e4d1c99983cf082a3214028810b093a2f540fb8044802f105c00b81c5071e018c1e74017882e0eb4005cd8d2661000e001800183aa07740ec932b0a9219dc2d18001120e12ec01f883d1aca033430986470572002c00b80190d8251fc2b88fad074200ac2c1807d25ee00bc0c392950bc60144680800f03a100ae1d088bb0056058467283892726022c02c874f2802526c7aa4019a656241c6b286770df60a3c9bf8291142a027c06185e3003222ec0c29510802f4cac0ec81d50b4600040ee8549120e359433b883d0c26191c25d80cd0572002c62b8017051e0a448a880c3079e52dc46b40178a9219dc37d80168017)))) (q (q (ReplayFast.packedGroup 6 0xf421b8e6b0d5e38c471282a11c0600ec13b91b680cb1cdc371838b00461cd437d86fd0dfe1b841b2821524d61264481809b0f060a9a02ec45f007900c673580230e661b1a00dc03d086e39ac35780230df61cdc37e87331bca1b1c3228193286e34e4148801b0062001405c8d331c1203647028e0b053a0cfc19d8dc11c1a06dc447807722ce124c213942e80b70dd4734403d807a11045944027804e016c6ec805b0dfe054c20b8e70807b02c46a94027825e1b6c370851700b639ac01187330d8e1a0c6f286130df61bfc03681f52b5e0854935819304ea01741e5808b00f6009c01e86970c9a10dc03286fb199a1bfc58786fd193a07d473586af0046497c4cb810b0d76349c6d38d9f07f21882032c0230e661b1c34c86df146e1cdc37081d30ae6022404a8434807b1bec66686ff161e008c39a86e30e6e1ccc3708cd7061225cc5d5846700ca0edc2a78295030e026c65f40278dfe0f2c37d8ccf004e1d2437e81b90dfe327c5888753019e00f2013c6fd0dfe1d245888c810c76006464f81671332008c39b87330dc222fc461885910da539c66c8d97004e4c22045c6ff0796016c0118e6b1bca184c35786fb0dfa355c7308e3b053e111412385bb2a0228ec5208a2b0bea2fc202ec0231cd6379439986c70dfe1bec036821504ea064c02d86130d5e1bf42888d571cc238ec14f8445048e16eca80808b0bde01744688a3281171bec37e86ff29321c1439288bf11061d2451a87f314a901b601187330df61cdc37f806d052201542888e1a80bb1bec02e406d80da01ee5218a4080db016c01185f680b71b6c370806d025e145c37e87350b4a39ac0118de50a4a114401686450dfe04cc37d805b0c26117c28583ed0116560c2d4834a80db008c03680d901b634fa036c6ff00da376c20b81531ce501b637f87350b4a16744e5806d1a56054c6a1406d8dfa1cd42d2859d19521bfc4e58e6b162e008c6f286130d5e115c263885322ce1bec036957310ea01ec67f40bd817a02fc69982471c0502fe1298b22817b008c69f8e09048238a205cc6fb0dfe0152051c023014635e46b682771ae902c62228b2880b729e43894023815e02e415982b10dc61cdc37f80bd00b60dd40118e6921c20e2c05883b8817b1b6c37192d28173447c01190e0816f1b8c39b8e691ce651cc039d3030771016e05b86ff06ea105c37d82151c160d8403987b100b60eac73440b785fa0892058c6df0db61b8c39982b328fa0d440b640af8dfe105a056c3ed18c902a62b08eee814b29940fc8d128117022c66940938002399a00cc7490eaa1d4c6108e6705ae001400c80010eaa1d247548c110e021c9403e88b30a520764393866f0dfa157c455873f0cca189c25f8413006a1b1c1428cf28033399c00087550e9230a400c9553180a14bc0a288ab03b2024c61785a9014a52441a34019aaa61d5416b80050e921c943818c2f1cce000461480190e32000437f806705ce1914a0485bd1d464c6c73b40a5a5fe39ac0ec8755000230a497b84710c1e284a049c0011efe16f4a0483e3120600d200cd2f7267a006203bc077015d01be25d813680cf019c9ff88ab00cf0dcc173806f000a1eca02ccde3079d00f61fb81fb005a024c36a86d70b9a4ba4272402d9cd6105c37f8043007a0d9c1b1800506b6247497f8059180600b4395839505d24aa43e58a8d03e6112c2d2891f221a30cc0ab8be91a122744937817705760cba02cc00506b6049451f830112a100b601e836306ce105c97f802d00b202940338b9505ca00141dc83c703b2260461d870d0086309c2658af726122a2c54c81f9015216f46de8e1d171102a601e836706c6309c54c81f900ce132c2758981000a0d6c5f986c107ee450c0438f39020e3dbc684848f04aa1232052c56b264e0b1a02cc03d06ce00b497f81d906c62e5420b800507720f1c4c08c3b06b6283c07881d518064c240c4816515ee15ac0d787411fe500b620b802d024a4bfc002835b0a5900b6021803d06ce0d8c6138be50c62105c37f8c03014a00b4033949b0996016439492fb147211646198fb517e501660338043007a0d9c1b18c2707ea18c498482c7244210ac3168857171230cc8908b1f08ce2d92016c417008600f41b38363184e2f9460180a507ea18c437f800506b6016497f8a8b2612133405482e9255200b408393cd186502a660184cd184e2f941fa8c3b0e1a0f1c1dc8b9505ca3a04619872708b2107c053c08d2161016620b8043007a0d9c1b18c2717ca300c0528a9927e22204444880b0f7a4bfc01e836306ce2a6420b8c3b06b607644c08059172a0ba49548899020e2fcc8868087032d016602c803c814b18c401e836706c630ec1ce839b072a260454c8b9503f24fc43b88881181e4bfc4058059a48605840b287852611010e00092fe807b010c02c803d000a00045b8403d8086084c01e405980860dbc0028ae300b101be3db806e8147028c13d827d1c81028e70282791c11028624089d28083427c7b58bb50082126c06a826a813f0fdc6ee9390812f4f6492e40218042029203bc0770eaa025a04ec3392755025e03b8749124101de48d874f129101d65c487551bf22e22028c6f309b2136c2cb403385d2082200cc2d7000a1c9436886cd1f25002e061913518b63d64579800b044e102400c811707de19fc1038b028033) (q (ReplayFast.packedGroup 6 0x54428c804b0186185a050d433241a23fc1f69408812b1fccac7802980ea0066a19920c802b13346374005838202543d880cd072e19ec00292ff007e01a497b8397152e51ea002c1c1012a0b3c066918325fe0bec1cb867b0002005401e803f00d22d645b185a32612018c30980d1241a033c00281fb00520064050869081a319ec1cb8069007e0054000897924d6071a067d20d26864ab494080b8812b4bfc04a80cd838219ec46c40958cf600f42d1804d0d8d00160028094814b0014052400f800a003a050c0050141032e00283b08193001410b40c7800a526a062c00510e10306002825a817f0014a0040bd800a05e205dc0050c3102e60029330816f00141ab40b3800a2ba2058c005077102be00281a6815300149f7409b800a252a049c0050a6902060028b9480ff00145f9407d800a299203cc005153101be0028c3a80a300145e94047800a340a020c005170500e60028b24806b00144c04029800a289a012c005142100660028a3280271364984400d8ac20192004c673015215840ee92491ab610d404c80810769001697f80931bf6026c00480050049002604d8009001a004c37984db09b2165c01482d7003222fc4418009007200d40fa817e80730104009800d013600e433d800900a2493a020c029003222fc44182d7001a4e0447f40398136004c3778ba9001900a600680130012026c028816c8027026c0128013001a0b5c00c88bf110600e40148009006a07d42e783ed1c1e4c0a014c56702520c4416e4013801a00240098035023e0104014800d0012004c01a8019117e220c16b903707da23fc59081fb0eaa2832020c00d0012004c01a8567008e026a009c019117e220c16b800d0012026c2e081f506ca56bc2e783ed0052004c0cf402985ae006445f88830b9e0fb40068e0f1a4a3072009cdfd0025003604d800d004b05b498180070205003695682d7003222fc441800d03ea15dc3aa8009194d003600482130069002673380090136003403f8681004a138c98140258e4e0a2c02e93028013002431d8019117e220c16b817e801300240fd8de2801b399c98b80090c76006445f82d727c20fb403c8de280134be404d863b0d02002445280a91279002631d82d7003222fc441809b25f20e6c1f481f51a4a0024927803928f6041c1cd83e9040a0dcc881803b05ce006445f88590d0234ec984800d23f24a2c322946300fa44ac65a400d80721a0469d930907fe51ec0838373007610dc00c88bf10b209d441d93e1095a1cbc23a80e907ce527494d807d0b1e44ac0208c990ada4a8a004c09b25f218ec004880508fa2292004d2f90072399c04d863b001250cc0068029176100361ff88a480134be401c83ff081e026c1cd87271cce017401d863b015e01bc004855b08fe030477580250c4a0032057c90f114901be31d83ed003222fc42c930924424be401c8e67013600ec1cd872700ba32a2006c55b0e4e167c09a95251b2e02cc0068ceb22721b9c065806f06b1026e10980af07be026c97c40af8136040c00c88bf0fee220c16b80050b921b5417f40a387da0d7a04dc103003222fc44182d701361d543a48a9b186a3b0c509409b8072040c00c88bf11061d5473384dd0e92187a04cc373069a03dc05d8248812b22544b0408b87e22ca2044c563007a39aa041c5211651020623f866880f7005497f407783fa0c1a039d2c9181d00e60338038800f001c9524047800e011a037c0070a1901b6003942080d3001c5654065800e164a02ec00708b1016e003844a809f001c457403f800e522a01ec00726fd00ee31392fe80731d2401c8043187100e631d8dfa806f010c735403187da0fcc3328b28804f1a0c3098dc280470fd45944015800e005200dc613101d004600383950e560004565862311b5001e008815d000d0046057837b000f39ac01187330d8e009c00381cf05760f34370949d0021001e003801100361b8c37f9203082e016a003ce6b007a1b8c0038737071a004401186fb0dfa1ccc37f86e100620754363845f15ae00dc10a83651206126404c8435293a2b7a01bc01b017a1b8c0038737071a004400d9203043900c6008801b0dc6480c37180070e6e0e3403940118e6a1b8400380310aaa0042018c0831cd6008c39986c7004e00c403781dd13ad00c60038e6b00461ccc363803d0036004423386831bca184c37d87370dfe1b8401b80312a4a117c1f68d4b052a126405e80a3136a37dc4db4037804e39ac0118733003615ac36d86e30dfe0a240e6841706b20dd405b403183ba009c00885871cd6008c39986c7007a020c00386e1086a013c22f4011804e39ac01187330d8e12ec1da40078022001c6a5805c800f00c401380110a9a072473580230e66001a018c0270022153425b80811cd61b7c36d86e10a3253e491e81db146e3512008c027039239ac01e86df0db6006c0d480230e6a1bec37187370e661bfc370866b006200fc1c58011006e08549358295054e06743c1403780461cdc3998d33052202e2008c05d0e6e39ac01e86df0db6006c0d480270e6619ac018803f0392008c0328291002202e47044011804e072439b86e3071600dc008806c806f00e401b803b1ada454c6ce4011853e008c39b87330522006c05e803d1cd603640b084370d5e1bec37f80690efe1fc416684170eaa0042036c01b017a) (ReplayFast.packedGroup 6 0x840408035241a00cc04292ff0cf243bc87983ed08ce0054731403580424ab400886790e4e00d431192fe806b020403c802503f201bc01a804700ea0184199847925fe2204400880b003e002460a4047963e119c02781651ac221bc1d38885004602342e7403380f200940fc92ad00220084040826905021f943f1888510f20ccc731893b00ea120c0114021828e004602c93fb008e010c5b192ad00f601fc03c803507ee021c0fc800301764bfc38584cb011200841ca82e90022483405e85ab24ba041c440805f25521db4684910d0066458c4088e39182a3d1c1958f26802301649fd804316c64ab403d807f00f200d400180bb25fe022433780108113132c0fc808707ee343c040808b241a19bc044807514a2222c3f484bf0145022e134809681132c7c26e84671cde022a03dc74f008f4fec02c8a8111a60124043930500de0b043ac804700022d8c05280c10ea24f5c3f286d30b5216ac00180bb10b613bc03a920d09ba020a00fc31f12ce020403c801f02ea00a2016c02d00b1012e022805a807b042c04c403780ba01d2002ce6b000a4bfc022803c800b39ac002926f014e058401b8b63009648347358089012202b403d800301524ab405c84e52246432a048ce6b072e1cac04840ad815e02763a7809c814f39ac00295a0809739ac0028089072e0e3c0de8b3f0d32568c21a8cf900963502048cb5925fd012ea7182f7072e0e3c5b480b5012254ec0258d3c813b00e49824033872a027401940038006025604a92fe81474d3c56440a1806e000c5b1408ba55a031c04584ee80c350ac03a80690142029c051805907ee13342d4873d0c3629441e888812686000c05d810722420594030853f180e15d416f82e5062e0dcc02040a7a5fe158405c40a3a5fe157c95640a1808a4bfa044c08925fd026626584f2812b00045b140398072042c46940938b5602fc02a80b9102a4d0a047cb6303f64bda046c6311651019621e8b2880bb10ac59440578a6e1662029c5552611013e23f93088097121498440458aae4c2201fc729261100be0168308803f00b44b640159bea35aa007c1fd26b201dc1f687fb107621ec24880851a4a0a0c309862e801713342d5877527a2184c3419592800739ac00f92ff00062ca42e0803f005e483473188891096013c98480450172003c00a92ad18b6002c7ac80bf02ae4d4424e93431ad218d200ac03f003e398c44485ab2052217c97f94a5002a06446864045805e48340279309007e007c731888122424bfc00185c10cf215842d280450ad6015c9568b6508ce2d0445a84e1293a012c02980c300b9015e00591b11eb1013e07892fe805f00fc97f80f1005d00fe97f800316520fb41fa8c00805f00bc95692ff0cde000c2e0803f011a068a01fd2ff0abe316c00185c108ca2e2c211402fa61219bc00f92ff00062ca401792f7009e042c9a18057007e019444587ff249a01a6898808080cb4f2c031d43300e9013e99f94a5009b173443086d5269500be275866f25fe000c2e0806700b200bca1980750c9a55940d1841f209e088404a401fa5fe000c59485c103ea007c3938e6b00aa02fc061800b000e0174059841f038e013497b8067005e02c41e380a6803f39ac0fa8055017e007c97b804d83f6016200fc67b25fe030c034930900164ab4266800316520fd490680590c624f34083835d00ba02e40078aa5010a35ba001d2ff1cd6013c2e080f12612000c03292ad099a007c05c804d00ea50cc322845d241a018c98d84270b5615ac5388342809b39ac03292ad009e03c49848003003e02e41fb8059011e00b421b85050c36294444587d5012615ac02685a50e721b1c15f82650442026404ac8f91829024e02c83f714a2222c3ea861b278e00b42cd86af0eea4834393866f0c464d0c084809310ca28c4429826701b6131a00fc6790ac236f42de92491132356c03a856b11b2389c440912116ca119c258801f01be188c2b48d28811f4ab4266808f1b7a16f492480750ad6389c44088892242217c5b280ad2949023e95680b9017a023c26e861b00e9019650780039cd603c4984804f25ee028c06680650006316c05080bf07da01d416d888b0ffe0c1c182936b0dae1d3c04a4065a55a133403240cd9b7a16f403a8e27082e4ada051c1071eb2561495640a19eb2135c38a8944812b16a416d888111164cdc3ff80d3182901b60ec80ae80cb4ab405c83f7267e02f42e684dd0b5201d2027ce6b009e02fc02ac1f900b1013e97f80f126120154027888910be22040fa867b0186000c28092ad099a01640fd92f700ca191403a85a9012a01bc384876d05be0c6c08383d1294a02e41f6856100da033204ad2ff0cf607d4061850100ca191403a805903f64bdc01680f12612000c95684cd009e222c410888910be2204434874f012a1b1c34185f1068e010204ac67b0186140415f8095249202e427283d5020e017c18e8373016102562c5858919f1019633d8063054a162c1688cdc80ab4bfc30985c100a9013e2e08e6b009e184c97f805580c6162c2c489cd017e07e4052874f0049013e735804f0146470c47f8028809f4ab473585c1012a028403a91c307da4bfc07893090172133433c8b41107615842338085019a1c9c032804f01864d0c02a80bf002221ac05281f90e9e2812066d2491682158433c89f108be))) (q (ReplayFast.packedGroup 5 0x16ac4428075241a173c26e80c4800739ac00180bf0006001c004805916c60154906800100760234692888b1042002c03782c107a9002e9068b6300aa000401d808d1a4a2204405880125fe1d3c00580671132007c60a400b8e9e4bfc9068679000215945b192f7001e00ac0838081168e00740054009800200ec05080bb095200da003c0070006000401d8565014239ac33c92ff017e02ec02e807509520024005c1dd1a5100265b18055241a349444088790cf200042b2846712e635ac3a18051002e1b3c00e40078006000401d80651cd6000401d837f0c262d8c97f8dc31b622f7c3418467241a503c2d5889f017e221402a85cc8007000c5b180010076023403e8001007603145b14003800639ac0058007001a00443a780088023000401d80a10259003600280010076159403383c71976019c378876501561352003c681000a000401d8565014201bc06488d3000e4bdc00a821e800f39ac5b1800700f9002e002800100762d8c05080b100ce4bdc001800b019239ac00380ca8017000c000803b000a02c403380a1075201cc02e80751cd6002697b8b63004a001e01780188007001403440019cd6000c004800725ee4bfc956874f001a00049b5886116c61ffc0059131000a4fec05f803900ed002e97f800116c630ac02c40038012001c956806f252e002c040800301764bfc265870b00022d8c006885729de16a42d58028801b4bfc00180bb007a3432005d2ad000a028403984cb00f2001c94b800925fe00045b193fb03fa02bc99f804d09e50026003800b255a4bfc0368009252d002e9fd92ad000e4bdc04e8009a5fe00045b1802307ee2d8c02c80b9011e0332003c009000a00b497f92ad001a02e4005874f2262001c9068011007e011448f4011a5fe003405c839b0cf6008410f81d926864a140b280110ef5008623492ff00022d8c1fb80030176132c33d8563268605949e48beb013d001e97f800116c6000c1cd800500b6012c00380612686137458f8165016e25fa005c02d00124ab400680b925fe00045b1800301760e6c002806f0102002c906805b0096001c030934309ba2c7c0b280c712fd002e385800116c619ec2d5800b043e00fc192806b01061a0c3468ac500e9002e02285750015003697f800116c6000c05d84cb073600142b4800d03b200fc942920d268616ac00a806f01021c2c2ba8165223a37bc1b98c14802b4a1401f913102ca54dc008c15d1bdd00260088015017e01643a792ff255a0b042b0800111322d8c05291310042483465280088043176c013827e8013234c00080a516c601c4023807510ee00240204015812a009403c801103f2) (q (ReplayFast.packedGroup 3 0x2600392f71cd619ec0018b630002002497f80b90e9e00c404d800ba5fe2d8c0008059011e006c3e84009800e001489840079cd602fc9a1800301722d8c000800700624bfa003c0870016000c5b1800125fe0154004855f0026001c233805302c206543dd88850b9a398c2d389b32419002e00188d315020124043800116c64bfc02a855f00620024009800b241a16ac73190291112119c3de86c900a5002e5b1800125fe00c402a808700de50cc03a85a927ae0b0402c400996c6000497f803100aa021c049920d0cde018c5b18001014216a49eb936f057e070c1278056800f021c00092ff00624d4481488470b52) (ReplayFast.packedGroup 1 0x1cd6010c9fd802d000639ac003839b00024bfc5ac86ef299d000e0038e6b0cf600140018b6300024bdc0048d0f00fe020497f80310015)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38780 : (runProg 6 (evenMask 217) (s38780,get4 s38780 0) p38780).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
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
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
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
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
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
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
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
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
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
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h35 h40 h64 h76 h80 h84 h85 h96 h99 h104 h108 h124 h127
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u39 := (R u40 (R u35 (R u7 Z1984 7) 35) 40)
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
  have u3 := (R u35 (R u7 (R u1 Z101 1) 7) 35)
  have good : Claims4 f s38780 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3572,(R Z7502 u85 85),(R u1 Z4 1)⟩,⟨Z887,(R (R Z5117 u84 84) u96 96),Z887,Z887⟩,⟨Z1740,(R Z5614 u96 96),Z1740,Z1740⟩,⟨Z2648,Z6292,Z2648,Z2648⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3775,Z7703,(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5226,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1909,(R Z5724 u127 127),Z1909,Z1909⟩,⟨(R u126 Z2818 126),(R Z6586 u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4372 u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5372 u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2187,(R Z5850 u124 124),Z2187,Z2187⟩,⟨(R u57 Z3019 57),Z6857,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z641,(R (R Z4989 u96 96) u124 124),Z641,Z641⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5506 u124 124),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2427 u39 39),Z6070,(R Z2427 u39 39),(R Z2427 u39 39)⟩,⟨Z3359,(R Z7064 u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3619,Z7531,(R u65 Z25 65)⟩,⟨Z926,(R (R Z5137 u84 84) u127 127),Z926,Z926⟩,⟨Z1760,(R (R Z5637 u96 96) u127 127),Z1760,Z1760⟩,⟨Z2674,Z6398,Z2674,Z2674⟩⟩,⟨⟨Z296,Z3806,(R Z7755 u108 108),Z296⟩,⟨(R u7 Z1137 7),Z5250,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1956,(R Z5766 u124 124),Z1956,Z1956⟩,⟨Z2863,(R Z6694 u108 108),Z2863,Z2863⟩⟩,⟨⟨(R u76 Z480 76),(R (R Z4467 u96 96) u127 127),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1343,(R Z5414 u127 127),Z1343,Z1343⟩,⟨Z2244,(R (R Z5871 u124 124) u127 127),Z2244,Z2244⟩,⟨(R u64 Z3090 64),Z6899,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R u80 Z682 80),(R Z5045 u124 124),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R Z1547 u96 96),(R Z5540 u124 124),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R u64 (R u40 Z2471 40) 64),Z6120,(R u64 (R u40 Z2471 40) 64),(R u64 (R u40 Z2471 40) 64)⟩,⟨Z3422,Z7204,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3670,(R Z7593 u108 108),(R u1 Z42 1)⟩,⟨Z973,(R (R Z5163 u84 84) u124 124),Z973,Z973⟩,⟨(R u40 (R u35 Z1823 35) 40),Z5665,(R u40 (R u35 Z1823 35) 40),(R u40 (R u35 Z1823 35) 40)⟩,⟨Z2693,(R Z6450 u85 85),Z2693,Z2693⟩⟩,⟨⟨(R u71 Z327 71),Z3861,(R Z7839 u108 108),(R u71 Z327 71)⟩,⟨Z1193,Z5304,Z1193,Z1193⟩,⟨(R u40 (R Z2052 u39 39) 40),(R Z5795 u127 127),(R u40 (R Z2052 u39 39) 40),(R u40 (R Z2052 u39 39) 40)⟩,⟨Z2917,(R Z6760 u108 108),Z2917,Z2917⟩⟩,⟨⟨(R u76 Z525 76),(R Z4707 u127 127),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1376,(R Z5432 u96 96),Z1376,Z1376⟩,⟨(R (R Z2320 u46 46) u61 61),Z5988,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u64 Z3219 64),(R Z6959 u85 85),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5076 u84 84),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1590,Z5577,Z1590,Z1590⟩,⟨Z2560,Z6178,Z2560,Z2560⟩,⟨Z3489,(R Z7253 u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3715,(R (R Z7648 u85 85) u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨Z989,(R (R Z5190 u84 84) u124 124),Z989,Z989⟩,⟨(R (R Z1867 u99 99) u104 104),Z5693,(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨Z2751,Z6522,Z2751,Z2751⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4140 u84 84) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1239 57),Z5336,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2123 121),(R Z5821 u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2952 121),(R Z6818 u85 85),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z599,(R Z4950 u124 124),Z599,Z599⟩,⟨Z1398,(R Z5471 u124 124),Z1398,Z1398⟩,⟨(R u126 Z2388 126),Z6028,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3320,Z6991,Z3320,Z3320⟩⟩,⟨⟨Z811,(R Z5094 u84 84),Z811,Z811⟩,⟨(R u65 Z1692 65),(R Z5593 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2610,Z6232,Z2610,Z2610⟩,⟨Z3525,(R Z7328 u108 108),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3582,(R Z7510 u85 85),(R u1 Z12 1)⟩,⟨Z899,(R (R Z5121 u84 84) u96 96),Z899,Z899⟩,⟨Z1746,(R Z5619 u96 96),Z1746,Z1746⟩,⟨Z2661,Z6358,Z2661,Z2661⟩⟩,⟨⟨Z268,Z3782,Z7722,Z268⟩,⟨Z1115,(R Z5235 u96 96),Z1115,Z1115⟩,⟨Z1919,(R Z5737 u127 127),Z1919,Z1919⟩,⟨Z2830,Z6600,Z2830,Z2830⟩⟩,⟨⟨Z458,(R Z4416 u124 124),Z458,Z458⟩,⟨Z1316,(R Z5381 u127 127),Z1316,Z1316⟩,⟨Z2196,(R Z5856 u127 127),Z2196,Z2196⟩,⟨(R u57 Z3029 57),Z6884,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z649,(R Z5000 u124 124),Z649,Z649⟩,⟨Z1479,(R Z5512 u96 96),Z1479,Z1479⟩,⟨Z2432,(R Z6088 u108 108),Z2432,Z2432⟩,⟨Z3380,Z7097,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3635,Z7543,(R u65 Z29 65)⟩,⟨(R Z942 u3 3),(R (R Z5147 u84 84) u127 127),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨Z1764,(R (R Z5642 u96 96) u127 127),Z1764,Z1764⟩,⟨Z2678,Z6406,Z2678,Z2678⟩⟩,⟨⟨(R u7 Z304 7),Z3823,Z7766,(R u7 Z304 7)⟩,⟨(R u7 Z1145 7),Z5268,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1968,(R Z5773 u127 127),Z1968,Z1968⟩,⟨(R Z2875 u127 127),Z6708,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z485,Z4524,Z485,Z485⟩,⟨Z1352,Z5419,Z1352,Z1352⟩,⟨Z2250,Z5960,Z2250,Z2250⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6915,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u80 Z692 80),(R (R Z5056 u124 124) u127 127),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1557,Z5551,Z1557,Z1557⟩,⟨(R u57 Z2509 57),Z6128,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3428,Z7216,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3675,Z7599,(R u65 Z62 65)⟩,⟨Z977,(R (R Z5171 u84 84) u127 127),Z977,Z977⟩,⟨(R u35 Z1827 35),(R Z5671 u127 127),(R u35 Z1827 35),(R u35 Z1827 35)⟩,⟨(R Z2713 u124 124),(R Z6460 u85 85),(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u71 Z331 71),Z3866,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1203,(R Z5309 u127 127),Z1203,Z1203⟩,⟨Z2083,(R Z5800 u124 124),Z2083,Z2083⟩,⟨(R (R Z2929 u104 104) u128 128),Z6796,(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩⟩,⟨⟨Z545,(R (R Z4731 u124 124) u127 127),Z545,Z545⟩,⟨Z1385,(R Z5436 u96 96),Z1385,Z1385⟩,⟨Z2332,Z5996,Z2332,Z2332⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6965,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u71 Z746 71),(R Z5080 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1602 u96 96) u127 127),Z5581,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6188 u85 85),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3500,Z7262,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3732,(R (R Z7663 u85 85) u108 108),(R Z164 u3 3)⟩,⟨Z1032,(R Z5195 u96 96),Z1032,Z1032⟩,⟨Z1879,Z5699,Z1879,Z1879⟩,⟨(R Z2769 u85 85),Z6534,(R Z2769 u85 85),(R Z2769 u85 85)⟩⟩,⟨⟨Z387,(R Z4170 u84 84),Z387,Z387⟩,⟨(R u121 Z1268 121),(R Z5343 u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2131,(R Z5830 u124 124),Z2131,Z2131⟩,⟨(R u121 Z2956 121),Z6831,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z615,(R Z4964 u124 124),Z615,Z615⟩,⟨Z1405,(R Z5480 u127 127),Z1405,Z1405⟩,⟨(R u126 Z2394 126),Z6036,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3324,(R Z6997 u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5100 u84 84) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1704 65),(R Z5599 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u35 Z2619 35),(R Z6248 u85 85),(R u35 Z2619 35),(R u35 Z2619 35)⟩,⟨Z3534,Z7351,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3594,Z7520,(R u1 Z16 1)⟩,⟨Z910,(R (R (R Z5125 u84 84) u96 96) u124 124),Z910,Z910⟩,⟨Z1752,(R (R Z5624 u96 96) u127 127),Z1752,Z1752⟩,⟨(R Z2665 u99 99),Z6370,(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨Z285,Z3787,Z7731,Z285⟩,⟨(R Z1124 u85 85),(R Z5240 u96 96),(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨Z1923,(R Z5749 u127 127),Z1923,Z1923⟩,⟨(R Z2848 u39 39),Z6622,(R Z2848 u39 39),(R Z2848 u39 39)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4432 u96 96),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1328,(R Z5389 u127 127),Z1328,Z1328⟩,⟨(R u35 Z2207 35),(R Z5861 u127 127),(R u35 Z2207 35),(R u35 Z2207 35)⟩,⟨(R u57 Z3033 57),(R Z6889 u85 85),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z657,(R Z5019 u124 124),Z657,Z657⟩,⟨(R Z1498 u85 85),(R Z5517 u96 96),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2449,Z6098,Z2449,Z2449⟩,⟨Z3386,Z7131,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3645,Z7578,(R u65 Z33 65)⟩,⟨Z961,(R Z5152 u84 84),Z961,Z961⟩,⟨(R (R u35 (R Z1788 u3 3) 35) u39 39),(R Z5647 u96 96),(R (R u35 (R Z1788 u3 3) 35) u39 39),(R (R u35 (R Z1788 u3 3) 35) u39 39)⟩,⟨Z2682,Z6414,Z2682,Z2682⟩⟩,⟨⟨(R u71 Z318 71),Z3833,Z7774,(R u71 Z318 71)⟩,⟨(R u71 Z1161 71),Z5280,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z1974 u104 104),Z5783,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u40 Z2884 40),(R Z6719 u85 85),(R u40 Z2884 40),(R u40 Z2884 40)⟩⟩,⟨⟨(R (R Z514 u3 3) u12 12),Z4564,(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨Z1363,Z5423,Z1363,Z1363⟩,⟨Z2259,Z5968,Z2259,Z2259⟩,⟨(R u126 Z3199 126),(R Z6928 u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z716 7),(R Z5064 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1566,Z5560,Z1566,Z1566⟩,⟨(R u121 Z2538 121),Z6138,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3445,(R Z7236 u85 85),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3690,(R Z7619 u108 108),(R u65 Z66 65)⟩,⟨Z981,(R Z5180 u84 84),Z981,Z981⟩,⟨(R u40 Z1831 40),Z5676,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R (R Z2718 u84 84) u124 124),(R (R Z6480 u85 85) u108 108),(R (R Z2718 u84 84) u124 124),(R (R Z2718 u84 84) u124 124)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4050 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1224,Z5313,Z1224,Z1224⟩,⟨(R u57 Z2095 57),(R Z5809 u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2941 57),(R Z6806 u85 85),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R Z4909 u84 84),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨Z1389,(R Z5440 u96 96),Z1389,Z1389⟩,⟨Z2344,Z6008,Z2344,Z2344⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z6974 u85 85),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R Z5084 u84 84),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨Z1611,(R Z5585 u127 127),Z1611,Z1611⟩,⟨Z2589,Z6200,Z2589,Z2589⟩,⟨Z3506,Z7281,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3738,(R (R Z7684 u85 85) u108 108),(R u76 Z185 76)⟩,⟨Z1047,Z5208,Z1047,Z1047⟩,⟨(R Z1895 u39 39),(R Z5703 u124 124),(R Z1895 u39 39),(R Z1895 u39 39)⟩,⟨(R u126 Z2803 126),(R Z6554 u108 108),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4252 u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1276 121),(R Z5347 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5834 u127 127),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2960 121),Z6838,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z623,(R Z4978 u127 127),Z623,Z623⟩,⟨(R Z1418 u12 12),(R Z5493 u127 127),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2407,Z6050,Z2407,Z2407⟩,⟨Z3337,(R Z7005 u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z853 65),(R Z5107 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1723,(R Z5604 u96 96),Z1723,Z1723⟩,⟨(R u35 Z2630 35),Z6260,(R u35 Z2630 35),(R u35 Z2630 35)⟩,⟨Z3550,(R Z7366 u108 108),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3610,(R Z7527 u108 108),(R u65 Z21 65)⟩,⟨(R Z914 u84 84),(R Z5132 u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1756,(R (R Z5631 u96 96) u127 127),Z1756,Z1756⟩,⟨Z2669,(R Z6386 u108 108),Z2669,Z2669⟩⟩,⟨⟨Z289,Z3799,Z7739,Z289⟩,⟨Z1128,(R (R Z5245 u96 96) u124 124),Z1128,Z1128⟩,⟨Z1931,Z5757,Z1931,Z1931⟩,⟨Z2854,Z6668,Z2854,Z2854⟩⟩,⟨⟨Z472,(R (R Z4462 u96 96) u124 124),Z472,Z472⟩,⟨Z1338,(R Z5406 u124 124),Z1338,Z1338⟩,⟨(R (R Z2239 u99 99) u108 108),(R Z5866 u124 124),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨(R u121 Z3060 121),Z6893,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z5028 u127 127),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u126 Z1536 126),Z5524,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2453 u127 127),Z6106,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3413,Z7143,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3661,Z7587,(R u1 Z37 1)⟩,⟨(R Z968 u84 84),(R Z5158 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u40 (R u35 Z1819 35) 40),(R (R Z5651 u96 96) u127 127),(R u40 (R u35 Z1819 35) 40),(R u40 (R u35 Z1819 35) 40)⟩,⟨Z2686,(R Z6436 u108 108),Z2686,Z2686⟩⟩,⟨⟨(R u71 Z322 71),Z3840,(R Z7792 u108 108),(R u71 Z322 71)⟩,⟨(R u71 Z1174 71),(R Z5296 u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2019 71),(R (R Z5788 u124 124) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u40 Z2897 40),Z6739,(R u40 Z2897 40),(R u40 Z2897 40)⟩⟩,⟨⟨(R Z519 u3 3),(R Z4648 u127 127),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1369,Z5427,Z1369,Z1369⟩,⟨Z2308,Z5980,Z2308,Z2308⟩,⟨(R u126 Z3207 126),Z6950,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5071 u84 84) u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1574,(R Z5564 u124 124),Z1574,Z1574⟩,⟨(R u121 Z2547 121),Z6162,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3452,Z7245,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3708,(R Z7634 u85 85),(R u65 Z70 65)⟩,⟨Z985,(R (R Z5185 u84 84) u124 124),Z985,Z985⟩,⟨(R u40 Z1837 40),(R Z5685 u124 124),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6496,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R Z4120 u127 127),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R Z1232 u96 96),Z5321,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u121 Z2115 121),(R Z5813 u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6812,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),Z4928,(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨Z1393,(R Z5453 u127 127),Z1393,Z1393⟩,⟨(R u126 Z2380 126),Z6020,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z6983,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R (R Z5089 u84 84) u96 96),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨(R u35 (R u1 Z1663 1) 35),(R Z5589 u96 96),(R u35 (R u1 Z1663 1) 35),(R u35 (R u1 Z1663 1) 35)⟩,⟨Z2602,(R Z6218 u108 108),Z2602,Z2602⟩,⟨Z3519,Z7290,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3754,Z7695,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1079,(R Z5221 u127 127),Z1079,Z1079⟩,⟨Z1900,(R (R Z5707 u124 124) u127 127),Z1900,Z1900⟩,⟨(R u126 Z2812 126),Z6566,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4312 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1282,(R (R Z5351 u96 96) u127 127),Z1282,Z1282⟩,⟨Z2180,Z5838,Z2180,Z2180⟩,⟨(R u121 Z2964 121),(R Z6844 u108 108),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z632,(R Z4984 u96 96),Z632,Z632⟩,⟨Z1458,(R Z5501 u124 124),Z1458,Z1458⟩,⟨(R Z2422 u39 39),Z6058,(R Z2422 u39 39),(R Z2422 u39 39)⟩,⟨Z3352,Z7036,Z3352,Z3352⟩⟩,⟨⟨Z877,(R (R Z5113 u84 84) u124 124),Z877,Z877⟩,⟨Z1732,(R Z5609 u96 96),Z1732,Z1732⟩,⟨Z2640,(R Z6278 u108 108),Z2640,Z2640⟩,⟨Z3566,Z7491,Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3574,(R Z7503 u85 85),(R u1 Z5 1)⟩,⟨Z888,(R (R Z5118 u84 84) u96 96),Z888,Z888⟩,⟨Z1741,(R (R Z5615 u96 96) u124 124),Z1741,Z1741⟩,⟨Z2652,Z6350,Z2652,Z2652⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3776,Z7704,(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5227,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1911,(R Z5730 u124 124),Z1911,Z1911⟩,⟨Z2825,(R Z6588 u108 108),Z2825,Z2825⟩⟩,⟨⟨(R u65 Z431 65),Z4380,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1312 u58 58),Z5373,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R Z2188 u108 108),(R (R Z5852 u124 124) u127 127),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u57 Z3020 57),(R Z6859 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z644,(R (R Z4990 u96 96) u127 127),Z644,Z644⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5508 u124 124) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2428,Z6072,Z2428,Z2428⟩,⟨Z3372,Z7066,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3620,(R Z7535 u108 108),(R u65 Z26 65)⟩,⟨(R Z938 u3 3),(R Z5138 u84 84),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z1761,(R Z5638 u96 96),Z1761,Z1761⟩,⟨Z2675,Z6400,Z2675,Z2675⟩⟩,⟨⟨Z297,Z3809,Z7757,Z297⟩,⟨(R u7 Z1139 7),(R Z5256 u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1957,Z5768,Z1957,Z1957⟩,⟨Z2864,(R Z6696 u108 108),Z2864,Z2864⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4468 u96 96) u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1346,(R Z5415 u124 124),Z1346,Z1346⟩,⟨Z2245,(R (R Z5872 u124 124) u127 127),Z2245,Z2245⟩,⟨Z3091,Z6900,Z3091,Z3091⟩⟩,⟨⟨Z683,(R Z5049 u124 124),Z683,Z683⟩,⟨Z1553,(R Z5541 u127 127),Z1553,Z1553⟩,⟨(R u80 Z2484 80),(R Z6122 u85 85),(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3424,Z7205,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3671,Z7594,(R u1 Z43 1)⟩,⟨Z974,(R (R Z5164 u84 84) u127 127),Z974,Z974⟩,⟨(R u40 (R u35 Z1824 35) 40),Z5666,(R u40 (R u35 Z1824 35) 40),(R u40 (R u35 Z1824 35) 40)⟩,⟨Z2695,(R Z6452 u85 85),Z2695,Z2695⟩⟩,⟨⟨(R u71 Z328 71),Z3862,(R Z7849 u108 108),(R u71 Z328 71)⟩,⟨Z1195,(R Z5305 u124 124),Z1195,Z1195⟩,⟨(R u40 (R Z2053 u39 39) 40),Z5796,(R u40 (R Z2053 u39 39) 40),(R u40 (R Z2053 u39 39) 40)⟩,⟨(R (R Z2925 u104 104) u128 128),Z6770,(R (R Z2925 u104 104) u128 128),(R (R Z2925 u104 104) u128 128)⟩⟩,⟨⟨(R u76 Z526 76),(R Z4716 u124 124),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1378,(R Z5433 u96 96),Z1378,Z1378⟩,⟨Z2323,Z5990,Z2323,Z2323⟩,⟨(R u64 Z3220 64),Z6961,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5077 u84 84),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1591,Z5578,Z1591,Z1591⟩,⟨Z2563,Z6180,Z2563,Z2563⟩,⟨Z3493,Z7255,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z141,Z3725,(R Z7652 u85 85),Z141⟩,⟨Z990,(R (R Z5191 u84 84) u127 127),Z990,Z990⟩,⟨(R (R (R Z1869 u99 99) u104 104) u108 108),Z5695,(R (R (R Z1869 u99 99) u104 104) u108 108),(R (R (R Z1869 u99 99) u104 104) u108 108)⟩,⟨Z2757,Z6524,Z2757,Z2757⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4150 u84 84),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u57 Z1242 57),(R Z5340 u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2125 121),(R Z5826 u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2953 121),(R Z6819 u85 85),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z602,(R Z4951 u127 127),Z602,Z602⟩,⟨Z1399,(R Z5472 u127 127),Z1399,Z1399⟩,⟨(R u126 Z2390 126),Z6030,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3321,Z6992,Z3321,Z3321⟩⟩,⟨⟨(R u1 Z814 1),(R Z5095 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),(R Z5595 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2611,Z6238,Z2611,Z2611⟩,⟨Z3527,(R Z7334 u85 85),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3589,Z7512,(R u1 Z13 1)⟩,⟨Z907,(R (R Z5122 u84 84) u96 96),Z907,Z907⟩,⟨Z1749,(R Z5620 u96 96),Z1749,Z1749⟩,⟨(R Z2662 u99 99),Z6362,(R Z2662 u99 99),(R Z2662 u99 99)⟩⟩,⟨⟨Z269,Z3783,(R Z7727 u108 108),Z269⟩,⟨Z1116,(R Z5236 u96 96),Z1116,Z1116⟩,⟨Z1920,(R Z5741 u124 124),Z1920,Z1920⟩,⟨Z2834,Z6606,Z2834,Z2834⟩⟩,⟨⟨Z459,(R Z4418 u127 127),Z459,Z459⟩,⟨Z1317,Z5383,Z1317,Z1317⟩,⟨(R u35 Z2198 35),(R Z5858 u124 124),(R u35 Z2198 35),(R u35 Z2198 35)⟩,⟨(R u57 Z3030 57),Z6885,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z650,(R Z5010 u124 124),Z650,Z650⟩,⟨(R Z1495 u85 85),(R Z5513 u96 96),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2434,Z6090,Z2434,Z2434⟩,⟨Z3382,(R Z7116 u85 85),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3641,(R Z7567 u85 85),(R u65 Z30 65)⟩,⟨(R Z943 u3 3),(R Z5148 u84 84),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u35 Z1773 35),(R Z5643 u96 96),(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨Z2679,Z6408,Z2679,Z2679⟩⟩,⟨⟨(R u7 Z305 7),Z3824,Z7767,(R u7 Z305 7)⟩,⟨(R u7 Z1146 7),(R Z5275 u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1971 u104 104),Z5774,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2876 u127 127),Z6712,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z486,(R Z4548 u124 124),Z486,Z486⟩,⟨Z1355,Z5420,Z1355,Z1355⟩,⟨Z2253,Z5962,Z2253,Z2253⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6916,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u80 Z693 80),(R Z5058 u84 84),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1560,(R Z5557 u124 124),Z1560,Z1560⟩,⟨(R u57 Z2512 57),Z6130,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3430,Z7217,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3677,(R Z7601 u108 108),(R u65 Z63 65)⟩,⟨Z978,(R Z5173 u84 84),Z978,Z978⟩,⟨(R u35 Z1828 35),Z5672,(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨(R (R Z2714 u84 84) u124 124),(R Z6464 u85 85),(R (R Z2714 u84 84) u124 124),(R (R Z2714 u84 84) u124 124)⟩⟩,⟨⟨(R u71 Z332 71),Z3868,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1205,(R Z5310 u124 124),Z1205,Z1205⟩,⟨(R u57 Z2086 57),Z5802,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z2930 u104 104) u128 128),(R Z6802 u108 108),(R (R Z2930 u104 104) u128 128),(R (R Z2930 u104 104) u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R (R Z4732 u124 124) u127 127),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨Z1386,(R Z5437 u96 96),Z1386,Z1386⟩,⟨Z2334,Z5998,Z2334,Z2334⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z6967 u108 108),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u71 Z748 71),(R Z5081 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5582 u124 124),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R Z2584 u58 58),Z6192,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3501,Z7263,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u12 12),Z3733,(R (R Z7674 u85 85) u108 108),(R (R Z165 u3 3) u12 12)⟩,⟨Z1038,Z5199,Z1038,Z1038⟩,⟨Z1888,(R Z5700 u124 124),Z1888,Z1888⟩,⟨(R Z2770 u85 85),Z6536,(R Z2770 u85 85),(R Z2770 u85 85)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4184 u84 84) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1270 121),(R Z5344 u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2136,(R Z5831 u127 127),Z2136,Z2136⟩,⟨(R u121 Z2957 121),Z6833,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z618,(R Z4965 u127 127),Z618,Z618⟩,⟨Z1407,(R Z5486 u124 124),Z1407,Z1407⟩,⟨Z2401,Z6040,Z2401,Z2401⟩,⟨Z3326,Z6998,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5101 u84 84) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1706 u99 99),(R Z5601 u96 96),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u35 Z2623 35),Z6252,(R u35 Z2623 35),(R u35 Z2623 35)⟩,⟨Z3545,Z7353,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3595,Z7522,(R u1 Z17 1)⟩,⟨(R Z911 u84 84),(R (R (R Z5126 u84 84) u96 96) u127 127),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1753,(R Z5627 u96 96),Z1753,Z1753⟩,⟨Z2666,Z6372,Z2666,Z2666⟩⟩,⟨⟨Z286,Z3789,Z7732,Z286⟩,⟨(R Z1125 u85 85),(R Z5241 u96 96),(R Z1125 u85 85),(R Z1125 u85 85)⟩,⟨Z1924,(R (R Z5752 u124 124) u127 127),Z1924,Z1924⟩,⟨(R Z2849 u39 39),Z6628,(R Z2849 u39 39),(R Z2849 u39 39)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4440 u96 96),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1331,(R Z5395 u124 124),Z1331,Z1331⟩,⟨(R (R Z2236 u99 99) u108 108),(R (R Z5862 u124 124) u127 127),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨(R u57 Z3034 57),Z6890,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z5020 u127 127),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R Z1499 u85 85),(R Z5518 u96 96),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2450 u127 127),Z6100,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3388,(R Z7133 u108 108),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3647,Z7582,(R u65 Z34 65)⟩,⟨(R Z964 u84 84),(R (R Z5155 u84 84) u124 124),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R u35 (R Z1790 u3 3) 35) u39 39),(R (R Z5648 u96 96) u124 124),(R (R u35 (R Z1790 u3 3) 35) u39 39),(R (R u35 (R Z1790 u3 3) 35) u39 39)⟩,⟨Z2683,Z6416,Z2683,Z2683⟩⟩,⟨⟨(R u71 Z319 71),Z3835,(R Z7783 u108 108),(R u71 Z319 71)⟩,⟨(R u71 Z1163 71),(R Z5284 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1975,(R Z5784 u124 124),Z1975,Z1975⟩,⟨(R u64 (R u40 Z2886 40) 64),Z6723,(R u64 (R u40 Z2886 40) 64),(R u64 (R u40 Z2886 40) 64)⟩⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R Z4588 u127 127),(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨Z1364,Z5424,Z1364,Z1364⟩,⟨(R Z2264 u12 12),Z5974,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u126 Z3204 126),Z6946,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z719 7),(R Z5065 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1568,Z5561,Z1568,Z1568⟩,⟨(R u121 Z2541 121),Z6148,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3446,Z7238,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3691,(R Z7628 u108 108),(R u65 Z67 65)⟩,⟨Z982,(R (R Z5181 u84 84) u124 124),Z982,Z982⟩,⟨Z1833,(R Z5678 u124 124),Z1833,Z1833⟩,⟨Z2719,(R Z6484 u85 85),Z2719,Z2719⟩⟩,⟨⟨(R u7 Z337 7),Z4064,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5314 u96 96),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u57 Z2100 57),(R Z5810 u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2945 57),Z6807,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R (R Z4919 u84 84) u124 124),(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨Z1390,(R (R Z5441 u96 96) u124 124),Z1390,Z1390⟩,⟨Z2345,(R Z6014 u108 108),Z2345,Z2345⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z6976 u85 85),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u80 Z788 80),(R (R Z5086 u84 84) u124 124),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u64 Z1615 64),(R (R Z5586 u124 124) u127 127),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2590,Z6202,Z2590,Z2590⟩,⟨Z3509,Z7282,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3739,Z7688,(R Z190 u84 84)⟩,⟨Z1049,(R Z5209 u96 96),Z1049,Z1049⟩,⟨(R Z1897 u39 39),(R Z5704 u127 127),(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨(R u126 Z2806 126),Z6558,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4264 u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1277 121),(R Z5348 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5835 u124 124),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2961 121),Z6839,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z624,(R Z4979 u96 96),Z624,Z624⟩,⟨(R u76 Z1423 76),(R Z5497 u124 124),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2408,Z6052,Z2408,Z2408⟩,⟨Z3339,(R Z7012 u108 108),Z3339,Z3339⟩⟩,⟨⟨(R Z859 u85 85),(R Z5108 u84 84),(R Z859 u85 85),(R Z859 u85 85)⟩,⟨Z1724,(R (R Z5606 u96 96) u124 124),Z1724,Z1724⟩,⟨(R u35 Z2632 35),Z6262,(R u35 Z2632 35),(R u35 Z2632 35)⟩,⟨Z3551,Z7369,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3611,Z7528,(R u65 Z22 65)⟩,⟨Z915,(R Z5133 u84 84),Z915,Z915⟩,⟨Z1757,(R Z5632 u96 96),Z1757,Z1757⟩,⟨Z2670,Z6390,Z2670,Z2670⟩⟩,⟨⟨Z293,Z3801,Z7742,Z293⟩,⟨Z1129,(R (R Z5246 u96 96) u127 127),Z1129,Z1129⟩,⟨(R u40 Z1937 40),Z5758,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2855,Z6672,Z2855,Z2855⟩⟩,⟨⟨Z476,(R (R Z4463 u96 96) u124 124),Z476,Z476⟩,⟨Z1339,(R Z5407 u127 127),Z1339,Z1339⟩,⟨(R (R Z2240 u99 99) u108 108),(R (R Z5868 u124 124) u127 127),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨(R (R Z3069 u124 124) u127 127),Z6895,(R (R Z3069 u124 124) u127 127),(R (R Z3069 u124 124) u127 127)⟩⟩,⟨⟨(R u80 Z679 80),Z5032,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u126 Z1544 126),(R Z5530 u124 124),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2454,Z6108,Z2454,Z2454⟩,⟨Z3415,(R Z7168 u108 108),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3663,Z7588,(R u1 Z38 1)⟩,⟨Z969,(R Z5159 u84 84),Z969,Z969⟩,⟨(R u35 Z1820 35),(R (R (R Z5652 u96 96) u124 124) u127 127),(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨Z2687,Z6438,Z2687,Z2687⟩⟩,⟨⟨(R u71 Z324 71),Z3854,(R Z7793 u108 108),(R u71 Z324 71)⟩,⟨(R u71 Z1175 71),(R Z5297 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2023 71),Z5791,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2905,Z6750,Z2905,Z2905⟩⟩,⟨⟨(R u76 Z520 76),(R Z4668 u124 124),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1372,(R Z5429 u124 124),Z1372,Z1372⟩,⟨Z2310,(R Z5982 u85 85),Z2310,Z2310⟩,⟨(R u126 Z3208 126),Z6951,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5072 u84 84) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1577,(R Z5565 u127 127),Z1577,Z1577⟩,⟨(R u121 Z2548 121),Z6164,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3454,Z7246,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3710,(R (R Z7639 u85 85) u108 108),(R u65 Z71 65)⟩,⟨Z986,(R (R Z5186 u84 84) u127 127),Z986,Z986⟩,⟨Z1860,(R Z5686 u127 127),Z1860,Z1860⟩,⟨(R (R Z2741 u54 54) u61 61),Z6500,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z4126 u84 84),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5325 u124 124),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u121 Z2117 121),(R Z5814 u124 124),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2949 121),(R Z6814 u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4935 u124 124),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1394,Z5456,Z1394,Z1394⟩,⟨(R u126 Z2382 126),Z6022,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3317,Z6986,Z3317,Z3317⟩⟩,⟨⟨(R u80 Z799 80),(R Z5091 u84 84),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u1 Z1666 1),(R Z5590 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2605,Z6222,Z2605,Z2605⟩,⟨Z3521,Z7292,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3756,Z7696,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,(R Z5222 u96 96),Z1082,Z1082⟩,⟨Z1902,(R Z5715 u124 124),Z1902,Z1902⟩,⟨(R u126 Z2813 126),Z6568,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4319 u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1288,Z5357,Z1288,Z1288⟩,⟨(R Z2183 u108 108),Z5839,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6846,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z635,(R Z4985 u96 96),Z635,Z635⟩,⟨Z1459,(R Z5502 u127 127),Z1459,Z1459⟩,⟨(R Z2423 u39 39),Z6060,(R Z2423 u39 39),(R Z2423 u39 39)⟩,⟨Z3353,Z7039,Z3353,Z3353⟩⟩,⟨⟨Z879,(R (R Z5114 u84 84) u127 127),Z879,Z879⟩,⟨Z1734,(R Z5610 u96 96),Z1734,Z1734⟩,⟨Z2643,(R Z6280 u108 108),Z2643,Z2643⟩,⟨Z3568,Z7492,Z3568,Z3568⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3575,(R Z7504 u85 85),(R u1 Z6 1)⟩,⟨Z895,(R (R Z5119 u84 84) u96 96),Z895,Z895⟩,⟨Z1743,(R (R Z5616 u96 96) u127 127),Z1743,Z1743⟩,⟨Z2657,(R Z6354 u85 85),Z2657,Z2657⟩⟩,⟨⟨Z247,Z3778,(R Z7708 u108 108),Z247⟩,⟨Z1113,(R Z5233 u124 124),Z1113,Z1113⟩,⟨Z1914,(R Z5731 u127 127),Z1914,Z1914⟩,⟨Z2826,Z6592,Z2826,Z2826⟩⟩,⟨⟨Z436,Z4392,Z436,Z436⟩,⟨(R (R Z1313 u30 30) u58 58),Z5375,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2189,Z5854,Z2189,Z2189⟩,⟨(R u57 Z3021 57),(R Z6878 u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z646,Z4996,Z646,Z646⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5509 u96 96),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2429,Z6078,Z2429,Z2429⟩,⟨Z3373,Z7085,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3632,Z7540,(R u65 Z27 65)⟩,⟨(R Z940 u3 3),(R Z5142 u84 84),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1762,(R Z5640 u96 96),Z1762,Z1762⟩,⟨Z2676,(R Z6402 u85 85),Z2676,Z2676⟩⟩,⟨⟨Z298,Z3818,(R Z7763 u108 108),Z298⟩,⟨(R u7 Z1141 7),(R Z5257 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1959,Z5771,Z1959,Z1959⟩,⟨(R Z2872 u127 127),(R Z6700 u108 108),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u76 Z482 76),Z4500,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1347,(R (R Z5417 u124 124) u127 127),Z1347,Z1347⟩,⟨Z2247,Z5956,Z2247,Z2247⟩,⟨(R Z3095 u58 58),Z6906,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z685,(R Z5052 u124 124),Z685,Z685⟩,⟨Z1554,(R Z5549 u124 124),Z1554,Z1554⟩,⟨(R (R (R Z2501 u104 104) u108 108) u128 128),(R Z6124 u85 85),(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z2501 u104 104) u108 108) u128 128)⟩,⟨Z3425,Z7206,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3672,Z7595,(R u1 Z44 1)⟩,⟨Z975,(R Z5169 u84 84),Z975,Z975⟩,⟨(R u40 (R u35 Z1825 35) 40),Z5668,(R u40 (R u35 Z1825 35) 40),(R u40 (R u35 Z1825 35) 40)⟩,⟨Z2698,(R Z6454 u85 85),Z2698,Z2698⟩⟩,⟨⟨(R u71 Z329 71),Z3863,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1197,Z5307,Z1197,Z1197⟩,⟨(R u40 (R Z2054 u39 39) 40),Z5797,(R u40 (R Z2054 u39 39) 40),(R u40 (R Z2054 u39 39) 40)⟩,⟨(R Z2926 u128 128),(R Z6775 u108 108),(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4720 u127 127),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1381,(R Z5434 u96 96),Z1381,Z1381⟩,⟨Z2325,Z5992,Z2325,Z2325⟩,⟨(R u64 Z3221 64),Z6962,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u71 Z742 71),(R Z5078 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1600 u96 96),(R Z5579 u124 124),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2576,Z6182,Z2576,Z2576⟩,⟨Z3495,Z7259,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u12 12),Z3727,(R Z7654 u85 85),(R (R Z162 u3 3) u12 12)⟩,⟨Z992,(R (R (R Z5192 u84 84) u124 124) u127 127),Z992,Z992⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z5696 u124 124),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2766,Z6528,Z2766,Z2766⟩⟩,⟨⟨(R u71 Z366 71),(R Z4154 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1248 57),(R Z5341 u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2126 121),Z5828,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2954 121),Z6829,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z609,Z4952,Z609,Z609⟩,⟨Z1401,Z5473,Z1401,Z1401⟩,⟨(R u126 Z2391 126),Z6032,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3322,Z6993,Z3322,Z3322⟩⟩,⟨⟨(R u1 Z817 1),(R Z5096 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1695 65),(R (R Z5596 u96 96) u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2612,Z6240,Z2612,Z2612⟩,⟨Z3530,(R (R Z7339 u85 85) u108 108),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3591,Z7513,(R u1 Z14 1)⟩,⟨Z908,(R (R Z5123 u84 84) u96 96),Z908,Z908⟩,⟨Z1750,(R Z5622 u96 96),Z1750,Z1750⟩,⟨(R Z2663 u99 99),Z6366,(R Z2663 u99 99),(R Z2663 u99 99)⟩⟩,⟨⟨Z270,Z3784,(R Z7728 u108 108),Z270⟩,⟨Z1119,(R Z5237 u96 96),Z1119,Z1119⟩,⟨Z1921,(R Z5745 u124 124),Z1921,Z1921⟩,⟨Z2836,(R Z6614 u108 108),Z2836,Z2836⟩⟩,⟨⟨(R Z461 u12 12),(R Z4420 u127 127),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1325,Z5385,Z1325,Z1325⟩,⟨(R u35 Z2200 35),(R Z5859 u127 127),(R u35 Z2200 35),(R u35 Z2200 35)⟩,⟨(R u57 Z3031 57),Z6887,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z651,(R Z5011 u127 127),Z651,Z651⟩,⟨Z1496,(R Z5515 u96 96),Z1496,Z1496⟩,⟨Z2440,Z6092,Z2440,Z2440⟩,⟨Z3384,Z7126,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3642,(R Z7568 u85 85),(R u65 Z31 65)⟩,⟨Z954,(R Z5150 u84 84),Z954,Z954⟩,⟨(R u35 Z1779 35),(R (R Z5645 u96 96) u124 124),(R u35 Z1779 35),(R u35 Z1779 35)⟩,⟨Z2680,Z6410,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z314 7),Z3825,Z7768,(R u7 Z314 7)⟩,⟨(R u7 Z1148 7),(R Z5276 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1972 u104 104),(R Z5777 u124 124),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2877 u127 127),Z6713,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z491,Z4554,Z491,Z491⟩,⟨Z1358,Z5421,Z1358,Z1358⟩,⟨Z2254,Z5964,Z2254,Z2254⟩,⟨(R u126 Z3197 126),(R Z6920 u85 85),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z703,(R (R Z5060 u84 84) u96 96),Z703,Z703⟩,⟨Z1564,(R Z5558 u127 127),Z1564,Z1564⟩,⟨(R u57 Z2518 57),Z6134,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3441,Z7221,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3679,(R Z7608 u108 108),(R u65 Z64 65)⟩,⟨Z979,(R (R Z5176 u84 84) u124 124),Z979,Z979⟩,⟨(R u40 Z1829 40),Z5673,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R (R Z2716 u84 84) u124 124),(R Z6472 u85 85),(R (R Z2716 u84 84) u124 124),(R (R Z2716 u84 84) u124 124)⟩⟩,⟨⟨(R u71 Z333 71),Z3875,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1207,(R Z5311 u127 127),Z1207,Z1207⟩,⟨(R u57 Z2089 57),(R Z5805 u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2939 57),Z6803,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4906 u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1387,(R Z5438 u96 96),Z1387,Z1387⟩,⟨Z2336,Z6000,Z2336,Z2336⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z6971 u85 85),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u71 Z749 71),(R Z5082 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5583 u127 127),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6194,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3503,(R Z7268 u108 108),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u12 12),Z3735,(R Z7676 u85 85),(R (R Z166 u3 3) u12 12)⟩,⟨Z1044,(R Z5206 u124 124),Z1044,Z1044⟩,⟨(R Z1893 u39 39),(R Z5701 u127 127),(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R Z2771 u85 85),Z6538,(R Z2771 u85 85),(R Z2771 u85 85)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4204 u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1271 121),(R Z5345 u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2151,Z5832,Z2151,Z2151⟩,⟨(R u121 Z2958 121),(R Z6835 u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z620,(R Z4966 u96 96),Z620,Z620⟩,⟨Z1409,(R Z5487 u127 127),Z1409,Z1409⟩,⟨Z2402,Z6046,Z2402,Z2402⟩,⟨Z3327,Z6999,Z3327,Z3327⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5102 u84 84) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1712,(R Z5602 u96 96),Z1712,Z1712⟩,⟨(R u35 Z2625 35),Z6254,(R u35 Z2625 35),(R u35 Z2625 35)⟩,⟨Z3546,(R Z7358 u108 108),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3608,Z7523,(R (R u1 Z18 1) u3 3)⟩,⟨(R Z912 u84 84),(R Z5127 u84 84),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1754,(R Z5628 u96 96),Z1754,Z1754⟩,⟨Z2667,Z6378,Z2667,Z2667⟩⟩,⟨⟨Z287,Z3792,Z7735,Z287⟩,⟨(R Z1126 u85 85),(R Z5242 u96 96),(R Z1126 u85 85),(R Z1126 u85 85)⟩,⟨(R u40 Z1925 40),Z5754,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R Z2850 u39 39),(R Z6660 u108 108),(R Z2850 u39 39),(R Z2850 u39 39)⟩⟩,⟨⟨(R u76 Z469 76),(R Z4448 u96 96),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1336,(R Z5401 u124 124),Z1336,Z1336⟩,⟨(R (R Z2237 u99 99) u108 108),Z5863,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨(R u121 Z3058 121),Z6891,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z5022,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u126 Z1533 126),(R (R Z5519 u96 96) u124 124),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R Z2451 u127 127),Z6102,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3390,Z7135,Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z35,Z3649,(R Z7584 u108 108),Z35⟩,⟨(R Z966 u84 84),(R (R Z5156 u84 84) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R u35 (R Z1791 u3 3) 35) u39 39),(R (R Z5649 u96 96) u127 127),(R (R u35 (R Z1791 u3 3) 35) u39 39),(R (R u35 (R Z1791 u3 3) 35) u39 39)⟩,⟨Z2684,Z6428,Z2684,Z2684⟩⟩,⟨⟨(R u71 Z320 71),Z3837,Z7785,(R u71 Z320 71)⟩,⟨(R u71 Z1165 71),(R Z5290 u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z1976 u104 104),(R Z5785 u127 127),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u40 Z2888 40),Z6725,(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨(R (R Z517 u3 3) u12 12),Z4596,(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨Z1365,Z5425,Z1365,Z1365⟩,⟨(R Z2267 u12 12),Z5976,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u126 Z3205 126),Z6948,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z720 7),(R Z5067 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1569,Z5562,Z1569,Z1569⟩,⟨(R u121 Z2542 121),(R Z6154 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3449,Z7239,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3696,(R Z7629 u108 108),(R u65 Z68 65)⟩,⟨Z983,(R (R Z5182 u84 84) u127 127),Z983,Z983⟩,⟨(R u40 Z1835 40),(R Z5679 u127 127),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2735,(R Z6488 u85 85),Z2735,Z2735⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z4072 u96 96),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R (R Z1230 u84 84) u96 96),Z5319,(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R u57 Z2102 57),Z5811,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2946 57),Z6808,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z4920 u84 84) u127 127),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1391,(R (R Z5442 u96 96) u127 127),Z1391,Z1391⟩,⟨Z2346,(R Z6016 u108 108),Z2346,Z2346⟩,⟨(R u64 (R u62 Z3277 62) 64),(R (R Z6978 u85 85) u108 108),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R (R Z5087 u84 84) u127 127),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨(R (R Z1627 u16 16) u30 30),(R Z5587 u96 96),(R (R Z1627 u16 16) u30 30),(R (R Z1627 u16 16) u30 30)⟩,⟨Z2596,Z6204,Z2596,Z2596⟩,⟨Z3515,(R Z7288 u108 108),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z194,Z3750,Z7691,Z194⟩,⟨Z1076,Z5216,Z1076,Z1076⟩,⟨Z1898,(R Z5705 u124 124),Z1898,Z1898⟩,⟨(R u126 Z2807 126),Z6560,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4278,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1279 121),(R Z5349 u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5836 u127 127),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2962 121),Z6840,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z625,(R Z4980 u96 96),Z625,Z625⟩,⟨(R (R (R Z1442 u84 84) u96 96) u124 124),(R Z5498 u127 127),(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R (R Z1442 u84 84) u96 96) u124 124)⟩,⟨Z2413,(R Z6054 u85 85),Z2413,Z2413⟩,⟨Z3341,Z7014,Z3341,Z3341⟩⟩,⟨⟨Z864,(R Z5110 u84 84),Z864,Z864⟩,⟨Z1726,(R (R Z5607 u96 96) u127 127),Z1726,Z1726⟩,⟨(R u35 Z2633 35),Z6264,(R u35 Z2633 35),(R u35 Z2633 35)⟩,⟨Z3563,(R Z7393 u108 108),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3613,Z7529,(R u65 Z23 65)⟩,⟨(R Z916 u84 84),(R Z5135 u84 84),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1758,(R Z5634 u96 96),Z1758,Z1758⟩,⟨Z2671,Z6392,Z2671,Z2671⟩⟩,⟨⟨Z294,Z3803,(R Z7744 u108 108),Z294⟩,⟨(R u7 Z1132 7),Z5248,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5759 u124 124),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2857,(R Z6690 u108 108),Z2857,Z2857⟩⟩,⟨⟨(R u76 Z478 76),(R (R Z4464 u96 96) u124 124),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1340,(R Z5410 u124 124),Z1340,Z1340⟩,⟨(R Z2241 u99 99),(R Z5869 u124 124),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u64 Z3088 64),(R Z6897 u108 108),(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R u80 Z680 80),(R Z5034 u124 124),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u126 Z1545 126),(R Z5531 u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u40 Z2459 40),Z6114,(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3417,Z7186,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3665,Z7589,(R u1 Z39 1)⟩,⟨Z971,(R Z5160 u84 84),Z971,Z971⟩,⟨(R u35 Z1821 35),(R Z5661 u124 124),(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨Z2689,Z6440,Z2689,Z2689⟩⟩,⟨⟨(R u71 Z325 71),Z3858,Z7796,(R u71 Z325 71)⟩,⟨(R Z1177 u85 85),(R Z5301 u124 124),(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨(R (R Z2024 u99 99) u104 104),Z5792,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨Z2908,Z6751,Z2908,Z2908⟩⟩,⟨⟨(R u76 Z522 76),(R Z4672 u127 127),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1373,(R Z5430 u127 127),Z1373,Z1373⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5984 u85 85),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u126 Z3209 126),(R Z6955 u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5073 u84 84),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1578,(R Z5575 u124 124),Z1578,Z1578⟩,⟨(R u121 Z2550 121),Z6168,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3456,Z7247,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3712,(R Z7641 u85 85),(R u71 (R u65 Z115 65) 71)⟩,⟨Z987,(R (R Z5188 u84 84) u124 124),Z987,Z987⟩,⟨(R (R (R Z1865 u99 99) u104 104) u108 108),(R Z5691 u124 124),(R (R (R Z1865 u99 99) u104 104) u108 108),(R (R (R Z1865 u99 99) u104 104) u108 108)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6512,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4128 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z5326 u127 127),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R u121 Z2119 121),(R Z5815 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2950 121),Z6816,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R Z4936 u127 127),(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨Z1395,(R Z5462 u124 124),Z1395,Z1395⟩,⟨(R u126 Z2384 126),Z6024,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3318,(R Z6988 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R Z5092 u84 84),(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨(R u35 (R u1 Z1672 1) 35),(R Z5591 u96 96),(R u35 (R u1 Z1672 1) 35),(R u35 (R u1 Z1672 1) 35)⟩,⟨Z2607,Z6224,Z2607,Z2607⟩,⟨Z3522,Z7310,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3757,(R Z7701 u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,Z5223,Z1088,Z1088⟩,⟨Z1903,(R Z5716 u127 127),Z1903,Z1903⟩,⟨(R u126 Z2815 126),Z6572,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4320 u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1302,(R Z5361 u124 124),Z1302,Z1302⟩,⟨(R Z2185 u108 108),(R Z5841 u124 124),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6847,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z637,(R Z4986 u96 96),Z637,Z637⟩,⟨Z1461,(R Z5504 u124 124),Z1461,Z1461⟩,⟨(R Z2425 u39 39),Z6066,(R Z2425 u39 39),(R Z2425 u39 39)⟩,⟨Z3355,Z7051,Z3355,Z3355⟩⟩,⟨⟨Z882,(R (R Z5115 u84 84) u96 96),Z882,Z882⟩,⟨Z1735,(R Z5611 u96 96),Z1735,Z1735⟩,⟨Z2644,Z6284,Z2644,Z2644⟩,⟨Z3569,(R Z7497 u108 108),Z3569,Z3569⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3579,(R (R Z7508 u85 85) u108 108),(R u1 Z7 1)⟩,⟨Z897,(R (R Z5120 u84 84) u96 96),Z897,Z897⟩,⟨Z1744,(R Z5617 u96 96),Z1744,Z1744⟩,⟨(R Z2660 u99 99),(R Z6356 u85 85),(R Z2660 u99 99),(R Z2660 u99 99)⟩⟩,⟨⟨Z267,Z3780,Z7721,Z267⟩,⟨Z1114,(R Z5234 u127 127),Z1114,Z1114⟩,⟨Z1918,(R Z5736 u124 124),Z1918,Z1918⟩,⟨Z2827,Z6596,Z2827,Z2827⟩⟩,⟨⟨Z440,Z4408,Z440,Z440⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5380 u124 124),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u35 Z2194 35),(R Z5855 u124 124),(R u35 Z2194 35),(R u35 Z2194 35)⟩,⟨(R u57 Z3022 57),(R Z6879 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z647,Z4998,Z647,Z647⟩,⟨Z1476,(R Z5511 u96 96),Z1476,Z1476⟩,⟨Z2431,Z6080,Z2431,Z2431⟩,⟨Z3375,(R Z7091 u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3633,(R Z7542 u108 108),(R u65 Z28 65)⟩,⟨(R Z941 u3 3),(R (R Z5146 u84 84) u124 124),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨Z1763,(R (R Z5641 u96 96) u124 124),Z1763,Z1763⟩,⟨Z2677,(R Z6404 u85 85),Z2677,Z2677⟩⟩,⟨⟨(R u7 Z302 7),Z3821,(R Z7764 u108 108),(R u7 Z302 7)⟩,⟨(R u7 Z1143 7),(R Z5266 u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1960,(R Z5772 u124 124),Z1960,Z1960⟩,⟨(R Z2873 u127 127),Z6704,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z483,(R Z4508 u124 124),Z483,Z483⟩,⟨Z1349,(R Z5418 u96 96),Z1349,Z1349⟩,⟨Z2248,Z5958,Z2248,Z2248⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6909,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u80 Z689 80),(R Z5054 u124 124),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1556,(R Z5550 u127 127),Z1556,Z1556⟩,⟨Z2507,Z6126,Z2507,Z2507⟩,⟨Z3427,Z7209,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3674,Z7596,(R u1 Z45 1)⟩,⟨Z976,(R (R Z5170 u84 84) u124 124),Z976,Z976⟩,⟨(R u35 Z1826 35),(R Z5670 u124 124),(R u35 Z1826 35),(R u35 Z1826 35)⟩,⟨Z2704,(R Z6456 u85 85),Z2704,Z2704⟩⟩,⟨⟨(R u71 Z330 71),Z3864,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1200,(R Z5308 u124 124),Z1200,Z1200⟩,⟨(R u40 (R Z2055 u39 39) 40),Z5799,(R u40 (R Z2055 u39 39) 40),(R u40 (R Z2055 u39 39) 40)⟩,⟨(R (R Z2928 u104 104) u128 128),Z6793,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨Z535,(R (R Z4730 u124 124) u127 127),Z535,Z535⟩,⟨Z1384,(R Z5435 u96 96),Z1384,Z1384⟩,⟨Z2330,Z5994,Z2330,Z2330⟩,⟨Z3231,Z6963,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z745 71),(R Z5079 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5580 u127 127),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6184,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3498,(R Z7261 u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),Z3729,(R (R Z7656 u85 85) u108 108),(R (R Z163 u3 3) u12 12)⟩,⟨Z996,Z5193,Z996,Z996⟩,⟨Z1871,Z5698,Z1871,Z1871⟩,⟨(R Z2767 u85 85),Z6532,(R Z2767 u85 85),(R Z2767 u85 85)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4168 u84 84),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u121 Z1265 121),(R Z5342 u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2128 121),Z5829,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2955 121),Z6830,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z612,(R Z4953 u96 96),Z612,Z612⟩,⟨Z1403,(R Z5479 u124 124),Z1403,Z1403⟩,⟨(R u126 Z2393 126),Z6034,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3323,Z6995,Z3323,Z3323⟩⟩,⟨⟨(R u1 Z823 1),(R Z5099 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1703 65),(R (R Z5597 u96 96) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,Z6244,Z2613,Z2613⟩,⟨Z3531,(R Z7349 u108 108),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3593,(R Z7518 u108 108),(R u1 Z15 1)⟩,⟨Z909,(R (R Z5124 u84 84) u96 96),Z909,Z909⟩,⟨Z1751,(R (R Z5623 u96 96) u124 124),Z1751,Z1751⟩,⟨(R Z2664 u99 99),Z6368,(R Z2664 u99 99),(R Z2664 u99 99)⟩⟩,⟨⟨Z271,Z3786,(R Z7729 u108 108),Z271⟩,⟨(R Z1123 u85 85),(R Z5238 u96 96),(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨Z1922,(R Z5748 u124 124),Z1922,Z1922⟩,⟨(R Z2846 u39 39),Z6620,(R Z2846 u39 39),(R Z2846 u39 39)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4428 u96 96),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1326,(R Z5388 u124 124),Z1326,Z1326⟩,⟨(R u35 Z2206 35),(R Z5860 u124 124),(R u35 Z2206 35),(R u35 Z2206 35)⟩,⟨(R u57 Z3032 57),Z6888,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z652,Z5014,Z652,Z652⟩,⟨(R Z1497 u85 85),(R Z5516 u96 96),(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨(R Z2448 u127 127),Z6094,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3385,Z7128,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3644,(R Z7569 u85 85),(R u65 Z32 65)⟩,⟨Z958,(R Z5151 u84 84),Z958,Z958⟩,⟨(R (R u35 (R Z1787 u3 3) 35) u39 39),(R (R Z5646 u96 96) u127 127),(R (R u35 (R Z1787 u3 3) 35) u39 39),(R (R u35 (R Z1787 u3 3) 35) u39 39)⟩,⟨Z2681,Z6412,Z2681,Z2681⟩⟩,⟨⟨(R (R u7 (R Z317 u3 3) 7) u39 39),Z3830,(R Z7772 u108 108),(R (R u7 (R Z317 u3 3) 7) u39 39)⟩,⟨(R u7 Z1149 7),Z5277,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z1973 u104 104),(R Z5781 u124 124),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2878,Z6717,Z2878,Z2878⟩⟩,⟨⟨Z493,Z4556,Z493,Z493⟩,⟨Z1359,Z5422,Z1359,Z1359⟩,⟨Z2256,Z5966,Z2256,Z2256⟩,⟨(R u126 Z3198 126),Z6923,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z705,(R Z5063 u84 84),Z705,Z705⟩,⟨Z1565,Z5559,Z1565,Z1565⟩,⟨(R u121 Z2535 121),Z6136,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3443,(R Z7223 u108 108),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3689,Z7610,(R u65 Z65 65)⟩,⟨Z980,(R Z5178 u84 84),Z980,Z980⟩,⟨(R u40 Z1830 40),Z5674,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R (R Z2717 u84 84) u124 124),(R (R Z6478 u85 85) u108 108),(R (R Z2717 u84 84) u124 124),(R (R Z2717 u84 84) u124 124)⟩⟩,⟨⟨Z334,Z3881,Z334,Z334⟩,⟨Z1212,(R (R Z5312 u124 124) u127 127),Z1212,Z1212⟩,⟨(R u57 Z2093 57),(R Z5806 u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2940 57),Z6804,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4908 u84 84) u96 96),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1388,(R Z5439 u96 96),Z1388,Z1388⟩,⟨Z2342,Z6006,Z2342,Z2342⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z6973 u85 85),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u71 Z751 71),(R Z5083 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1605 u127 127),(R Z5584 u124 124),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6196,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3505,(R Z7279 u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3737,(R (R Z7683 u85 85) u108 108),(R u76 Z182 76)⟩,⟨Z1046,(R Z5207 u127 127),Z1046,Z1046⟩,⟨(R Z1894 u39 39),Z5702,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u126 Z2800 126),Z6548,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4248 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1274 121),(R Z5346 u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5833 u124 124),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2959 121),Z6837,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z621,(R Z4977 u124 124),Z621,Z621⟩,⟨Z1412,(R Z5492 u124 124),Z1412,Z1412⟩,⟨Z2404,Z6048,Z2404,Z2404⟩,⟨Z3328,Z7001,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z851 65),(R Z5105 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1720,(R Z5603 u96 96),Z1720,Z1720⟩,⟨(R u35 Z2629 35),Z6256,(R u35 Z2629 35),(R u35 Z2629 35)⟩,⟨Z3547,Z7364,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3609,Z7525,(R u65 Z20 65)⟩,⟨(R Z913 u84 84),(R Z5128 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1755,(R (R Z5630 u96 96) u124 124),Z1755,Z1755⟩,⟨Z2668,Z6380,Z2668,Z2668⟩⟩,⟨⟨Z288,Z3795,(R Z7737 u108 108),Z288⟩,⟨(R Z1127 u85 85),(R Z5243 u96 96),(R Z1127 u85 85),(R Z1127 u85 85)⟩,⟨(R u40 Z1928 40),Z5755,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2852,Z6664,Z2852,Z2852⟩⟩,⟨⟨(R u76 Z470 76),(R Z4456 u96 96),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1337,(R Z5402 u127 127),Z1337,Z1337⟩,⟨(R Z2238 u108 108),(R Z5864 u124 124),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u121 Z3059 121),Z6892,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5027 u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 Z1535 126),(R (R Z5520 u96 96) u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2452 u127 127),Z6104,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3412,(R Z7141 u108 108),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3651,Z7586,(R u1 Z36 1)⟩,⟨(R Z967 u84 84),(R Z5157 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1818,(R (R Z5650 u96 96) u124 124),Z1818,Z1818⟩,⟨Z2685,(R Z6434 u108 108),Z2685,Z2685⟩⟩,⟨⟨(R u71 Z321 71),Z3839,(R Z7791 u108 108),(R u71 Z321 71)⟩,⟨(R u71 Z1172 71),(R Z5291 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2018 71),(R Z5786 u124 124),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u64 (R u40 Z2895 40) 64),(R Z6727 u108 108),(R u64 (R u40 Z2895 40) 64),(R u64 (R u40 Z2895 40) 64)⟩⟩,⟨⟨(R (R Z518 u3 3) u12 12),Z4640,(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨Z1367,Z5426,Z1367,Z1367⟩,⟨Z2295,Z5978,Z2295,Z2295⟩,⟨(R u126 Z3206 126),Z6949,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z722 7),(R Z5069 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1571,Z5563,Z1571,Z1571⟩,⟨(R u121 Z2544 121),Z6160,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3451,(R Z7244 u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3707,(R Z7633 u85 85),(R u65 Z69 65)⟩,⟨Z984,(R Z5184 u84 84),Z984,Z984⟩,⟨(R u40 Z1836 40),Z5680,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2738,(R Z6492 u85 85),Z2738,Z2738⟩⟩,⟨⟨(R u7 Z340 7),Z4086,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1231 u84 84),Z5320,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u121 Z2112 121),(R Z5812 u124 124),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2947 57),Z6810,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),Z4925,(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨Z1392,(R Z5452 u124 124),Z1392,Z1392⟩,⟨(R u126 Z2377 126),Z6018,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u64 (R u62 Z3279 62) 64),(R Z6980 u85 85),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R Z5088 u84 84),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨Z1659,(R Z5588 u96 96),Z1659,Z1659⟩,⟨Z2599,Z6212,Z2599,Z2599⟩,⟨Z3517,(R Z7289 u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3752,(R Z7693 u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,(R Z5220 u124 124),Z1077,Z1077⟩,⟨Z1899,(R Z5706 u127 127),Z1899,Z1899⟩,⟨(R u126 Z2809 126),Z6562,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4308 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1280 121),(R (R Z5350 u96 96) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2171,(R (R Z5837 u124 124) u127 127),Z2171,Z2171⟩,⟨(R u121 Z2963 121),Z6842,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z629,(R Z4982 u96 96),Z629,Z629⟩,⟨Z1447,Z5499,Z1447,Z1447⟩,⟨Z2417,(R Z6056 u85 85),Z2417,Z2417⟩,⟨Z3351,Z7025,Z3351,Z3351⟩⟩,⟨⟨Z875,(R Z5111 u84 84),Z875,Z875⟩,⟨Z1729,(R Z5608 u96 96),Z1729,Z1729⟩,⟨Z2635,Z6272,Z2635,Z2635⟩,⟨Z3564,Z7490,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3615,Z7530,(R u65 Z24 65)⟩,⟨Z917,(R (R Z5136 u84 84) u124 124),Z917,Z917⟩,⟨Z1759,(R (R Z5636 u96 96) u124 124),Z1759,Z1759⟩,⟨Z2673,Z6394,Z2673,Z2673⟩⟩,⟨⟨Z295,Z3805,Z7745,Z295⟩,⟨(R u7 Z1135 7),Z5249,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1955,(R Z5760 u127 127),Z1955,Z1955⟩,⟨Z2858,(R Z6692 u108 108),Z2858,Z2858⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4466 u96 96) u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1341,(R Z5413 u124 124),Z1341,Z1341⟩,⟨Z2243,(R Z5870 u127 127),Z2243,Z2243⟩,⟨(R u64 Z3089 64),Z6898,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R u80 Z681 80),(R Z5041 u127 127),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R u126 Z1546 126),Z5534,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u64 (R u40 Z2462 40) 64),Z6118,(R u64 (R u40 Z2462 40) 64),(R u64 (R u40 Z2462 40) 64)⟩,⟨Z3420,Z7202,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3666,Z7591,(R u1 Z40 1)⟩,⟨Z972,(R Z5162 u84 84),Z972,Z972⟩,⟨(R u35 Z1822 35),Z5663,(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨Z2691,Z6448,Z2691,Z2691⟩⟩,⟨⟨(R u71 Z326 71),Z3859,(R Z7838 u108 108),(R u71 Z326 71)⟩,⟨Z1182,(R Z5302 u127 127),Z1182,Z1182⟩,⟨(R u40 (R Z2051 u39 39) 40),(R Z5794 u124 124),(R u40 (R Z2051 u39 39) 40),(R u40 (R Z2051 u39 39) 40)⟩,⟨Z2911,Z6753,Z2911,Z2911⟩⟩,⟨⟨(R u76 Z523 76),(R Z4688 u124 124),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1375,(R Z5431 u96 96),Z1375,Z1375⟩,⟨(R (R Z2318 u46 46) u61 61),Z5986,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R (R u126 Z3210 126) u128 128),Z6957,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z5075 u84 84) u96 96),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1579,(R Z5576 u127 127),Z1579,Z1579⟩,⟨(R u121 Z2551 121),Z6172,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3458,Z7251,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3713,(R Z7642 u85 85),(R u71 (R u65 Z125 65) 71)⟩,⟨Z988,(R (R Z5189 u84 84) u127 127),Z988,Z988⟩,⟨(R (R (R Z1866 u99 99) u104 104) u108 108),(R Z5692 u127 127),(R (R (R Z1866 u99 99) u104 104) u108 108),(R (R (R Z1866 u99 99) u104 104) u108 108)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6518 u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4132 u84 84),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1235,(R Z5327 u96 96),Z1235,Z1235⟩,⟨(R u121 Z2121 121),(R (R Z5816 u124 124) u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2951 121),Z6817,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R Z4939 u96 96),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨Z1396,(R Z5463 u127 127),Z1396,Z1396⟩,⟨(R u126 Z2386 126),Z6026,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3319,Z6990,Z3319,Z3319⟩⟩,⟨⟨(R (R u80 Z808 80) u96 96),(R Z5093 u84 84),(R (R u80 Z808 80) u96 96),(R (R u80 Z808 80) u96 96)⟩,⟨(R u35 (R u1 Z1674 1) 35),(R Z5592 u96 96),(R u35 (R u1 Z1674 1) 35),(R u35 (R u1 Z1674 1) 35)⟩,⟨Z2608,Z6228,Z2608,Z2608⟩,⟨Z3524,Z7322,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3763,Z7702,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5224,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1905,(R Z5723 u124 124),Z1905,Z1905⟩,⟨(R u126 Z2816 126),Z6580,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4368 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5371 u124 124),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R Z2186 u108 108),(R Z5842 u127 127),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6852 u108 108),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z638,(R Z4987 u96 96),Z638,Z638⟩,⟨Z1464,(R Z5505 u127 127),Z1464,Z1464⟩,⟨(R Z2426 u39 39),Z6068,(R Z2426 u39 39),(R Z2426 u39 39)⟩,⟨Z3357,Z7059,Z3357,Z3357⟩⟩,⟨⟨Z885,(R (R Z5116 u84 84) u96 96),Z885,Z885⟩,⟨Z1739,(R Z5612 u96 96),Z1739,Z1739⟩,⟨Z2646,Z6288,Z2646,Z2646⟩,⟨Z3570,Z7499,Z3570,Z3570⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38780 ok38780)
