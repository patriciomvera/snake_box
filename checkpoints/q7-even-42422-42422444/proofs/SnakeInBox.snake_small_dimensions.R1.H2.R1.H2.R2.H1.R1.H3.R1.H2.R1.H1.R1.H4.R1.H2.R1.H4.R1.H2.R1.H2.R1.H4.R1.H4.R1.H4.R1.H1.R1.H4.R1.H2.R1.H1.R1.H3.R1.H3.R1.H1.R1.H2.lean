import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s22821 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7896161321232462676012) (lf 57349) (lf 57349)) (node (lf 1324114368157466630) (lf 1103512763877933126) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 99740291179273090748661770) (lf 131407411994831)) (node (node (lf 112710479093893) (lf 1117009263874179136) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819243183) (lf 720652913172807692) (lf 12819243183) (lf 12819243183)) (lf 114912724066449) (lf 2023663)) (node (node (lf 5838921751) (lf 9150621005030519259220) (lf 5838921751) (lf 5838921751)) (node (lf 1414164371814629402) (lf 909823888732012592) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 8120901705) (lf 3391797)) (node (node (lf 4228128799) (lf 1103490770289606676) (lf 4228128799) (lf 4228128799)) (lf 125908377215173) (lf 1892455) (lf 3309935))) (node (node (node (lf 1597603) (lf 9150539922645040398388) (lf 1597603) (lf 1597603)) (node (lf 1450151) (lf 7674512142180183867400) (lf 1450151) (lf 1450151)) (lf 1495239061920104516) (lf 974931)) (node (node (lf 1695879) (lf 126451354222656) (lf 1695879) (lf 1695879)) (node (lf 1466419) (lf 720657310145576980) (lf 1466419) (lf 1466419)) (lf 14430134467) (lf 3514795)) (node (node (lf 5972959253) (lf 9150593986731289870426) (lf 5972959253) (lf 5972959253)) (node (lf 851282596235411612) (lf 114356189331536) (lf 851282596235411612) (lf 851282596235411612)) (lf 15101304989) (lf 3277119)) (node (node (lf 4362346525) (lf 1103472079396962336) (lf 4362346525) (lf 4362346525)) (lf 98530627489893313900199942) (lf 1108012517094375590) (lf 3416479))) (node (node (node (lf 13221601413) (lf 100063074844726) (lf 13221601413) (lf 13221601413)) (node (lf 102815948431523) (lf 792708308187611144) (lf 102815948431523) (lf 102815948431523)) (lf 8707854109071898132620) (lf 1108019663920054450)) (node (node (lf 10134659219) (lf 1026930673720262728) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 7453232285785140805654) (lf 1482805) (lf 1482805)) (lf 1098999269653364884) (lf 3293455)) (node (node (lf 102815008792731) (lf 1103466580228128776) (lf 102815008792731) (lf 102815008792731)) (lf 4362592289) (lf 53332287299617) (lf 3375445)) (node (node (lf 11476967587) (lf 134701180977188) (lf 11476967587) (lf 11476967587)) (lf 57729259987013) (lf 1925227) (lf 9150359765465805717532))) (node (node (node (lf 13490069641) (lf 9150485882748046737466) (lf 13490069641) (lf 13490069641)) (node (lf 26941055082509) (lf 6124985642184786214924) (lf 26941055082509) (lf 26941055082509)) (lf 16040714443) (lf 2023607)) (node (node (lf 29139004465157) (lf 9150639015030982262860) (lf 29139004465157) (lf 29139004465157)) (node (lf 11437512784544503578662) (lf 7674638256163890004000) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 5973401685) (lf 3227943)) (node (node (lf 1279039888305586188) (lf 1103473177566429196) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 1613893) (lf 15772442819) (lf 3375461)) (node (node (lf 15369281699) (lf 1103496269726875696) (lf 15369281699) (lf 15369281699)) (lf 57729796874249) (lf 15906726117) (lf 1008892085954936860)))) (node (node (node (node (lf 548875) (lf 9150593961442522431532) (lf 548875) (lf 548875)) (node (lf 12282290339) (lf 134704133767248) (lf 12282290339) (lf 12282290339)) (lf 129207314800843) (lf 16040911055)) (node (node (lf 918820095555379332) (lf 117655261069376) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16040452267) (lf 7305766414088694906892) (lf 16040452267) (lf 16040452267)) (lf 941365585509941392) (lf 16510730430)) (node (node (lf 819742003734659206) (lf 9150566962934502342742) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015911211163) (lf 891817186803892286) (lf 105015911211163) (lf 105015911211163)) (lf 190221619183642) (lf 3522869)) (node (node (lf 10805829787) (lf 134700107366420) (lf 10805829787) (lf 10805829787)) (lf 117111747289221) (lf 61029808136231) (lf 3391859))) (node (node (node (lf 1409359877) (lf 8486529193584326639668) (lf 1409359877) (lf 1409359877)) (node (lf 1351817) (lf 6493929528659879837704) (lf 1351817) (lf 1351817)) (lf 114912724082885) (lf 679987)) (node (node (lf 927837191354318982) (lf 136347495825472) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3959873587) (lf 7674611227969055965204) (lf 3959873587) (lf 3959873587)) (lf 8043744303020015894674) (lf 3227913)) (node (node (lf 1261056275651919880) (lf 9150612004428334268512) (lf 1261056275651919880) (lf 1261056275651919880)) (lf 35738356211743) (lf 1843419) (lf 3162439)) (node (node (lf 10625756967207516225564) (lf 1103492970118201376) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 98531217821735768159698950) (lf 66527500755045) (lf 7516717067))) (node (node (node (lf 7231862348606289805445) (lf 8486466144289054965814) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 129204361715875) (lf 882780300735184904) (lf 129204361715875) (lf 129204361715875)) (lf 5436465227) (lf 2007221)) (node (node (lf 10403111059) (lf 9150620998433449492552) (lf 10403111059) (lf 10403111059)) (node (lf 169328347742228) (lf 792716003695263766) (lf 169328347742228) (lf 169328347742228)) (lf 48934106488855) (lf 3277083)) (node (node (lf 120409073868947) (lf 1103475376321282056) (lf 120409073868947) (lf 120409073868947)) (lf 5033730115) (lf 1859683) (lf 3490133)) (node (node (lf 12013887651) (lf 1103489671985922086) (lf 12013887651) (lf 12013887651)) (lf 44535120453641) (lf 1630363545428901930) (lf 819740901605031964))) (node (node (node (lf 352267) (lf 9150611983537613340730) (lf 352267) (lf 352267)) (node (lf 103915460059301) (lf 7231790286609372577804) (lf 103915460059301) (lf 103915460059301)) (lf 1712209) (lf 2039929)) (node (node (lf 117110136283283) (lf 8486466160781729382484) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819292327) (lf 891800694129475616) (lf 12819292327) (lf 12819292327)) (lf 66526426882121) (lf 3195179)) (node (node (lf 88521223348365) (lf 1103492968776024076) (lf 88521223348365) (lf 88521223348365)) (lf 55531042054213) (lf 57731139264581) (lf 3506533)) (node (node (lf 12148121765) (lf 1103496270666399806) (lf 12148121765) (lf 12148121765)) (lf 114912455614601) (lf 15906676909) (lf 1035913683719208988)))) (node (node (node (node (lf 1204357) (lf 1116987273641852972) (lf 1204357) (lf 1204357)) (node (lf 15503646887) (lf 134706147213400) (lf 15503646887) (lf 15503646887)) (lf 1053962173398221003) (lf 62129856913489)) (node (node (lf 647199) (lf 119854284357696) (lf 647199) (lf 647199)) (node (lf 1450033) (lf 5903633724897170210836) (lf 1450033) (lf 1450033)) (lf 1728595) (lf 925793)) (node (node (lf 7896026205551422750854) (lf 8486529212276024311894) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 846779546229620890) (lf 909834882774548548) (lf 846779546229620890) (lf 846779546229620890)) (lf 14698569931) (lf 3522871)) (node (node (lf 10671579287) (lf 1103473178237517846) (lf 10671579287) (lf 10671579287)) (lf 7822338331541218279556) (lf 127008828350631) (lf 3539315))) (node (node (node (lf 4630618117) (lf 9150620987438333214772) (lf 4630618117) (lf 4630618117)) (node (lf 32438613270563) (lf 675614716802023432) (lf 32438613270563) (lf 32438613270563)) (lf 121510062301381) (lf 2007251)) (node (node (lf 14026940557) (lf 8265096218100487585864) (lf 14026940557) (lf 14026940557)) (node (lf 12148170915) (lf 891794095985967124) (lf 12148170915) (lf 12148170915)) (lf 1531272257522515988) (lf 3195149)) (node (node (lf 50029725442067) (lf 9150621013826612281444) (lf 50029725442067) (lf 50029725442067)) (lf 12819325111) (lf 15101255839) (lf 3342663)) (node (node (lf 123156108132508) (lf 1103473179177041956) (lf 123156108132508) (lf 123156108132508)) (lf 7896134315035445444742) (lf 66527500755017) (lf 1117002667811340360))) (node (node (node (lf 581639) (lf 8486529194683838267446) (lf 581639) (lf 581639)) (node (lf 1053937981860438178) (lf 936823495189987336) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 7449731147) (lf 8121147447)) (node (node (lf 14161240211) (lf 9150548943038434689100) (lf 14161240211) (lf 14161240211)) (node (lf 12685058197) (lf 891795196571336726) (lf 12685058197) (lf 12685058197)) (lf 12618104419557713690646) (lf 3490077)) (node (node (lf 981886983818403986) (lf 1103490769484300296) (lf 981886983818403986) (lf 981886983818403986)) (lf 14161584323) (lf 7181492323) (lf 3424599)) (node (node (lf 29140078338083) (lf 134701315325990) (lf 29140078338083) (lf 29140078338083)) (lf 48933703852101) (lf 131407411962027) (lf 85769423683612))) (node (node (node (lf 9887652997285959254020) (lf 109958679560256) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 6936768500368374268044) (lf 666609716570521612) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 12396644407632502292552) (lf 16712122612)) (node (node (lf 117110136283269) (lf 8412724220483030745172) (lf 117110136283269) (lf 117110136283269)) (node (lf 1499317) (lf 882795692824231972) (lf 1499317) (lf 1499317)) (lf 66526963769429) (lf 3457325)) (node (node (lf 6936696433977169445004) (lf 1103512759985618956) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 97926681079912863791333380) (lf 1603336999258325028) (lf 3309929)) (node (node (lf 15369412773) (lf 1103496271069052996) (lf 15369412773) (lf 15369412773)) (lf 936859236700815496) (lf 62129856929895) (lf 9150395803058917769260)))) (node (node (node (node (lf 1335431) (lf 1116991671687970868) (lf 1335431) (lf 1335431)) (node (lf 8486322024707295297670) (lf 5534689829625983565832) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 44535388921925) (lf 62129856716849)) (node (node (lf 1433745) (lf 1117015860944044096) (lf 1433745) (lf 1433745)) (node (lf 167133284139057) (lf 7674521155976508391444) (lf 167133284139057) (lf 167133284139057)) (lf 14430150867) (lf 3195139)) (node (node (lf 2214780937) (lf 9150621006130030886998) (lf 2214780937) (lf 2214780937)) (node (lf 12685107357) (lf 936857580050448454) (lf 12685107357) (lf 12685107357)) (lf 15101305051) (lf 3473723)) (node (node (lf 1302679) (lf 134700241453078) (lf 1302679) (lf 1302679)) (lf 8412670172896167501956) (lf 135805189808295) (lf 3449251))) (node (node (node (lf 10000343173) (lf 9150422830154240180278) (lf 10000343173) (lf 10000343173)) (node (lf 10994736881380117200906) (lf 720650714149552136) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 130305886822541) (lf 2023603)) (node (node (lf 14027071633) (lf 963880278936961096) (lf 14027071633) (lf 14027071633)) (node (lf 12282388627) (lf 6493974572352735019030) (lf 12282388627) (lf 12282388627)) (lf 121510330785941) (lf 3162383)) (node (node (lf 85232590831888008332066826) (lf 1117021358502314090) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 12819292319) (lf 1794207) (lf 3211601)) (node (node (lf 2617548835) (lf 1103489671851704356) (lf 2617548835) (lf 2617548835)) (lf 8486466157489704943750) (lf 66528037642313) (lf 1117015861950873696))) (node (node (node (lf 1630343) (lf 9150639002936354357302) (lf 1630343) (lf 1630343)) (node (lf 1417261) (lf 5534689831825006821388) (lf 1417261) (lf 1417261)) (lf 1712335) (lf 2040055)) (node (node (lf 3557007381) (lf 1026932872743518284) (lf 3557007381) (lf 3557007381)) (node (lf 34638307680295) (lf 1071939182068957206) (lf 34638307680295) (lf 34638307680295)) (lf 1108003719927611542) (lf 3227941)) (node (node (lf 15944730714125) (lf 134699302060040) (lf 15944730714125) (lf 15944730714125)) (lf 15235342531) (lf 15369789603) (lf 3473755)) (node (node (lf 10773132750418740527108) (lf 134701583761450) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 48933166948361) (lf 1071986469458690218) (lf 9150539909450900865052))) (node (node (node (lf 95118293082253) (lf 963886874261880896) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707709974640019669132) (lf 7453160222693544607756) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 114912858317001) (lf 1941725)) (node (node (lf 954862087049461892) (lf 8486529211176512684116) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1531963) (lf 91266445148198) (lf 1531963) (lf 1531963)) (lf 8120901717) (lf 3260721)) (node (node (lf 8117414155484147122316) (lf 1103473178103300116) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 125907840311491) (lf 1099008066820260004) (lf 3457387)) (node (node (lf 125906229436549) (lf 1103492972668338246) (lf 125906229436549) (lf 125906229436549)) (lf 1663051) (lf 1648379043718709326) (lf 94565516705836))))) (node (node (node (node (node (lf 286725) (lf 9150539918246993887276) (lf 286725) (lf 286725)) (node (lf 1324114369164140550) (lf 134703731114058) (lf 1324114369164140550) (lf 1324114369164140550)) (lf 129206509478091) (lf 131407411994799)) (node (node (lf 112711552835717) (lf 981902372551442496) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040468655) (lf 7010501415318493364236) (lf 16040468655) (lf 16040468655)) (lf 123709085556881) (lf 16577847487)) (node (node (lf 47832446984211) (lf 9150639019429028773972) (lf 47832446984211) (lf 47832446984211)) (node (lf 1414162721943142426) (lf 96764003287088) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 1794139) (lf 3424565)) (node (node (lf 2080595991) (lf 1103492969312894996) (lf 2080595991) (lf 2080595991)) (lf 117111478853765) (lf 61029942616135) (lf 3342703))) (node (node (node (lf 873787397950718084) (lf 9150548929844295155764) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11879637129) (lf 666607517547266056) (lf 11879637129) (lf 11879637129)) (lf 1495239061920104460) (lf 974899)) (node (node (lf 1433759) (lf 1117019159478976576) (lf 1433759) (lf 1433759)) (node (lf 3691421747) (lf 720657311219318804) (lf 3691421747) (lf 3691421747)) (lf 14430134419) (lf 3547567)) (node (node (lf 5972860937) (lf 9150612001129799385178) (lf 5972860937) (lf 5972860937)) (node (lf 1564735) (lf 1071971067906293840) (lf 1564735) (lf 1564735)) (lf 14832804045) (lf 3350935)) (node (node (lf 6509830173) (lf 1103473178908606496) (lf 6509830173) (lf 6509830173)) (lf 98531217785703672605851654) (lf 1108016365720617126) (lf 3383707))) (node (node (node (lf 11074183301) (lf 1116992771199598646) (lf 11074183301) (lf 11074183301)) (node (lf 129204227498147) (lf 7305793433487435923464) (lf 129204227498147) (lf 129204227498147)) (lf 8707854107422429315212) (lf 2040053)) (node (node (lf 10403094675) (lf 9150611991234194735176) (lf 10403094675) (lf 10403094675)) (node (lf 169328347856932) (lf 7674611229068567592982) (lf 169328347856932) (lf 169328347856932)) (lf 9003002017000365523092) (lf 3490073)) (node (node (lf 102814874558611) (lf 1103469878763061256) (lf 102814874558611) (lf 102814874558611)) (lf 4362477601) (lf 15101305041) (lf 3391829)) (node (node (lf 12013838499) (lf 134701181108260) (lf 12013838499) (lf 12013838499)) (lf 40136939708425) (lf 61030076604459) (lf 8412526031313100505116))) (node (node (node (lf 900799099506311300) (lf 9150539925943575281722) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1351106279510458380) (lf 6272559594774731063308) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 1695943) (lf 16577781975)) (node (node (lf 46732801187861) (lf 1117004865827897420) (lf 46732801187861) (lf 46732801187861)) (node (lf 11437512784544503578646) (lf 8781442900588476366880) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 53332287348809) (lf 3309863)) (node (node (lf 88521223397525) (lf 1103475376589717516) (lf 88521223397525) (lf 88521223397525)) (lf 55530505150531) (lf 15772442787) (lf 3391845)) (node (node (lf 99517413499043) (lf 134701986283568) (lf 99517413499043) (lf 99517413499043)) (lf 57730333745161) (lf 15906726093) (lf 9150593952646429409308)))) (node (node (node (node (lf 548899) (lf 9150611975841031946284) (lf 548899) (lf 548899)) (node (lf 15503515811) (lf 134704133898320) (lf 15503515811) (lf 15503515811)) (lf 129207314768067) (lf 16040911023)) (node (node (lf 918828891648401540) (lf 1117010363385823296) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12819226791) (lf 7453340366678639755276) (lf 12819226791) (lf 12819226791)) (lf 1008921229322190992) (lf 991345)) (node (node (lf 963857191810515078) (lf 8412724221582542372950) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 855787295844221098) (lf 7674737355146901635140) (lf 855787295844221098) (lf 855787295844221098)) (lf 190221619118106) (lf 3359031)) (node (node (lf 10805829783) (lf 1103512760522489876) (lf 10805829783) (lf 10805829783)) (lf 125907840311429) (lf 108203214782563847118798918) (lf 3424627))) (node (node (node (lf 2483101701) (lf 1026919678603984948) (lf 2483101701) (lf 2483101701)) (node (lf 1450121) (lf 7305586267904576503816) (lf 1450121) (lf 1450121)) (lf 114912724082829) (lf 1666396739890462770)) (node (node (lf 9731940489) (lf 918844282663174216) (lf 9731940489) (lf 9731940489)) (node (lf 3691405347) (lf 7674638249566820237332) (lf 3691405347) (lf 3691405347)) (lf 1744981) (lf 3293449)) (node (node (lf 1261056276323008520) (lf 9150621011627589025888) (lf 1261056276323008520) (lf 1261056276323008520)) (lf 1432179870104240158) (lf 15101288607) (lf 3211591)) (node (node (lf 123705863954589) (lf 1103496268653133856) (lf 123705863954589) (lf 123705863954589)) (lf 127007083520195) (lf 57731273498697) (lf 136347495432199))) (node (node (node (lf 73735) (lf 963870383332311094) (lf 73735) (lf 73735)) (node (lf 129205167055019) (lf 7674737322161552801800) (lf 129205167055019) (lf 129205167055019)) (lf 5436465223) (lf 2023543)) (node (node (lf 12013723795) (lf 1117002666804641864) (lf 12013723795) (lf 12013723795)) (node (lf 12685058227) (lf 882787996242837526) (lf 12685058227) (lf 12685058227)) (lf 12618104419557713788998) (lf 3293467)) (node (node (lf 837756402579759250) (lf 1103478674856214536) (lf 837756402579759250) (lf 837756402579759250)) (lf 5033746499) (lf 6913040483) (lf 3539285)) (node (node (lf 15235113123) (lf 1103490771497566246) (lf 15235113123) (lf 15235113123)) (lf 57730333745223) (lf 1630361895557480490) (lf 9150404801462079504412))) (node (node (node (lf 614411) (lf 9150639005135377612858) (lf 614411) (lf 614411)) (node (lf 103915460059277) (lf 7305577262904345001996) (lf 103915460059277) (lf 103915460059277)) (lf 53331750395977) (lf 8121147497)) (node (node (lf 99516339626117) (lf 963886876006727764) (lf 99516339626117) (lf 99516339626117)) (node (lf 12819292311) (lf 8781587015776552484896) (lf 12819292311) (lf 12819292311)) (lf 5973401673) (lf 3244331)) (node (node (lf 103914654638229) (lf 1103496267310956556) (lf 103914654638229) (lf 103914654638229)) (lf 55531042086981) (lf 57731139018789) (lf 3539301)) (node (node (lf 11611185285) (lf 134702925807678) (lf 11611185285) (lf 11611185285)) (lf 114912455598217) (lf 15906480301) (lf 9150620974244193681436)))) (node (node (node (node (lf 1335429) (lf 1008905279020466228) (lf 1335429) (lf 1335429)) (node (lf 100617059360931) (lf 134706147213416) (lf 100617059360931) (lf 100617059360931)) (lf 1053962173263995074) (lf 62129856913457)) (node (node (lf 1216014782356865030) (lf 1117012562409111616) (lf 1216014782356865030) (lf 1216014782356865030)) (node (lf 62126769446957) (lf 6493929535256949604372) (lf 62126769446957) (lf 62126769446957)) (lf 5839167571) (lf 925761)) (node (node (lf 2214780949) (lf 1026938370301657174) (lf 2214780949) (lf 2214780949)) (node (lf 855786745484361882) (lf 936856480538820676) (lf 855786745484361882) (lf 855786745484361882)) (lf 14698569883) (lf 3359035)) (node (node (lf 12819095707) (lf 1103478675795738646) (lf 12819095707) (lf 12819095707)) (lf 8412634141899923931268) (lf 135805726941383) (lf 3252619))) (node (node (node (lf 4630683653) (lf 1053941276368257076) (lf 4630683653) (lf 4630683653)) (node (lf 58827831877675) (lf 675614717875765256) (lf 58827831877675) (lf 58827831877675)) (lf 130306155323589) (lf 2007219)) (node (node (lf 10805715081) (lf 954873079682203720) (lf 10805715081) (lf 10805715081)) (node (lf 12148170899) (lf 909808494495481876) (lf 12148170899) (lf 12148170899)) (lf 12544182333624451366932) (lf 3244301)) (node (node (lf 50031738724379) (lf 9150639028225121796196) (lf 50031738724379) (lf 50031738724379)) (lf 12819325103) (lf 1843407) (lf 3162443)) (node (node (lf 123156108132496) (lf 1103475378200330276) (lf 123156108132496) (lf 123156108132496)) (lf 8486430125394151096454) (lf 66528037642341) (lf 1117009264881107028))) (node (node (node (lf 1122439) (lf 1026920778115612726) (lf 1122439) (lf 1122439)) (node (lf 1053944579064430763) (lf 936823496263729160) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 7449731143) (lf 7986798679)) (node (node (lf 7748434236364146507923) (lf 9150566957436944203852) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148056213) (lf 909809594007109654) (lf 12148056213) (lf 12148056213)) (lf 14430134471) (lf 3522845)) (node (node (lf 981886983952621714) (lf 1103492968507588616) (lf 981886983952621714) (lf 981886983952621714)) (lf 15235326147) (lf 15504023779) (lf 3490135)) (node (node (lf 29140078338053) (lf 1103512761730449446) (lf 29140078338053) (lf 29140078338053)) (lf 57729796874309) (lf 131407411765419) (lf 1116978477548437532))) (node (node (node (lf 9887797112474035109892) (lf 1117002666804314176) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 8707709976289488486564) (lf 666609717644263436) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12396716465226540220488) (lf 2007277)) (node (node (lf 810733704834072708) (lf 8486511196778003169364) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 2039991) (lf 90166933520420) (lf 2039991) (lf 2039991)) (lf 6510288981) (lf 3178801)) (node (node (lf 8117288054694580748428) (lf 1103464382010146836) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 117111478853827) (lf 1603338648727093284) (lf 3342697)) (node (node (lf 15369281669) (lf 134703328460868) (lf 15369281669) (lf 15369281669)) (lf 110514207752328) (lf 62129856929871) (lf 9150404810258172526636)))) (node (node (node (node (lf 1597575) (lf 9150503893848021368884) (lf 1597575) (lf 1597575)) (node (lf 11879637157) (lf 5903624711100845686792) (lf 11879637157) (lf 11879637157)) (lf 44535388921869) (lf 7584161841)) (node (node (lf 1695889) (lf 1035953265466703936) (lf 1695889) (lf 1695889)) (node (lf 11879702701) (lf 675621313871790100) (lf 11879702701) (lf 11879702701)) (lf 14698586323) (lf 3227907)) (node (node (lf 5972959255) (lf 9150639020528540401750) (lf 5972959255) (lf 5972959255)) (node (lf 12685058221) (lf 936857581124190278) (lf 12685058221) (lf 12685058221)) (lf 14832853205) (lf 3506491)) (node (node (lf 1564831) (lf 134700241584150) (lf 1564831) (lf 1564831)) (lf 1630279) (lf 1108016365720846534) (lf 3539321))) (node (node (node (lf 13221568645) (lf 963870381587300406) (lf 13221568645) (lf 13221568645)) (node (lf 96218878664867) (lf 7305703361494888349704) (lf 96218878664867) (lf 96218878664867)) (lf 8707854109071898132676) (lf 1859795)) (node (node (lf 14027202705) (lf 9150548940839411433544) (lf 14027202705) (lf 14027202705)) (node (lf 12550824099) (lf 720658409657204758) (lf 12550824099) (lf 12550824099)) (lf 117112149942421) (lf 3211535)) (node (node (lf 85232590957988797898440714) (lf 1103458883646619656) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 860289795624386718) (lf 1761439) (lf 3244369)) (node (node (lf 2885984291) (lf 1103490771363348516) (lf 2885984291) (lf 2885984291)) (lf 1646665) (lf 13282160193960349040712) (lf 136347495825415))) (node (node (node (lf 1122313) (lf 1116992771199991862) (lf 1122313) (lf 1122313)) (node (lf 26941055131685) (lf 5682263784414951669772) (lf 26941055131685) (lf 26941055131685)) (lf 16040730831) (lf 16712130775)) (node (node (lf 5704491029) (lf 9150611993433217990732) (lf 5704491029) (lf 5704491029)) (node (lf 34638307581975) (lf 882790195266093082) (lf 34638307581975) (lf 34638307581975)) (lf 53332287348821) (lf 3309861)) (node (node (lf 18143888187405) (lf 1103512759717183496) (lf 18143888187405) (lf 18143888187405)) (lf 14161633475) (lf 15772475619) (lf 3490139)) (node (node (lf 10773348923200854310916) (lf 1103489672657010736) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 57729259970569) (lf 1071986469458493610) (lf 963856089681149980))) (node (node (node (lf 112710479126669) (lf 981901273039798336) (lf 112710479126669) (lf 112710479126669)) (node (lf 8707709976289488437388) (lf 7674521151578461880332) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 123709085573325) (lf 1941693)) (node (node (lf 7822230220957683957892) (lf 1026937270790029396) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 34638576050203) (lf 891806190613872682) (lf 34638576050203) (lf 34638576050203)) (lf 66526963769417) (lf 3309873)) (node (node (lf 8117414157133615890572) (lf 1103475377126588436) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 125908377182403) (lf 1099004218327990436) (lf 3162479)) (node (node (lf 8412526040113556504708) (lf 1103496271203270726) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 50033081294923) (lf 1648379043718676558) (lf 1116987273641459756))))) (node (node (node (node (node (lf 548869) (lf 9150548925446248644652) (lf 548869) (lf 548869)) (node (lf 10847144912192639614982) (lf 134703731245130) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 129206375243971) (lf 16040943823)) (node (node (lf 112711552966797) (lf 1026938369496236096) (lf 112711552966797) (lf 112711552966797)) (node (lf 11745452199) (lf 7010528436916257636364) (lf 11745452199) (lf 11745452199)) (lf 123709085524113) (lf 2023615)) (node (node (lf 47832447049751) (lf 1117009263874408532) (lf 47832447049751) (lf 47832447049751)) (node (lf 105016045559979) (lf 882809986475393086) (lf 105016045559979) (lf 105016045559979)) (lf 50033349713947) (lf 3473717)) (node (node (lf 4228112411) (lf 1103496267847827476) (lf 4228112411) (lf 4228112411)) (lf 125907571875973) (lf 61029942616103) (lf 3482023))) (node (node (node (lf 1089541) (lf 1008905280094470196) (lf 1089541) (lf 1089541)) (node (lf 1368201) (lf 666607518621007880) (lf 1368201) (lf 1368201)) (lf 1495237412451287052) (lf 811091)) (node (node (lf 1695903) (lf 128650377510976) (lf 1695903) (lf 1695903)) (node (lf 3959857203) (lf 738671708655091732) (lf 3959857203) (lf 3959857203)) (lf 14698569923) (lf 3178761)) (node (node (lf 5972959241) (lf 9150639022727563657306) (lf 5972959241) (lf 5972959241)) (lf 35738356244535) (lf 14832803997) (lf 3547567)) (node (node (lf 53330676293661) (lf 1103478676466827296) (lf 53330676293661) (lf 53330676293661)) (lf 98531217821732469624815622) (lf 9076870067985174806694) (lf 109960223064128))) (node (node (node (lf 13221666949) (lf 9150503894947532996662) (lf 13221666949) (lf 13221666949)) (node (lf 129205167038635) (lf 7674728314962298044424) (lf 129205167038635) (lf 129205167038635)) (lf 8707854109071898083468) (lf 2007269)) (node (node (lf 12013707411) (lf 8634112164368642523208) (lf 12013707411) (lf 12013707411)) (node (lf 169328347856916) (lf 765694405930991638) (lf 169328347856916) (lf 169328347856916)) (lf 1098999269653250196) (lf 3522841)) (node (node (lf 120407060603027) (lf 1103472077786349576) (lf 120407060603027) (lf 120407060603027)) (lf 1597507) (lf 15101206689) (lf 3424597)) (node (node (lf 15235063971) (lf 1103512761596231716) (lf 15235063971) (lf 15235063971)) (lf 48933703852103) (lf 1630363545429098570) (lf 810733702350274588))) (node (node (node (lf 106507) (lf 9150548933142830039098) (lf 106507) (lf 106507)) (node (lf 1351104630041640972) (lf 6493920523659648335884) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 16040714439) (lf 16577781943)) (node (node (lf 99516339626131) (lf 8265105231896812109908) (lf 99516339626131) (lf 99516339626131)) (node (lf 11437512784544503480342) (lf 882793493800976416) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 66526963769431) (lf 3326247)) (node (node (lf 88521223397517) (lf 1103478675124649996) (lf 88521223397517) (lf 88521223397517)) (lf 46734412161093) (lf 8634112179769926238370) (lf 3424613)) (node (node (lf 125905692565667) (lf 134701986414640) (lf 125905692565667) (lf 125905692565667)) (lf 114912455614661) (lf 15906726061) (lf 1026906484464451612)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150620983040286703660) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12282355879) (lf 1103512764549021776) (lf 12282355879) (lf 12282355879)) (lf 981897982156300482) (lf 1076488969238724782)) (node (node (lf 918828892453732493) (lf 1026940568519524416) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16040452263) (lf 909804096448970764) (lf 16040452263) (lf 16040452263)) (lf 1008921229322158224) (lf 991329)) (node (node (lf 963870385950048390) (lf 1008923971792142422) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 855787295844221082) (lf 891820484265033796) (lf 855787295844221082) (lf 855787295844221082)) (lf 1558295504352788506) (lf 3408183)) (node (node (lf 12819112095) (lf 1103469879702585366) (lf 12819112095) (lf 12819112095)) (lf 125908377182341) (lf 131407143526599) (lf 3473779))) (node (node (node (lf 4630585349) (lf 9150611980239078457396) (lf 4630585349) (lf 4630585349)) (node (lf 96768164659336) (lf 7453160220494521352200) (lf 96768164659336) (lf 96768164659336)) (lf 112713566560397) (lf 2023669)) (node (node (lf 10805715085) (lf 9150503904843137646664) (lf 10805715085) (lf 10805715085)) (node (lf 3691405331) (lf 792714904183635988) (lf 3691405331) (lf 3691405331)) (lf 48933972254741) (lf 3326217)) (node (node (lf 1269787) (lf 1117015860944175200) (lf 1269787) (lf 1269787)) (lf 1432179320012849182) (lf 15101255887) (lf 3227975)) (node (node (lf 123705863938193) (lf 134700912541728) (lf 123705863938193) (lf 123705863938193)) (lf 127007486189767) (lf 66528037642343) (lf 136348502523968))) (node (node (node (lf 188423) (lf 9150566945342316298294) (lf 188423) (lf 188423)) (node (lf 129205167022243) (lf 891787498916200456) (lf 129205167022243) (lf 129205167022243)) (lf 7449747535) (lf 8121147495)) (node (node (lf 14161207443) (lf 954875278705459276) (lf 14161207443) (lf 14161207443)) (node (lf 12148170917) (lf 7453376400973216923670) (lf 12148170917) (lf 12148170917)) (lf 12618104419557713788950) (lf 3375389)) (node (node (lf 981871590655615122) (lf 1103486371437723656) (lf 981871590655615122) (lf 981871590655615122)) (lf 13356277955) (lf 7181475939) (lf 3359063)) (node (node (lf 8338730055520019054755) (lf 1103496269055787046) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 48933166964745) (lf 131407546245291) (lf 837755296893321244))) (node (node (node (lf 1155085) (lf 1116994970223247418) (lf 1155085) (lf 1155085)) (node (lf 103915460010125) (lf 7453151215494289850380) (lf 103915460010125) (lf 103915460010125)) (lf 62127843418185) (lf 8121032793)) (node (node (lf 117108525670533) (lf 9150548947436481200212) (lf 117108525670533) (lf 117108525670533)) (node (lf 12282290327) (lf 87967910264864) (lf 12282290327) (lf 12282290327)) (lf 8120901719) (lf 3260715)) (node (node (lf 103914654638221) (lf 134699570364428) (lf 103914654638221) (lf 103914654638221)) (lf 55530505150469) (lf 1603338648727339076) (lf 3408231)) (node (node (lf 15369347237) (lf 134702925938750) (lf 15369347237) (lf 15369347237)) (lf 114362699792580) (lf 1067481769849749676) (lf 9150638988642703196188)))) (node (node (node (node (lf 1597573) (lf 1053941275965259828) (lf 1597573) (lf 1597573)) (node (lf 127005875298467) (lf 5460866824533992112136) (lf 127005875298467) (lf 127005875298467)) (lf 1053962173398212802) (lf 7584211025)) (node (node (lf 1187975) (lf 1053965465221333056) (lf 1187975) (lf 1187975)) (node (lf 167130062790700) (lf 7305586274501646270484) (lf 167130062790700) (lf 167130062790700)) (lf 6107603027) (lf 794689)) (node (node (lf 1543675913) (lf 9150611998930776129622) (lf 1543675913) (lf 1543675913)) (node (lf 12685107381) (lf 936856481612562500) (lf 12685107381) (lf 12685107381)) (lf 14698504347) (lf 3391803)) (node (node (lf 1302683) (lf 1103489670912180246) (lf 1302683) (lf 1302683)) (lf 8412670170696942895236) (lf 135805726941351) (lf 3375481))) (node (node (node (lf 4630814725) (lf 9150639001836842729524) (lf 4630814725) (lf 4630814725)) (node (lf 10994520700901422022666) (lf 6493974564656153624584) (lf 10994520700901422022666) (lf 10994520700901422022666)) (lf 114912724033677) (lf 2023651)) (node (node (lf 14026940553) (lf 9150539933640156676168) (lf 14026940553) (lf 14026940553)) (node (lf 12550856883) (lf 936830092259754004) (lf 12550856883) (lf 12550856883)) (lf 1531270608053633044) (lf 3293453)) (node (node (lf 50031738740763) (lf 1117018059967430756) (lf 50031738740763) (lf 50031738740763)) (lf 12819325087) (lf 1843359) (lf 3375437)) (node (node (lf 123156108116112) (lf 1103478676735262756) (lf 123156108116112) (lf 123156108116112)) (lf 8486466154191170060422) (lf 62129454227529) (lf 1117010364392734806))) (node (node (node (lf 1237127) (lf 9150611981338590085174) (lf 1237127) (lf 1237127)) (node (lf 1053944578930204834) (lf 74773770731528) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 14027448523) (lf 7986798647)) (node (node (lf 1220629) (lf 9150593979034708475980) (lf 1220629) (lf 1220629)) (node (lf 9002857884217955877012) (lf 936831191771381782) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 14430134423) (lf 3277089)) (node (node (lf 1286173) (lf 1103496267042521096) (lf 1286173) (lf 1286173)) (lf 13624729795) (lf 15772459235) (lf 3359067)) (node (node (lf 55528894341157) (lf 1103478677137915946) (lf 55528894341157) (lf 55528894341157)) (lf 44535120437257) (lf 129207851638955) (lf 8412670146501176623132))) (node (node (node (lf 9887797121270128132100) (lf 112157702848576) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8707655931444491223180) (lf 8781316788803793485836) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 12396716473473078771784) (lf 2007261)) (node (node (lf 954848892909928580) (lf 1008922872280514644) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 2039989) (lf 882796792335859750) (lf 2039989) (lf 2039989)) (lf 66526426865737) (lf 3211569)) (node (node (lf 8117414157133615939732) (lf 1103469879568367636) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 125907571876035) (lf 125909316706469) (lf 3391851)) (node (node (lf 99517413499013) (lf 134703328591940) (lf 99517413499013) (lf 99517413499013)) (lf 114362699792520) (lf 1648379043718709350) (lf 9150422824656682041388)))) (node (node (node (node (lf 1335443) (lf 8412670159695316156468) (lf 1335443) (lf 1335443)) (node (lf 1368229) (lf 6493920521460625080328) (lf 1368229) (lf 1368229)) (lf 42336231399437) (lf 62129454063665)) (node (node (lf 1302663) (lf 125351842578496) (lf 1302663) (lf 1302663)) (node (lf 11879686289) (lf 675621314945531924) (lf 11879686289) (lf 11879686289)) (lf 14295916739) (lf 3252619)) (node (node (lf 5972877321) (lf 1117010363386036310) (lf 5972877321) (lf 5972877321)) (node (lf 12685058205) (lf 108858631192646) (lf 12685058205) (lf 12685058205)) (lf 15101305045) (lf 3522875)) (node (node (lf 1318945) (lf 1103512760656707606) (lf 1318945) (lf 1318945)) (lf 56630687899719) (lf 1108016365720846502) (lf 3187075))) (node (node (node (lf 10000375941) (lf 1026920777310011446) (lf 10000375941) (lf 10000375941)) (node (lf 102816082665643) (lf 7674638242969750470664) (lf 102816082665643) (lf 102816082665643)) (lf 8117504253868195217548) (lf 1859763)) (node (node (lf 1204243) (lf 9150593976835685220424) (lf 1204243) (lf 1204243)) (node (lf 12550824083) (lf 720658410730946582) (lf 12550824083) (lf 12550824083)) (lf 121510330671253) (lf 3244303)) (node (node (lf 85232590957989897410068490) (lf 1103463281693196296) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 35738356162593) (lf 1008926177661403294) (lf 3293521)) (node (node (lf 2886000675) (lf 1103492970386636836) (lf 2886000675) (lf 2886000675)) (lf 44535120453701) (lf 13282196222757368004680) (lf 136348502524016))) (node (node (node (lf 1188989884648439812) (lf 102262098100282) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 26941055131661) (lf 5903624713299868942348) (lf 26941055131661) (lf 26941055131661)) (lf 13893198023) (lf 2023655)) (node (node (lf 3556941829) (lf 1035940071998275660) (lf 3556941829) (lf 3556941829)) (node (lf 65425170161703) (lf 891797394520850458) (lf 65425170161703) (lf 65425170161703)) (lf 48934106603593) (lf 3162407)) (node (node (lf 1279039888305635348) (lf 1103463281961631756) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 15235375299) (lf 15504007363) (lf 3318163)) (node (node (lf 11611185315) (lf 1103490772168654896) (lf 11611185315) (lf 11611185315)) (lf 57730333810761) (lf 1062978719843958954) (lf 9150548916650155622428))) (node (node (node (lf 112711552868493) (lf 1053958868151468096) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702699) (lf 675616916899020812) (lf 11879702699) (lf 11879702699)) (lf 123709085573321) (lf 1810621)) (node (node (lf 954862087519248516) (lf 9150611997831264501844) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 32439015923739) (lf 93465468403754) (lf 32439015923739) (lf 32439015923739)) (lf 6510288969) (lf 3326257)) (node (node (lf 1302559) (lf 1103478675661520916) (lf 1302559) (lf 1302559)) (lf 117111747322053) (lf 9003074083391570215076) (lf 3244399)) (node (node (lf 1368103) (lf 134703462678598) (lf 1368103) (lf 1368103)) (lf 50032947060803) (lf 1648378493627318350) (lf 7822320301741961707564))))) (node (node (node (node (node (lf 286731) (lf 9150566939844758159404) (lf 286731) (lf 286731)) (node (lf 11745419427) (lf 1103512764146368586) (lf 11745419427) (lf 11745419427)) (lf 129207314784459) (lf 16040943791)) (node (node (lf 774704907479523460) (lf 1053959967663112256) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12819226795) (lf 7010555458514021908492) (lf 12819226795) (lf 12819226795)) (lf 1008921229322191048) (lf 1958079)) (node (node (lf 118209782145171) (lf 981902374027870294) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015911276715) (lf 891817185730150462) (lf 105015911276715) (lf 105015911276715)) (lf 190221619183690) (lf 3506485)) (node (node (lf 4228112407) (lf 134700107235348) (lf 4228112407) (lf 4228112407)) (lf 125908377247941) (lf 57731273252903) (lf 3359091))) (node (node (node (lf 872488965) (lf 9150593965840568942644) (lf 872488965) (lf 872488965)) (node (lf 1450149) (lf 5903633718300100444168) (lf 1450149) (lf 1450149)) (lf 1495239061920055308) (lf 811059)) (node (node (lf 1695919) (lf 1117021358502264896) (lf 1695919) (lf 1695919)) (node (lf 3557187619) (lf 747678907909849108) (lf 3557187619) (lf 3557187619)) (lf 14698569875) (lf 3211529)) (node (node (lf 1261056276323024916) (lf 1117012562409291866) (lf 1261056276323024916) (lf 1261056276323024916)) (lf 35738356244511) (lf 14832738461) (lf 3195205)) (node (node (lf 6510092321) (lf 1103489671583268896) (lf 6510092321) (lf 6510092321)) (lf 98531217821735768226848774) (lf 62129454243941) (lf 9060614208))) (node (node (node (lf 13221798021) (lf 9150539923744552026166) (lf 13221798021) (lf 13221798021)) (node (lf 102816082649251) (lf 882780299661443080) (lf 102816082649251) (lf 102816082649251)) (lf 1695823) (lf 2007253)) (node (node (lf 14161191059) (lf 1035937872975020104) (lf 14161191059) (lf 14161191059)) (node (lf 1387137825643986964) (lf 7674638250666331865110) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1761367) (lf 3195163)) (node (node (lf 120409073885339) (lf 1103473177297993736) (lf 120409073885339) (lf 120409073885339)) (lf 4765294659) (lf 123709823778976) (lf 3473749)) (node (node (lf 11476983971) (lf 1103486373450989606) (lf 11476983971) (lf 11476983971)) (lf 57729796874311) (lf 1630363545429098538) (lf 9150395794262824747036))) (node (node (node (lf 221195) (lf 9150593969139103825978) (lf 221195) (lf 221195)) (node (lf 1351106279510409228) (lf 7010429357724455305228) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 1958095) (lf 16577650871)) (node (node (lf 117108525670547) (lf 8412679184486756958292) (lf 117108525670547) (lf 117108525670547)) (node (lf 12282388631) (lf 891800693055733792) (lf 12282388631) (lf 12282388631)) (lf 6510288983) (lf 3162411)) (node (node (lf 86322065875085) (lf 1103490769752735756) (lf 86322065875085) (lf 86322065875085)) (lf 55530505183301) (lf 1876069) (lf 3457381)) (node (node (lf 125906229436579) (lf 1103512762401538096) (lf 125906229436579) (lf 125906229436579)) (lf 110514274869385) (lf 15906676941) (lf 9150611967044938924060)))) (node (node (node (node (lf 1106053) (lf 9150638997438796218412) (lf 1106053) (lf 1106053)) (node (lf 15503581351) (lf 16442523736) (lf 15503581351) (lf 15503581351)) (lf 1053955576194228418) (lf 7584211049)) (node (node (lf 918828892453707908) (lf 1053962166686400576) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16040583343) (lf 76972793987084) (lf 16040583343) (lf 16040583343)) (lf 1008921229187940496) (lf 991297)) (node (node (lf 963870386419851398) (lf 9150593984532266614870) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 855787295844155546) (lf 891820485338775620) (lf 855787295844155546) (lf 855787295844155546)) (lf 14832853195) (lf 3506487)) (node (node (lf 1319071) (lf 1103472078725873686) (lf 1319071) (lf 1319071)) (lf 8412670172896167502018) (lf 131407143526567) (lf 3506547))) (node (node (node (lf 2483134469) (lf 1035926877858742324) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 7674521149379438624776) (lf 1400875) (lf 1400875)) (lf 130305886871693) (lf 2007267)) (node (node (lf 11879456909) (lf 7896161336625625464904) (lf 11879456909) (lf 11879456909)) (node (lf 12550840499) (lf 882786896731209748) (lf 12550840499) (lf 12550840499)) (lf 1531272257522516036) (lf 3178765)) (node (node (lf 50029859676187) (lf 1035953266137808996) (lf 50029859676187) (lf 50029859676187)) (lf 105015911309471) (lf 1843415) (lf 3293511)) (node (node (lf 88521290514576) (lf 134700912672800) (lf 88521290514576) (lf 88521290514576)) (lf 127008023060679) (lf 62129454243913) (lf 136347495432203))) (node (node (node (lf 319495) (lf 1008906379606097974) (lf 319495) (lf 319495)) (node (lf 837765199746654370) (lf 891787499989942280) (lf 837765199746654370) (lf 837765199746654370)) (lf 5302214727) (lf 8121147479)) (node (node (lf 12013756563) (lf 9150539935839179931724) (lf 12013756563) (lf 12013756563)) (node (lf 12148170901) (lf 891795195497594902) (lf 12148170901) (lf 12148170901)) (lf 103367511405016791359471638) (lf 3440925)) (node (node (lf 981886983952629915) (lf 1103489669972656136) (lf 981886983952629915) (lf 981886983952629915)) (lf 13624713411) (lf 6778806307) (lf 3408215)) (node (node (lf 1351717) (lf 134701315194918) (lf 1351717) (lf 1351717)) (lf 57729259986953) (lf 131407411962059) (lf 1026906483658850332))) (node (node (node (lf 42334217805837) (lf 963880277192015936) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739076749) (lf 7674512144379207122956) (lf 130303739076749) (lf 130303739076749)) (lf 62128917192777) (lf 1693419988264484952)) (node (node (lf 117110136348821) (lf 9150566961834990714964) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653868811560468630) (lf 7010555471708161441828) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 53332287332425) (lf 3440941)) (node (node (lf 121506840682637) (lf 134699570495500) (lf 121506840682637) (lf 121506840682637)) (lf 97926090784102505085681668) (lf 1603338648727339044) (lf 3228009)) (node (node (lf 12148056197) (lf 1103490773510832196) (lf 12148056197) (lf 12148056197)) (lf 936859236700815496) (lf 1957999) (lf 1116978477548830748)))) (node (node (node (node (lf 1204359) (lf 98963563216948) (lf 1204359) (lf 1204359)) (node (lf 127005875364007) (lf 5903588682303826657288) (lf 127005875364007) (lf 127005875364007)) (lf 1679437) (lf 7584210993)) (node (node (lf 1302673) (lf 123152819290176) (lf 1302673) (lf 1302673)) (node (lf 167133284016172) (lf 7453160227091591118868) (lf 167133284016172) (lf 167133284016172)) (lf 6107619411) (lf 3187075)) (node (node (lf 5972877333) (lf 1035945569556414550) (lf 5972877333) (lf 5972877333)) (node (lf 12685107373) (lf 107759119564868) (lf 12685107373) (lf 12685107373)) (lf 990912328639266970) (lf 3440955)) (node (node (lf 12819095703) (lf 1103490770423824406) (lf 12819095703) (lf 12819095703)) (lf 8412670172895966150788) (lf 131407143297191) (lf 3408249))) (node (node (node (lf 9463472261) (lf 1116991671688364084) (lf 9463472261) (lf 9463472261)) (node (lf 10994736873683535806474) (lf 720650713075810312) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 121509793800333) (lf 2023635)) (node (node (lf 11879587985) (lf 8265105225299742343240) (lf 11879587985) (lf 11879587985)) (node (lf 12282388643) (lf 81370840498196) (lf 12282388643) (lf 12282388643)) (lf 1531272257522401300) (lf 3326221)) (node (node (lf 85231410240267290920763402) (lf 1117019159479058534) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 12819292335) (lf 1794263) (lf 3457357)) (node (node (lf 1335331) (lf 1103486373316771876) (lf 1335331) (lf 1335331)) (lf 8486466157489772093574) (lf 66527500738633) (lf 123154362925152))) (node (node (node (lf 1368199) (lf 1035927977370370102) (lf 1368199) (lf 1368199)) (node (lf 1053944579064422562) (lf 1071931485487693832) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 14027448519) (lf 7986667575)) (node (node (lf 3556941843) (lf 8486529206778466173004) (lf 3556941843) (lf 3556941843)) (node (lf 1499191) (lf 82470352125974) (lf 1499191) (lf 1499191)) (lf 14430036119) (lf 3195173)) (node (node (lf 18143888236557) (lf 134699301928968) (lf 18143888236557) (lf 18143888236557)) (lf 14161600707) (lf 15369789635) (lf 3440987)) (node (node (lf 55528357404677) (lf 134701583630378) (lf 55528357404677) (lf 55528357404677)) (lf 57730333745221) (lf 1071986469458690250) (lf 954848890426392604))) (node (node (node (lf 95117487743109) (lf 1117004865827602496) (lf 95117487743109) (lf 95117487743109)) (node (lf 8707709976289488486540) (lf 5903633720499123699724) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 12396716473473078755400) (lf 2007229)) (node (node (lf 954862087519248530) (lf 9150593983432754987092) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 16644489396) (lf 891803991590617126) (lf 16644489396) (lf 16644489396)) (lf 5973385289) (lf 3244337)) (node (node (lf 8117414157133615939724) (lf 1103472078591655956) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 117111747289283) (lf 1099008066820260036) (lf 3441003)) (node (node (lf 125906229502117) (lf 1103512763743715396) (lf 125906229502117) (lf 125906229502117)) (lf 114362699776136) (lf 13503521126143666995278) (lf 1053936877918748716)))) (node (node (node (node (lf 1597587) (lf 954862084565925940) (lf 1597587) (lf 1597587)) (node (lf 11208532105) (lf 7305577260705321746440) (lf 11208532105) (lf 11208532105)) (lf 44535388872717) (lf 7583965233)) (node (node (lf 1433735) (lf 1117018059967332416) (lf 1433735) (lf 1433735)) (node (lf 97318457409680) (lf 6493974571253223391252) (lf 97318457409680) (lf 97318457409680)) (lf 14295916691) (lf 3318163)) (node (node (lf 2214764553) (lf 1008926170815397978) (lf 2214764553) (lf 2214764553)) (node (lf 12684992669) (lf 1071965570348154950) (lf 12684992669) (lf 12684992669)) (lf 15101305037) (lf 3244351)) (node (node (lf 53330676293663) (lf 134700510019610) (lf 53330676293663) (lf 53330676293663)) (lf 56630687883331) (lf 1071983720075411622) (lf 3219847))) (node (node (node (lf 11074117765) (lf 1053942375476887606) (lf 11074117765) (lf 11074117765)) (node (lf 129204361732267) (lf 792708307113869320) (lf 129204361732267) (lf 129204361732267)) (lf 8707800064226900869260) (lf 1728691)) (node (node (lf 1812127763) (lf 8486529204579442917448) (lf 1812127763) (lf 1812127763)) (node (lf 6863008549520194945170) (lf 7453223278585886048278) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1098999269653364932) (lf 3260687)) (node (node (lf 87421711769747) (lf 1103464381204840456) (lf 87421711769747) (lf 87421711769747)) (lf 4362592305) (lf 1843297) (lf 3342673)) (node (node (lf 11208532131) (lf 1103496268921569316) (lf 11208532131) (lf 11208532131)) (lf 48933166964805) (lf 13282196226605860044872) (lf 136347495825419))) (node (node (node (lf 13490004101) (lf 1116994970222854202) (lf 13490004101) (lf 13490004101)) (node (lf 24741897609229) (lf 6051198665889813790732) (lf 24741897609229) (lf 24741897609229)) (lf 1695947) (lf 2023639)) (node (node (lf 5704687637) (lf 9150621000632472748108) (lf 5704687637) (lf 5704687637)) (node (lf 11437260579116744491030) (lf 891797395594592282) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 66526426882133) (lf 3211559)) (node (node (lf 1279039888305635340) (lf 1103472078054785036) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 8338874188302428700867) (lf 15504007331) (lf 3514795)) (node (node (lf 12148056227) (lf 1103492971191943216) (lf 12148056227) (lf 12148056227)) (lf 48933703852041) (lf 1071985919098699946) (lf 9150566931048665137180))) (node (node (node (lf 95118293049477) (lf 116555749425216) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879702695) (lf 693631315408535564) (lf 11879702695) (lf 11879702695)) (lf 123709085556937) (lf 134156258083004)) (node (node (lf 1237015) (lf 1035944470044786772) (lf 1237015) (lf 1237015)) (node (lf 1414164371814629418) (lf 882802289893998640) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 8120967257) (lf 3375413)) (node (node (lf 2214846491) (lf 1103489670777962516) (lf 2214846491) (lf 2214846491)) (lf 125907840344261) (lf 1099008066820014244) (lf 3285391)) (node (node (lf 1324087979878400006) (lf 134703462809670) (lf 1324087979878400006) (lf 1324087979878400006)) (lf 58829979623499) (lf 16040943847) (lf 9150503889449974857772))))))
set_option maxRecDepth 524288 in
private def p22821 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ee23c1c04f0f411cb6027872c8d2f014434b46e1809e1b823c0c05917d51dfe0328bdc8ef70f7c5af405d8096017209bc067026d07fe02781fe80eb019403a423780d208da09ec06702790e9602883a4874701441d1407180ca01c2200c06b08010e8602883a0875301441d443a780a20e9a102c04f0409080e027820280e70194039423980d208e209dc0670275196e321865a8eb71e643ad47518f321d423b2c7990ec900363c9800c8edf1e4c3b746d98f261b623afc79d17451cce3ce877a8e4b1e74399471d8e4a1c72384c7250e111b4e39286d28d8b1c9436247538ebe1d4a3a4c75f0e911b463af86d08ef31e143bc47378f0a1cda3b3c7850ecd1a6e3d1869a8e471c8c3c147738e461dca39fc7230e7d1d763ae87808ee31d743b846db8eba1b6a36ac77f0da91a663cf86988e4f1e7c39346d78f3e1b5a315c7910c551e363c7862a8f0f1e34315469b8f0e18aa006c69b00191a6634c800c967f016459f4b4b81722d2a2bcc6450af10b5632482d48433015c10c44c18c8e13021d9c0590765042602a8108821f0154087411180aa0442031c05300c5043602a810c8217015408545778c8a15da2bfc6450afd15ee322857a8afb19142be44c58c8e131225fc647097d130e32384c2876b01641da43b780b20eda1d8c05907612d661aa8b589653015c5944bf984da19fa373c6e7046d2fde02a818b02112fd62b08022973f01545cf4bf38bc619fa5ecc7050de31e143784bb78aaa1772338c0ad035d05ce2f3867e82e305cc33e81708cb7196c3384b9f833204225a6c33d05291ba65db86e8959b161c566471f867a2f62371c54516990ee602c83b88d971b2c37146e1830a0bec5cf832d0dc21e4c38f4b65973e08cc5b24bf180ca0984017807097df007c1cb4bed831602a25e4c021072d1afe5e4823887d700ec1f54201809e0802049c6bf01252fae05d845701512fa605d8be788b202a25f2c3c917bf18642394bb3816205ea3b6c7290d49162e2c587890ed91cb65d980928d73012c04986b90f3a1a9402e80030f411af604986b90d7a1e743c986a50e5a2f7c1d04be380ae09fc0544be180962f7e002805c97bb009c03a46eb8d521baa5edc0930d721e74352805c8d3b012c34e4bd984b60a525d1c6b901251e865d182008f131e843c4862a97af1aa437b4bd5867a0a625d9cbb304051c863bf8720975700340498bab0d312f2e0608bca8e631c8c39846cb8eba1b2a5c9cb93179d1aee35d8092975b0bec0498bad026d2f4e35486b2846b01a411a47018f421c0238ac7a10e291ade39f87230d6d1b0636080928e871e843a14bd1854a0b125b1c2a506011b9e3738b6305292f3e15282c2973302b45cc4bcd88b602a236ec0ab0db92f2e02a819705d604225e4c09317561ba25e3c79d0dcd2f163c986e08d531e4c35447138f461c4a5e1c6e9176e0a5a5aec03916b91c0638082c28d631e7c3584b9b97360a5a5d3c62b174e1d825e0c79f0dd12ece5d986e09777013c5dd4bb1812601cc35c879d0d5d1b7601b80868d3f00dc01c81788d2f1b7437186970d3e1a943978bb0977f1af4049469d81261ae435e86970d3a1a943968bb1976201725dec7930e592eee0de8200977301c414a86b1176f1e7c37a4bb588aa02a25d9c7930d791bee34f86fa976300141d14b9982d22e62364c77f0d912d965b2829497532ea436e4baf8f3a1b72363c79f0d8d1ca63ce8728827304e40498bad8d8e2eae3cf86ba97531e743524ba78f461e1a5d2c69f0dc51dd63d0877497471b8c049869f0d812e861438252973f06f40ff4b9d852a2e6e04986f30f3a1ae25ccc03d010d1c46323837d0a4612fa351c6a30e212e3e5c78712972f190c3384b95826605725c9c79717231e84380470b8f461c2a5c7c7a30dfd2e3624a84b08f170404171475b8f1618aa3aac6cf0e8b1e643a246c38eaa1e8c36646a18d421b0a38dc75b0ebe1c6a5c5c74117131e8c3aa4b8782660c0a5c2c509170718ac3ab87990f152e063a0874d8f461d32381c7990e052dfe24b850896fb007400f856496f7149c03d81ad02ed2de60e5828904a12dde32b84e716eb04042664b73850e093a247c28504a1121e243809b091d2dc632285770cf212fa5b7c493095d2db6008801f07212dae186831103822d1e143825084d30704134824e89a7135c26980d291bf0d545a348dd88ba0d5420a48d791ae23742d385b311bd237647185a911b9235e46d88d90b5a235a5b4cb6914a20f1c5264b6996be294c1e58a4a8003000c000820116cf0a5c5b2c6dd16c71e743794b61862e0c425afc3dd078a293a5aec0530166018a5adc0a10045070e0e181c50c812d6602c845d07612d5e22f841496ab204418b886c96a7119c0544b51818e12a25a7c51f08812d3622c853d831e14f20dac51f088906c60da809703612d2e2a2845909192d2605b829e968f11742064b458a8619fa5a1c64903e215fa5a0c45700b20f941a683b287d7014c05a83eb00c52cfe22b83e90761079e0fc81e700452cf6293831f0cfd2cee293867e96730a241294b37838e093a2e4c3ff0b911d8e3d08762966b147c33f4b3387fe143223ec47d090a02a2598c0d102992cbe59788f509be2432597c4e509e223aa596c49d093e008a595c2a9064a0bfa594c1c7050a0862593c4970a0d2c96236846f11a9) (q (ReplayFast.packedGroup 6 0x11be29f846e891b0c7c661446f8f6a0eec0508095091a11ba6a6c5530af134ee31d863509b128be00b800f01f203d43d9c6490ea511be2378bfd00a61ecc52847b588de0eec02c87b5145e0f8c69d8b18945f2ff43d9805916391ed61e683cf08de0eec69d8b208b472e44164459f8b4618d42cf47b389f613bc27187b3145e1ed254dc119153511be2378bfd1a99353e0dc8782945f197c5174d4d8d1a1ef2259c657092633fc2594c3f8016000c61f4d4b86e21c9c3534d498bd219fa6a3cbeb058531e663c8c8497af2f5c14b4a2f80b2015424c84d8944328bc0898a20813b027404a81b29a8b2e441624b3b852208b254cc119023e2a623a9c31d16751c3e3a9870e9a87037c5e887070e92334a6a0ccc717a134fe02c80571a7b154c2d04d3b8142025424645d58ba617542cd46978d2e080269cc63b0c7e073269bc25704a20ad469ac317061934ce0dc820095672acc39d4d31806e02ac0314d2f8c02156c2cd4d2d885a34ae1a7840c9a5319843444d2786322cea692c35d0c81348e0de87829a43030c0a94d1f914217fc45245c98b9234763bc87589a37193c40ec68d0d161a3c44b87d58a5e22222b4c6ff0e121a6c3cd85690cdd1f0e3e180d901be1f523e1c7c301b620725c2c05501511b0e15481331709057e28486c302bd341e0378d069a331264333864097870fcc5e183f69a2f0da4311c54d0ad918863108623199534561b385b70ad9344e0c68c9c9a230da43124d0f8aa615da686c2b301d20b52685c5f10aa21712684c375070a008a683c1610eaa12d25f7c01117dd3416020808e9a0715342b78c7998f21daa680c1e904e133fe3a08cfd8e9a133267dc0db19a533e62ad85ff0bbd33de191868899eb03542584bab86962eaa679c47f0a8d33c61b58cef8f1a33b63a484ae99d71d243c64ce98ade339e3b3870499cb0a8c06c82c499c70a8c1624ce188a2337e2fd875d0d8133761fd83fd17552a1e12f825b150d2bbe541825d15dd336e2a6856e99b30ffc2e24cd78a9a08cc2e34cd587fe141a3c5c6570f15334e24984e10961334632b810109c2036c2668b81970212c2667c54d046633361ff85ca999712c4664c2c5198f1c243a547198ef21c62620c44f1881331638a870c99870e1c0fd41c98392072c3204cc198f60c7c04441d98372076264ac0b7192932fe05b8cbd831e02a265dc1c1049d231e2db85b3118d23062d685b10b522302648c18d1921313e2908499189d32e62a68570996f2ca41164cb58d162292659c693127132c63498926995f1d143bb4cad94e2047452c4cab8bbe178c20642e5817202b453742df85be188c1724ca984b608d2653c6190b861e4a652c639172d328e02180f8826f2e5c17b40bf830602fc09b4ca197a601c264fc5c30bf1327614380a89937237446f8c998bc6176264bc6990d4d32560c680a89927011c0114c918a5e06ca374c2950dd208d211bc1bb04b608da647c4530b060e8a14cc619053132360c880c90221322e23183b6873311741cc4c8983260c24143833a990f0c245b94c858a9615ba641c51d0cfd03f628e84be81ef03f400880f69903126c3884c7f893612fa63ec0b109150e661aa83b2871f0e3c00a839898f702c40454c798e120b0a63bc51b09361302312c7430ec615b431284ae98eb126c2614c7389321302638c3870af931be1228b608e2f1d1438b4c6d8aaa175a635c559004531a63ab87450961319e1bf844498cb03b4261478f8ab21e3a631c3170cfd31860d681ab0151317e07782d48d9b1c4c3664c5d848a176262dc2450615316639b875898af0a941814c5583820942629c685061931462a685ca989f03bc2604c4d892a1432625c04f0e5e2ef45d28bbf000e0802624c0ad0151311e33d867d087531160208088865b0bec1964c43882210541a781b498830d2c1e78c3f87461db63b6805c987b063c05c8be6987700b41ed805c9873156c2eb4c378a4205ea61ac037011130ce2f584428a27144c5984c31818606240b1814a98270d3426b8c12976f17845db479384b606ec3c94bf5805601722c9c56317e916362c685930c812e8e24b8ba3099d30be292867e86b30d641ab8640985b1cc41d04bad80d22eb235fc06905f61afa615c79d072130a622b83b2984f1d6c3ab8506984b118c1dc4c238bc61772610c5550aed2fb602a8bec983f152c2b84c1d8a0604f260dc19b06752fa6140819b17d130160cd8c0498331e741ca4c178402002c1d14c158b0a184c2fb4c1388c60ec2608c2a505fd303e20f8072981b148c2604c0b88ae0ec2604c34d0721301e321867e96cf16143098b67040130161478b528e3b1c743154c03803a07ea600c5dd0aaa158c0fd4bff869a0ee25fec659172d2b4e291867e952f2a5c08a812315a52ace354805c952f2a5c08e8ab297f711941a683b297f3192432182f697d71a6c37f4bdd8a8a06ca5e1c45707712ee6147827588ca02a2138c2750cf609c2136c0c70e2105b601f80ad04da05b40434ba38ea61e32351c6a30c552d96058843501152d7e1a683948f47179413b46e780d2096c0dd86e68f430a5c3cfc69305291bae375805c82df05b40b7867e8f3b0d4c1a8864084df09bc5fc47998c3211342394793978608da032c02f04c201923c8c49506ca12ba3c7c557004519c60b486708f0b013c5b2406580ca) (ReplayFast.packedGroup 6 0x381e18c8e07061a384e0c681749c23382c1864e0f8632382c0118e0d82862d1a6f2c3191be6050c18c8df31bca05040854e0b85760af40114e098ab2073241dc6510c9e20ea703c17502f202b40d94e0597fa225a701c1f30af5380614486889bcb0ad419886611bca0bba6ffc4670d1137f61858b790c8137ee1a7840e9bf3199410885530b39085610a8df78b42167423283b09beb19142f38d2680db01b41314df3856a0cc41864df1856a0cc41854d598cba35625bbcb910e9d1d463ab875116ed37be1a784129bdb1d443ab4c7f8a3631fa6f5c387097d37a64038dc11099379e2af86409bcb123c1854b4786222d1c1864de38d2a1f8a6f0c55903c215e26efc6630c81377615a831299db188c67687689bb712546ecc4931211375e4948695113d37561b58b8a9ba7011c1ca4dd1825a08bc188462586d618926e7c62d0c5e166a628c22f18a1332666484b69b9b1dc43974db19b621da26e5c2a317d6338a6e4c32305c5371e15186550d3531ae2bf8579071631aa6e2c0a3035d370e6648d669b830a8c0ea82c29b7f00fc0474d2585460b0a485c35b1a4913c626f84f1121536f60ea806f04c90b1e38482c69b7711840544db9892212c26dbcce7058d18a63b4876b0e121d2431482c69b6b08442d046298c5212d26d9c0b1011136c63a484b69b5f24a426d89149b5b0dac5b74dab8cc6166a6d4c35508ba103a6d3c3ed00760fd26d2c65f0c813196291838918c91c6e00787b086071c6c1814da39b461a4434588f69b4723d43468904912f225c349868f1b431a5449648979b421a3434588969b4322a434888989b3f15446c14d9d9b3a1a3434788129b3b209c34a8818906b20d434788149b37007c00a80f89b331de46284d97998e12ba6cac68f1149120624080a8894312840114d9386ba10526c8c0b902ed363e3a487689b1b0644064814c9b171e5c5c88743058a18a42584caf995e12c26bcc1ed0afd22be32a8d7889f7139427d88ae9b13168c3cb48c996a219023bdc8c90ef52e2e24a8c4d171612ba6c3c0a303652e3e62b8b8f179d36162a8871c9b071d6c3bb85ca9b031a4c34a88249aff204c34888169afb0dfc2be4d7b8fde038c4824d798eb61dda419c8150d2620ca595c715165506960d2815c917713bc27884db117535de14e827a9ac31de46854bad8b4e31e25b4c18517591afe0c286be95df193c5b44a87950e2bba5f2c44d17c9354631e8d60947717946a84699805e28ea14fc04f0d310286050829e9a33191c68c41d980560762463c5a9118d32561408c9499a3124c6684acf832a2b3a6bac5a7190933060588cc09ac70abc6b14c6d8bc231b2134c28704d135ce0ca851296f317445bc4b37850a2cda6b8c5890d2d35be2338d6d851202a26b5c1d504c935a631382c29acf037c6694d6586c203f26b1c315061535861868313062e2de26afc63d0b4135762aa85e10af132ae65585d89ab70abc18a830c987f118414485d30c191a5e61f86969703010c07d4b6989262da426f8b8096d3137c24984ce95cf14742604a958b6a16bc2dc8930919323245b4477b9192294c3bd8a5491932b9c54a48c18b4e16d42d988c8917f230c46088be986b02ac61a4d598c821e746abc55f004535561a68c0a891f071c2474d538bc6158420285d69aa3091413944e789c2139c27688f694571624100400f80aa003c5158d51079a0f3c56b4d5180aa014c51883cb1465330e293817a968b148c2614b3b892a12ba587c6df04012b3e28a814c84d30c14134409d89521902007c00f022a003c08b809c88df18ec260409d9456014c0078113146e11bc2a2809c9457003c515811500b2015456783e315a11b6613081b9161e1acc36c8bc503b207fc16082d705ed2c3e130807094570164029800f1456293234cc069037a1a62515c05300b2015408b8a2a947f18ec2614a3b84c201d2396c2d70e59287e0dc81fe8f7308cc59547b7863205322a1c3cb07ae290a237c05900a62b9c51f429f853e2c341f18b0e853f0f641ed8b1c81430f0c1e783cd162d003e50f846f053e1edc1e483cf079a2c841dd83c907860f342a187b9079e2c5c050867f001e2cea2a1ca3b0a862c4a59dc05515da046456b4ae983aa0b2467385728f731ee44f94ae7879a0f3c1e48b208f6f0a7c02c8a9508de0a7c02c80550a8a1edc567811915cd1ede14f83e308de151402c8b3b15d1028605080950f6d2cee02a805902322b42527c5ff18710a7e02c8053053e2da4527805900a628fe5b48a5500b2014c5b483c514a5003e00b800f05a205ac0794a3b8036003c25e851f07210a7e1dd80a1012a0a7c24446d78dae1bd2246ca4f077e292214fc05900a60a7c2468a2f949a291c1e08a54891b0a7c02c8053091a290c1eb8a4e891b014c1df83cb14910a7e2378a1f077610cc3dc8b4505a20a7c00b800f003228bc24680f2853f287c237843307761ee45a282d1013e025400b800f147e28ec14f831f01e528ee02c8053147528fe02b8053167528ee5208a3b079628fa58dc5ff0d111ee600d800f0c8e19141ca47b7886612223a9c6450bce1d4a237c46f17fa1edc3dc4a95952a0f7c1f08b1c952b2c641f18b1a8f6f1a2c3db4a1f80a601646618a1f00aa2a5408e8ab09987330c1e783cd156d330e0298cc307962892661c05314451ed6337869b0f29))) (q (ReplayFast.packedGroup 6 0x20d2342c5470d0a11fc41acb970e351ec6290847b16f51e961a683b48b5716ac49b43ef80361ec4157831901de0b547068e050c8e148433f85ed1cd208a441a8059001e0df423f83ee801f003c34787a4911f0ffc46847b180360c6415780ef05aa38347028c4f0c8e148433f85ed15ce131424e837d086614cc1d8822905ea39bc3bd87b0906b077c7398e6e902b1e5c33747f7892a124c48345698032094200dc01b1c0a20d415782b50fee1a3c43e85290ad11fde41a82b5055e006c70287f70d1e1a2c42088170a5232c424a88908fef32bc00d4569902a223c3fb883f03aa0a8c24a865105861c1c2b48e529963153473248359c1620d400d8cb50d1e381468d881710fe224445287f903aa12542a68d471962210265ac68b003520d600d8e0b0d1e20d465a4cb38d1e1a2c3fc48358d161a3c68d8caf0632224424a88351cbe19ba41accb31082224432483191c0a16a4450865d0a5e390441a888891071254249888299673814658c52f1bc932be34588ad8d1e21fa426c36b1159006e00d8ca51c0a14bc15a82af05423814294884d1715316634988a6909b330c62c854d109a3a0c72786ff0d36037c310484d9212124c4264c5991da200c481884711de125c725401b96ee006a603c81103aa20da5f5cc5916752e2e65988a696ef14bc70247bd8f5a1a4c3de48e18926195c0808d8f099a04b43a781750e8633d23ffc4971b1d006e70285210632006c316867f0bda197433086590c96382c6588e830ffe2ddc453854d11c12dde160869317d523863fd88431152228c0ea82a3101f2e9c6ba47ff8cb2382c6588e831cf2197440786930ffe229a42cc319066a0504186480f8cb2198442d891d1d06203c41ac12d1b1d203e18c8c528fff153470283190a42206445488a30b4e17c46768caf06c20da409688731c8e11fc1fc843d02ca151a00dc3190036301c6f48e83106a39e46f287ff101e238442c836b1b2e37023ffc54d17161ffc4688e0f108920d600d8c071bd2381418c85211cf220d43248b76915b0da4456483590362e2c41a4c079c0a0c6429085ed180d2dee2998d9280372ff46f48e83003619246618b7b0d2637945f54e4b8a9a383a5f5c93910222474735885b0a9a2faa707c6571cc52dee6f48e830036192466188a7111615345bd812d1bca210c72687570a11330e40c8693106d006e6f48e831c16381470683191c82006c73e864106620ccc2a48e0f0582330c349881110b624745f58e6a998715240a08e0b1c0a1fec45488430f5a222c0ea8657054639fc3c38cc30ece35d44514e0f9cf20c647028e0d1c16390400d8e7d066204b46f48e831c1e1a4c7404e0f8c82152418c8e051cfa0ccc0a0812d1c16148445487ad114e206473f847b1cd2330c70788a30386169c2f882d519da391c0b38e4a9cf3220434989049bd3382c658ccb1112521364268beb1bd1364e630854696f7381418c830d168e0c445bd8335003214cc64e4cc39c0a050418c855f1c1e02042998c611b26330c0228e789d07125424b88ec9d03241442d891d092a363a73fc79d06ba39e2734c0eb1cd139f66fe86889cf7058c2a3401b82820c6431b84a900361e741ad8e791c030ccc700830a9cf3148423d843d00f614cc054447b890611ec0544e0b8a52381268ec63f1c152cce68e8b3289cb13944734ded9bda0b0a285c5c51a3a142a73bc6630c82355e2ae8d569ccb19447324e758abe082c2d04e73965a39c61bb84c29cdf077c0f780229cdb1994108855d07561682735c8371b82216a70dcb891c3532be1578b6b06220b5411780d5195d39a60f782d49ccf18645cd4e6585461a6c67785690f2a0b0c2b5866e9cc707546a3c2a31a8d398611785ef0b8d397e3cb8e498ec61d0c66d8e490961363e32b8d8e998f331c25a4e5d9c621bfa6c7c1011b1d396e32b82a30f1922ae1b5836911553966249854d19dd395e1518dc29cab0d945654e538e922cea6f6cce71971363e6f6850898b3363c65c442198b210825bbc5ed0cfd0b161628b770999383618c801d1c192fae32b82a317d539461518e4f81be0b12726c2a30cae1d6a601c0431805392e1b083f90879392606a81cf05a932be657854d0b8d2f660ea826517b20b22705cc6506ee382a681c1d51a0537b66f684cc890311e42404e47989a391668e85c484eb016413a4b8b87fe0dac59d8b8b18a31d1c096877918a20c423a8c4970ea139065a38311003a39023a8c75116fd390e1ac83b89c83008425481c899970a8c24a8cca9c7f05d40bb8e3d807a03e271dc653092633ba27ec4fd116938e6066810c9c6f19743444e35864608bc6b14e3383e215ea718cb890a1138be07581f905a938b670c8e2b808205e2714c21d0b41389e24782e906150e161c2857a9b87037c6e14e2186c23882712c45f081d388e2d888a08eef198c3bb4e21839e15ea70fc5530af536ae1d78daa9c3b19943bbc3af0b411cd634d875b0dfe1cd43bb82c3084b109412f85ca9c3712542844e1982ea05e4056808a9c2f125459948bd802600841c848bb89e613dc45e48b78546194417044fb86320c3418782bb013d13a6490849511ed138e27488bb09f6138a274c4e9116e385a04fc09f1c1d13a647288f709d222c245bc4df09ea22da70bc8bd09ba243a271c8ed09c622d270ac5510be2171a04fc09f04a1) (q (ReplayFast.packedGroup 6 0x368a41ac6430c8e14bc41a88ec8a5b3bf40c781ad0a593c86147818f1cfd2e9e5d3856c8a5b14b40544f1f93ea011c7854f1d91021a2c43f4f1b87b20f7c4f84f1987b227d2216c42d072d02ae1f983f501563c5e21a8c449e2b0f944fa4f138a96371a788c6450c86192441680e30fcd3c3e32188969e1b00ec5af4f0b8c8a191c5af4f098c8a190c3238f029dfb3bf433a85470a6211f2783c4f911f123ce27f88f29e0b1f6406f87c69e0723f448285a712013c064518693126d24ae34a892a9dff0a34145868891ff1a4c44f48f98c8a191c47f85ad0b6623e247fc6450c8e23ec2d488fe9dfb18b4318805500b213623f5c7eb0b4e1fba77dc7d301c6206277cc62f0c5a083c77bc60b0b3902ae05880ab07e93bd633282ee8a170ffc2854ef38bca156c2ec4ef18ab617fc2ec4c2f8c8e0c7c6174eef86b6144420a4cf78bde33da776c5ff0b353bae2f481f71a993ba60f685e90af137ae2918dea9a7f119c69f4abb832a2aea773c65d0bfe1672772c18302fe289a032c33d00c939ce33c867b02ed00de01b8e729dc700fc63d4ee1808a12fa66ac49719a93b7e2f28245061e0c2c31e80cf159e17723d0c261178a1bdc3d04edd8bce15fa76dc52509853b6623f88969daf19dc33a81749233246427089009ae3114c6b84d4b805a0d2420e8d4b00b93b56233860c8df30a2412b43b788ae0eda36ac52309891ad636d86b4835306a436a86f89da703140794ed18392093a767c50302993b360e48b729aab0f946aa4ecb8696113c1d14dfb812e02942444a9388aa37ea1c9c01107250c061548300945306640874a1d952628a450e4eaf8aea3aba374c1bb04b61ba2373ca6514be1b9c5314393803e0e4a764c3eb0a8d064606481909d8f00e407c4ec5816606ca761c45d06aa0ee2760c5851a661b943b985ba9d7f312c1d18ebd80123a660058782961f178474c429f853e2c3a75dc0c102193ae60cb810e9a8b037c6a24eb781c6338a75acbd700b93ace0238bc903f53ac622484729d5f011c0fd4ead862a0b521aec63b0a2e0d747124c6588be1032400c80118c93aae25184d89d53165c1f94ea7808e2a6a63ec42b18f9384602a8e110192008a752c18901722ed25edc04b17b53a8e14b84730e7e1bf2750c0b500a6066c5f34e9f850a02a274ec44f06960e82609c3e51825072e129824f0396175a549c11f02322a4a74dc5e50aaa07b42bc4e998aaa176274bc55b18b93a560ea8d749d2717043064e91822a044c51c4e8f854a1a6a746c2a10d35325e64b805c98b70c5c62d4c5d8bca3172196c18506591afe04286be99e7147c6794e2f863a38ba670c5e91af131c62f38c7094770c5c51d41e58bd2079266ec06b19b910fe0358ce0887b10fc33c843c9d1706847014e898072018a743c65d0c161a22742c0e317a13a0618d867e872301141c84e7f81722f32736c6890512380418780cf0299380e24a80db09621d545ca4d3f850632fa41fc68f107d0ade15c82b70cca34fc2a98e6d1a12380c45d4d3b8bb22cdc2d24a2f814228ba083c1071a750ece08383b309b139f610e82ee9cf7154c33282111bed39ce055808a9cd7155c1bd85769453047c0898a288b2b16543204e69892a12d20f2c55903ca15e26c3c0991b0d39960c481529cc705ec0bb80c31945397e02280f89ca70ae40a94e4f8632351a607c37b093a130a55dc19b06190bfe11982fe832306440854aa18062303a484c19101920422447c909111e246a54dc34f004528c65188aa11536288a518ca371462047c55d4a378226045451b4e4d86b610321d9c463076504fe09f81750316034a6ecce831bb223ba725c66511761902723c0cd0c8139062bc863d0aae156416a8e0d81ca008a6f4c2b10566008a45dc2b711752d960208b6491770ae401148b189f213fc45844fd917613f447b4d159a1a0b54158802299db34546764de58cce128c15c86409b2f1494596802301ce1302062c0c5018e19026cac5e50cfd319e04d80a5036530ce2938c668d7f149c61944ef837a1afa235c46b09dd364e18f85550bca09142ec8d93028e1a1c1874d939bea15542f282450bb21774230840d069e07b42be44ef86ca13bc5894d8f8bca0c7c6a3c5210cfd3476334889699db33b44404d1589f213b443c4cf5920a138448e4ced89c2222a00cc00f19da00623fec4f90a021ff2676ce05196a14bc04f84ed0a021a3c4374cb59c0a32c62978ca4900313e42768800994b13e427688358d1e21e238dc68b0d1e21c444484dd10fd027e64088348033003c5fe80191c0a14bc62740199c0a148400c863f0e2212fc38d8d1c8033006404f4c65900613844024c4f9cf2138427dc91d07df1a4c445400f89f6003c33483ef056a0bda5cfcb9f09b11ec641f8101110d006e2a68d14801f13ec00d86471c0a148418c8e0b0cfe17b43d88835001d20be2d485b3105d1ec67028859013e0ccc3d848358a420df423f8711098a1274290854702d22d5c21e46858d1636522b4c637097d13ee70285210036191c18c867f0bda1a1404f863f098212fc6328377086639ec27d409f9c0a148418c8859061615a412382890d1218dc25f8c6506ee027a2b4c5690f611a1670285210036191c18c867f0bda0fbc1988019194a0bda00cc3350666381429083190f6200645a3868502c62b9c262863706fa) (ReplayFast.packedGroup 6 0x32c064801f002e3054223844d08a6103c5378a6b0902134c605459580ce02f43768bc10d921aec09e845308a2140c53588dd14d90e8612b8d3504a1086e17680cd019600744ae8219043629ac111c5910b32190210dc95d019a032c00e82190b1e29d41cd8223044a285422f845914da29bc10d89088447257406680cb003a08642c78a75002e30540548223142a1b5c05a8a6e8447257406680cb003a08642c78a7508a616040648a5b00ce088c2fc869c8447005c60a80a902fe29741728cbf1211086e5358219043616041118a5f142a0e84539458f8b1e1652777cd35091e0c4a60ec58714e5088e111859e97bf00245ef8a5c982b29c40cc8a59031e046c52e4bdf823629c20e4c1c904ad2ee62ad85d30b391c8e12b841505f230720dbccad1429016602c80a9193a0a2c1408a6314c2299403481bd177208043c186e5036e1c8c1f08c1514de170c5ef8a6c995714446558eee99bf11941dc4197832e044265ec0b717d90f0614684650c190d1e534834707811b5e11185f514c900261128a7119be014c0048a6f0dae298c1448c3c8daf337c0048a6f0166014c36b80a317b91b5e530845b1e5639fa004cf4319be298453980b300a600245358465197a298c36b80a91e572fb40c6818914b2299c52d82db0dc11b5e66f8a6114e60a0c532861d045206f45348a5f1e5600d412d8bf70dae076a66fccdf1e8729c401d8a730166018c1f583e714de00245354cdf94e6298453a8a691e8629c41eb822919bd3d0e53986131921337e52f8f2b1d8132f623280b300a60a2465e4bb98b0e16145358bb914e901361428a6300d209fc532828d14ea0134226861919bd3d0617d813c9c8f032c7234ba997520172750ca6f05ca02d452e8a15024a29c2703c22914bd37360c0875e99271a945d78202967f0d5459f4b858f3a324a397c68714cd0e9e2338a74874300ac62040098166014c1d0800900160d2c5368dcd0e5e11841d3858714c20a3465e43a781661cac029844b074e131c2648a59031606445c28c0514b60a3453381850f0629821d0c3a11b9b29d43b78c91845629921d0c0b30e56112c39783a30742161c2648a6114b20a340c5846717091cbe05980530e5e2e942338c909a47187423a4c91831e02a4144828d14c629840de858704012fde12d82968783160c5348f2b0782323c6e685ba97cb117c7774b7380d2348a549c58908a62ef45e283a31457002c51545f58ede29ca234c3c91ae10c262148a92836f16145dd86e50e4617d42e085c314da11a446e40078c26013c0db80070016000c0de8a63050e094412b825906120a5c52d86f7177a1aa4647805d14d6285402c828708c6066c7508c9d14de02cc2268e6702fe29722fac6130b0a17d22fbc6130b0a09a40348067000e298c52d8b6704020c2414382590dca094c39185c10bed09a602787830d82353c5cd81b7037a1d7452f825914c617dc1348c8716e617041838b4688d305f4048850f08d22f7c1728a5d02fe2f925efc45d00b2184c2c28c9d14c606f45dd8b670dca2ebc12d87230d4a297c2fb85c11b5210a45348c3b04522852287c09114de1dbc535850f17bd2f9628a8a5a97bf0d5422e861311be105420b85c108e6305439ec75d0e79143e537876f14d60d5402c8585012205f44ae851514b6060c52c84d70a22143c761810b021e004416b8e4b0406156c372835d0e7e105c5ef476f97ca0a6430c858308961dbc3be85fa8edf18642c183c70ede1a3c2df4be58b06186422586f30e6617ea484ca650c32112c1e48a7312121cbc3558be1191d24262c1875d0bf51cae1e28a70879729c41e58a728bf30f34538413b82fa242452e8bf7003e02f406580c91e82043c52d8a65098e061453384d3192229ac53886870132026c05982e5078a29d419d8a150c3214bc29b82f9036205547038527081a29b474e872b0e5e2ef4363875d0e7604ec2fc83ff17c924260bf890914b53d064848a5b02fa05fc0c2810f14ba299c05b8c909e7f28ac53547818c22184c5378a6505021e020d4cb4d067a06040d448b1863e01e40bd43c38786291c1e48b1287870ef41e18a5089fb13f428088b09e7b13e427f88f095230474091812515213cd618b8f349df73bec4404bc98a4e10ea559cab317913cee50989ff0b12274279cc047072d10b602086450c8e10b2758c04501f510b61a7842c979310647584a018c8a191c0098bc89397272c2c285871401272e4e9858313951ade35b84729e6f10ac6d44f0b80823c2a79acb6103260c2a634c49518d2141a744c0b51d113cce1ce8497099533662a88cd89e63124c26f84b09e5f125406d84b0992f012c64b4e4587fe39142834b3d8bd62cf2213c06f084d2eae2278baa9e5b08942d04d5f8c72357a3b9c7730dc93cae52f856b14d13ca628c85169ddb19742ad8eec98d7179c6354c29873230a422042bf8042007c15f4f278bce15da51fc523070e28fc6384de78cba379a51dc245062e28ec792c279015e0222791c31b03d209ca78fc36b0c4520ae4ac882b14153bf634988189b6b190c3238649106e037c482482f87920f5441748858d16205a41ac62f0c5a0ebc6da482f9e3e27fa415c3c913fd20a641788290b5a20aa102c1b90409209e34788848e031c043864823906a037c321864909e613e4411852f104d20d641a86470c86)))) (q (q (ReplayFast.packedGroup 6 0x5e00b8a72816b06e4015805d03b61b6c3554017802e02d460a85850b0e29d4535828304e90816102813d80562ea205ac0b50012285402a8cac816b005c05a8a750012285410d8a6b08a604f210dc009043d04f61e78696816b30541418b5280133244114828f14ea014c10d8a6f016a305419684570152297c09e8a730c26002452e8585037208045b38bc504b61bdc5318bd5050e299a147c053043629bc05a8c15065a115c054829100122974003828d05120a3c5308a6314ce0cf41148a5f0dce1ba43c282d705b6042452c432d843629bc05a800914ba014c60a8a6b065a0d1c53a845b01520a34144828f14c2298c5338bbb178a1bdc38f8e06868f29ac10d8a6f14e6184c11483eb068d0cb605a8a7300a630542c3858314c229d41468bcc843704f45398007182a2f7c52c832d0742086c53543a188960f1c2c38d230e762ef45e28c16865b002452e854114e10cae53584670bea29d2172c22108c6299417283b909ae32b2172c34d14d200b41aa8a6d14e20f7c559861d14e50b76176810885b315542be4281987e29b213fc007182a086a13ec5e504f509a61e78c8e8473305402b8e9f14c61a9439980a917c60a345328a750c26114464f421f942a001c60a8cad0437135c085413b85ae04ea0bfcc1d02fd06de0c3872e82ff312c75e83a8827b0894530409380ba000c0ff4007800e016652c8bdf036d005e1108a60800f007c02c8a7502fe001c3768a6a800f001c02c8a75051a29841448a63037a005c60e8200802f001c02c8a75051a298402780c914b60a3c533828914c60bec0de8017014e019c05e801f0dbe2f145e086c7177e08e409e844f0b82024a0bfc00700b229d41468a610512298c0de828f14ce029c0648a5b019a032c4ae85810b1a29ac19586cb04010166003805914ca09f413f8a6314c205fc36f821b0b022eea10dc17f0dbe001c02c8a6504fe298413e8a63037a3cfc00380c90196029c00f84d3077105fe0648a5b000e0164532828114ce09f453182fb04fe29840de8017014e02f400f8bc10d8e08e409e85c10b86024e281841514d9016602c8a610126285402580c914b6001c1458a67050a298c04c80bd182a083c35d8b6902aa29c409281af14b9024e0648a5b000e0164530828b14ce0a1453182fb14ce002452e833d0dd2087c52f4059982a0164226845308a21aec5378a6b14da160426b8c13167e29a450a8a7318761a945d7820305ae043a02cc04f002e032452d80670d821bec02c8a67012628540048a5d17aa184c5394093802e013c0648a5b00ce2efc00380a7003e024c53585f91525024e26b83b9076216041dd86b880b317dc5394017800e029c04c80c914b6005c048817f030a29745338c0500120a2c53a8a1514c2016453585f91ae1016660a805914e5001e00f8017182a086c53082dd01520cb453a800714da0e84535809314ba02e465e8a6504d2135c1d883bb0a1e29ca134c017182a0b74054809314ba0b941968a75197a299430c844d05b2299c10d8a610192296c03383a304d1024e0038a6d065a29d410d80930d76166421fc55b1dcd024e0648a5b02fe0e8c0038a6d065a29d416e821b14c2013c03380bd003e007404986c10d921d745b985fd14c6170439143a3874229ac0038a6d0192032c2c0869c87430cb453a8017182a0b74054821b14c2032452d858908a60e82003c32d14ea005c60a82dd0152086c53080c914b611440038a6b0b120e861d18a5d02fe0e821d1c00905ca1cac6b88a14800f0cb453a8451182a0b7416c8a670436298402780c914b60334065801f12ba0e8c1dc83b10b0219741dd86410ab629cc3c0843f0bf605fc3be8a5d178a32f4100800714c90e8e06480cb09a50e861e58ebe865b0b6439742dd888e086c53080c914b60b740bf8a5d08ce118c22c800914ea29ac5378a150b121cac34b42dd888e086c530804f0192296c03386c1177e2e945de846714ea0b7422e845514d629bc2c48a2b088e1cac1d142dd8192296c033844704362984027846714ea2efc5de8a6d08c629ac2c4834b07960e8a16cc59508ce1b5c36485950192296c191821b14c20334065801d12ba0b642c0858d14d60cac16e8a628657061405e801f037a0bec5b98bbb027a113c36f850314da2f0420a85c104710b762ff83a085b31b5c36485950192296c0c283230436298406680cb017a007c00e85cf05b229b439683a116ae298c2818f4085b3007c2ca80c914b6061410d8a61009e032c06685cf0dae1c843648323017a00744ae84ef0742298c34082fb16d20cb4320813d06560b7416c85490a0a1d6c367834102c113be027895d0b821a0432085d109dd1cb602785c10ba613be2778a628b9f25743768a6b0b9e113c53646ed89ae337a36bc5950192296c0c2821b14c2013c03380cd0196257404986d7089611245358a6d09ae163476146d78192296c0c28067043629840278093002e30542238ea10151173e30685cf0d0219022caca750192296c0c2821b14c2013c03385950d762efc5de86d7098e135c53585891d320ea236bc6bb003e30945358a29043629842c480c914b6019c0c2872c8d77032c064845308a229ac536869d89a63b0a2cac65d0b0229d40648a5b030a0c8c10d8a61009e0334065801d12ba19042ad83a114c606f417d85950472170c5368b730b33) (q (ReplayFast.packedGroup 6 0x203640688110b4e202a463cd3f0d11231631f849d093e39bc04a48c186d636c416d45ab892e04cc2d548bd863e1f4c34987ee90cf0cdc743481f81fa1314368c49f01e51a566f5863b18e1196e12185630399069618f852f0f8a230432d8de30a5e1f1429b865b118222f418b869510ce19f40d286d101aa207a368c921095704cc5e886ff0e0e1c4c3688b6306822e520d2c921026612ac0718e850dfe1c1c5c486d103491a5634a88c18f8a14bc460865b113123063e2865b0d2222a245fc1331d0a386c37f48bd8a5e0c6c45e8d7e9157068c45548bd863614bc6c048ab89e6380a13ac67d0cf609d2284c195029d13a62978896834b069449084e90a11207e63988f68f8b14bc68e47b78fa2036440b4793823628623c8cc3504e103ee00f801501f51e2678280db01b220823c2c0d31aad1e065518e9115791df63be8ae10c262baa3bec61d0c222b8a3b7c92d09e624123b6c22505dd1d7e31c86330c7e07223aec68d0d1624320a5c14b0a2d033e06781508bbf156c2ef475b862e3b7a35cc18f17b9165e2f38c328033159c00c400f8ace003a1e7c5eb0d71014e02983ce8783165c1e0405986360162399c5231ce107160e28eae8e6323e4784472f804e017222ac45518f9015e02b8e9e874705a41d143a582c60e92396c5e118411cae0588f168e471474262472189c22382376c3331cd91ba618e8e408dcf113473346e5822e28da36fc71b189d0d5e1a68357098511962eb85dd08ca35b236dc0ad18891b5e07980f7008a31fa1e1c51f0a8d05fe0bf83c3079a0f141df8a4482ff05fc36b83d907a2292a36bcb0b07be290a0bfc17f16191b3628f85e708fe0dfc21d46cb864a1af2364c5eb1a4d1b061fb8bff07e91af6154878a8d77154c63846b986fe35e234ec4f50f211a5e2f58c628bfb191c64145f986d6124c06d8d0682ff05fc58c45f7853e2ca418545df8bfe30e42ef85e5166d17d629184be8be70bc407b41b3816e06ca2e8c4d901822e7a2e7c24d03990a7e1458218837b06f414f45c5826606841928b950d9a0c022d5c3ff166617122ccc5e31a4d0b662f082d88b2b0aa43c4458983aa1d8c5c885859ad215ba2a0c8ab11660d9c466450f843e15945be801301e514162a586530c5513be1bf8edc89ab16a463c414b832a052a269c35907611286009801d01e911a61458c1a88cf02646e24447803a008445e8c6b0729108607580e51aad101e0228c1888070b4c65143cf8166344a1e5c76d1d3901ae0358baa878f031c25041f7863607dc68a43a9818605321d3c03d1b650e96061818902990e8e05683a1807a02221c2c5dd04f21184696400980122a541a985b70b6224ba1a9ca95126a159c54a85aa868f1e3c2bd432d8bca091418b82788657346c33742e781d60012172c31b1bd20b5216ec57b0afe18f433d82d485b70dac2b6429187122d12147c55307090a0e14e822c85030ebc13fc2110b3d09d62228441069e105211cc7b70615087e00f801501e5086e10d80db01be1f1210dc7d701b2207a0e1c4e7038613e427f88e4842f015c1468dba83ff13e447941db8fde036441b41c389ce243c27384f311d906fe15a8e52836f19146a4417f87860f54526415b87fe108466a413b81c6350425b41118c923a02084c37d0da9025618e8c5e8123137c6d640698bca09142ee4065880e308a02cc1f501e20b52026c5e903da3532005c15b00c9002645f88c71182232a003c4030bc630e2002c2af1d59000e02c8069009a02445308069098e000c3528729175e0f2c60e820100160e92001c007182a04240048a1500d2000c04a800712ba199c26a8a71079a2fd402e8a5f005a00140e18b8514d102460038c1505b901a60038c15021501561a683b0809b135c5354017805a0f5402e4005800e305417381088007002450a8cad000609fc5354003800e3054002809100b2000c263810a800b01345308c1d0012076c50a400380b20154002844f000629b2002c04d02fe2982001c00314de002450a8c15176a17e40268a61001228546b88a7514e60a242c38a6317761b945d787310d4a2f841d240038736005c0268a610012285460a846906560f242258a750d2e16040028a63051202a402a8a59036e000c03582808007012c5df8bdb0d7a2f14001810103fd00160268a61001228542348a750e5e013453081bd00d2112c0048a150792012c0038c15000a2efc35e8bc5098e07fc16d810b14b100162258009142a0f240268a61000e30540c38a59022207fc3728baf0d4a0174002810b098e30b2088c18702762962026c0170522002450a821b051a29d410f8a6f009a2424535404d809a086c1468a75002e087c537828b14ce0a145318009142a29cc1f08235041e297c1cc81be809b086c1468a75002e087c537828b14ce002450a8007182a17d453582e50b020ebc10b811114b2061c026423580d2012c015825b0376017435286ab178e1bec11b823517ee0a5419385f30ebd087e10d828514c60a3453a8017001228545398613043a297c3c98bf70b82170c37b8a6d0d520c2461d8a68837f06fc0048a1504360a14531828d14ea029c02b800714da170c11c8c3b14d2011c011834d06a629ac2ef83cf0b06083c462421b843629bc02b8c1517cd086e02b8017182a29cc054846314d61dbc1d34017802e29920edc5f90d2d) (ReplayFast.packedGroup 6 0x16e44444d2d8c0a1032487c68b0d1e243a258c21b0fee12c2693c5531a7a0d346fb42e985d208b2691c66105de083460b43b389460eca616c37b18590e1e1c38f269a270e046894d0783e2341a684cc611a1212fa68acb1b097d344e07e8c611a13127447ac49f1a1113fe27c84ff11e929066848bc1170a0d4415a8a409a1307cc0f0802298c315ec2bf863b18c1341e2bd82dd1777155c2ac853a814f0264053848a842b154c3328e1f071a0dec10a8bba985b154c1c68bba83ef14ec0fb46678182030c61645db8d820fd404d85da8767199c1d948e789da13e447348e989f213b447445db9d86119228dc5190cfd145e22f814a8a1f143c76941cb8396176a0a5c49b0a36052c0618516997b2c6c3204bbb8c8e2c6c5dd48f187060fdc01c84c489cb13944784cad866e02a25e6c0c505a920d60c88d5a8a7703c4656435d9dc21302140c1911aa109fe0cd80a8820f32742d485b319be0d7464e85b7154631ac31d8211075e357c1408835020e09fc305853b179a02a402f8da707e602ec65e435d993a16a42d9835d19bf1a3c450435d86ba32742d9868f05e2205a0a8c0c302a10d7664e85b31a1232742db866912ba32742d98d1d19be0b040aa82110cca341c1ae868f0f6e224424b88671566327c60d885c9a0f16cc10886650d1e21fc6a18d0710b93426347888899bf32742d98cdf197d341e4338ab3193d337e68e8c9d0b6e19a44ae8867192133063478816997f1a3c3e84cbd808e08b260dcc1b17a132b60748022993f0ad419882ef0a6a06440858313003a34da1aec5190c8e320463b86d7018603142ad835c993b1a2c64ac68f113932464848c7d8a6a11f263cc2b5063237cc198814583220bba069c14501a531d6305860901510a0e030828284ff0eb4304827e98d7084470e43c7878e377a630c679097d317e06180f498bb1c2c45b4c4b918a1302624c495198e2f4261ec31f010a149c0bb41118a3e0442301c6010c0602a222ec6011a5e117461c4303855208cc1814c33856a06640ca8c2d9dde0bba3d3cd8d05dd0e4e1c987a6984708cc6c14c2185461352181c3ff092e04cc181850c983b03bc4628ae6983704cc72e4c179daa1a22602c5e311991ef658d84c083eb17fc60241e38636130c3de849f093a07d40f18022982b0a6c14e80a8982708ec1384c059aa60ec4776418b8316043a052c09b014a06ba5ffcbdf0d1129ce29a815282f329cc0bc4bb381522ccc5d9890897d311ec4844ae18a962b82162c65705892b1618f8ac4812b07a404a4be78326384a5f1c0a50c192f8625082d49213148458540af815e02323d3c7a712112f7e3d38d6e894b1e9c25247858f4e1e12462c7a71189231e3d388c688cb1e9c2324bdd8f4e3c820fbc7a703ed0d1e3d3834685cb1e9c17244478f4e111a1e3c7a7078d2f5e3d38d56979b1e9c73b44218f4e10825c2c7a717092f063d38ea697771e9c725478f8f4e1e3a296c7a70a592ed63d38e7e975b1e9c75246e98f4e1ba254dc7a715352eae3d38d96974b1e9c6f4447b8f4e11ea5cfc7a71a2922ee3d388ba89031e9c2404b958f4e39ba5c9c7a71ab12e063d38c6a96f71e9c6844b738f4e344a5b4c7a7197d2d9e3d38c9c96a71e9c64a4b3f8f4e3122599c7a718c12cbe3d38c3c965b1e9c5f441e78f4e079a054c7a7015111f63d3847c80471e9c0114b1b8f4e2cb2088c5eb02212c662c98c5c96171e9c5bd46978d2e166400c4aeb8e820aa434d478d8a9a1d2415486570f192b8e1548cee901f152c329880e95c30aa435e86570d450bae1758eb88c4b189440a4ad384ae1be41438688959f156c69d471786462a52180c1331e5e1c5c1804ac58bd6021413c4ab3842210fa17ec54d07fe12541b589211b5a33bc3a382fd1b312a8e5fe895c8bbf3bb421f88df0bbd2a5632e8b1a8e3b194c2a5871c91871a2c459403f811e341401f82d8916b07545d6484d916a21344614a938c82164e3d3859294eb17fc74b4a739cca05ea1bbc3770be909b61d1816901e609b407b4a718f4e03ac7064a6f8182042a536ce4702151ef63de82d494d703bc04a863f0981298e53182d494d308cc562426780de099a162c10105460b12533c4e116dd299632285e10cfd298e31f8ae694c3146c63a4a5f8a0610323dec63f09851e9e5fe87a70f7929760778a3694b705d466081708f5b0c7c04285eb04f51e9e34787a717fa1a2c3d64a5981aa13122b6c54b0b4e15b2526c24d0621292e0228e2a9487126c5984a418bae17741448ed08ebf0a1c3af4a3d86fe3c9a068c0d11c3128de29284c49457036c798486190da16d44304a1980de000a50ac5e71a9925764ae88710d1621ca4aec68f0d26232a497c6410a23144422f8e4c8e7b227c34989348bf711d439e844d0c3217ea490c3ff1ba9243e43f88a5112221d43e880db07fe31a2486c68b1139242659684c290f7125c43d44a7803e2b3a252c641094e1294011432590b622a4192886c91f31a3c34588748f0b18ec3c24475889a186423a418f831e151a47bc4bb16a123ce2a885f11c8915f65c08eb10af91186034846118b9136e597892d123a136c48246118c22290430c8a528c2318443098a3c91cb17942b182430bb11e8e18b82450f4508e611c831282930524069c4a701a504e6033813891c32f5c61d48dd972619ba466c64715a5))) (q (ReplayFast.packedGroup 6 0x22b4420888919a21f42327c84f0c9e024464a88ad0d1e2104452888910ba153424982a90f6915a668e868b0f8a193c32e80910fae1a3c44e88a5111213b433787970ec61dd42b447d78c9e0244294868f113a2104452885d111222442a682a909da125c3da47bd97ae32f23a7c1df03de0b4c3de47079a361404456868f113a344440a466b822a2b5a2fdc63f0e6617ea331c0ef1895101e15786491832101c0f780048bf70ac429d8291174909562a381c284a7123c12a82530abe07e22e8c87b10f115a615783150c92336c2a681cf000a34340788bd70c822c6c10581cd1cc21672259c023172a12ca1b9c38306e614ec58d8ae68967082c0e68b390b39034633c8641018a0342120c20b04810f1e1d786631cea0f1a16fcdb90c810246345809083f3197477b40919a3a02440fc80cd183a12c2048cd1d115a14bc48380910d1e06fe16f8816812307e4324884f0a42346c0df868f0fc2024444e88a51112153434b8493020221742ca874f0999024634787e11a36227443a88890122124c0808cfe837f34740df852f0d1e21fc34780cd102e210416fce57111106fe0fc81bf0d1e19b4456852f019a21041ae8e2f03e2222408082de86bb18f415882b316f638ca16fc889019a210418e82d501aa03941a38361096507e60df835d0ad217442b4866b0d1e0d740df80cd0cd207c444b88410fa2229443f80db03f222842a8852f1112334c24981010e8e1d0434d8aef0ef21c2c15485830b0e21742e38e3505bd07e634787d110fe036c27788750c92154c77581f91c3e1974659808f00de236406280028ba30e0468345698d1e1f843e8866b0cda1a3c34685d106ba06fc1dd80cd1a3a147444e88a50dae14bc2b485330a5216a42a686c11112151c448810108ce2da424b87ff15aa2b24361812d0bf621746ad868715b11b5e44e85a911411b060868ebb093e2b9a350c9130b52245a2e8c0cd1a3a1a3c3e8887f108233443ea428f87560fca0fcc1f9051d167e06684b18cd20bda1aec68b19821a2c2e88d1d096206fc2cf851d1a26215c3f2866d0a8e067406c8ce30e0e1a841ae85330d82016c09545d19a3a06fc25880cd0b3e14744788d13103e0df41b985d11c4a1b5c68d8b70848309040e647c991862c6a258c68b0962033468e87d70f92395c29787da896322b468e89070cda14bc75b87070e9214a42584907819a1a3c42048eb83e60a3a427c4ed09f223aa3f4c22918c11d7661a8cb68b3f06fc3ae8d1d1a261d742cf8d1c8fcb1fa42d487e48ebb1a2c347887f102e1d74297866d0d1e1f843e88eb701c61c1c3a48f31171a14a448347e1819a21023aec0cd0cd21a343368da3109e20943f08eb701c61c1c3a48b8d1e62247c29b875c90af033442985a910ad1b5e24d8f2918ee030c36b459f837e15a4294847f0d16033429785b116e115a628e852f0a6a11f43058e87051615a42cf863b1aaa03f25b8c0cd0d1e21d444e8817114a210444888890a9a0a8c24b8b6f87fe309a425c8fb09be244a327c64f0ca2212a5b6cbc3093a03f25b0ca4316c1230e12088c2951b1a3c6764a6b86fa11122b4c59f0b3a35542b44a418ad63b02287c3f507ee0eac1cb4499986a08b21aec6470cbe1264639835d0a1d16de24984f18aa20ffc2db44e589e213922d8c64d0b6107fe0ff85a91e79243e6d4830907e5052615e8148919b0e0c1b98ba48ba3198c1d784990ba231ca461c20b1a7121261548cf08b730ac45f045b78552308a2d8c64f0ca221221c3c06f121d06fe2db85b10b72337c0df85b6842b0e341bd802283cf14940778c0f14d6130424f81e6837f085402681be857317ac46642158cda347410a80cd0cd20ae460e82f6857308540df82b91a3a14742dc868f1966229443a87d10a6614a4684806f0822224468283ff15190ae62a98386842b085402682b911860ae42dc88ac85730ae42db490f81b6000a173c6450bce2cd215cc2b9042a07c468e8215057216e43228e1f1a9a19e433d85e716da1a3c659865d121e290450a82af05ce30aa520ca4b1c5a0b3c6154a158a5229ca487c8751a0a1f4403788d98fa2036c001804501e918260f88a1485730ae42dbc66912b90ae610a80cd0b7216dc15c85b919810ae627a85b9042a154c06686690d1e225c42082a30c12073c69287070e920ae45b7852f1a5d18262908e1f1a9a0d8433d85e719920354716812d0a5e22242498b6f0a521d0471888908b6f330427a85530d1e21043e882a301c6332415cc36106ca3c9c43a42b781ee000a10acaa3037f16dc2dc8c94820f0d9446c40cd820e03340df8d131a3906fe2bb80cd020e06fc0f081f31636154c6168b70837f041c06687c5042a15da066c7c50cc2041c32281bf0aaa17846ae872d1dd237840f882b705721904066890f1cf90ade2f085550c8a29020dfc2f10f8a243c68e8535056e1f143308689182e14a4144820d037e37743e28608837f06440df82ee921f0cc430441b7863e06da304c68b0d1e21fc44488171a8621722bbc6690d1e1a2c711895c87631a3c42e437986f23c9a15bc2f1020e37e433082110aa61f143228d1d0a6a29b41d882b70d0e3bd21d8c1070aa6198468e86450f8a08446fc860b193e182469e804d0cd2134c1d88d270dbe0ae400a8d9b0aee3c9c29486790cf629cc70c890e997f1a2c65f4d2f90de) (q (ReplayFast.packedGroup 6 0x572555c21d087d069e0d381a10fc52aa61be8a5c953b2e3425b836b11a52a4e5a38a71075129ee68680f10a762a4a0c9c31103260ea20d1c1a30fa529c6051825103251e46022803d0369157e11587908483157c1204a578cf219ec260863f05a9294e2ad8c99166e16720c9c30b03260c42528ca710b9f156c2e7484f909e33d2524c39917f6175a522c51d03c528fe2f28f2284fb0c6c13e4433886617b22e7c20b0b9d289660580a0860321b43f7885b120a0c0449348d991fa248c43487e71d16227a1eec3dd11b22892235c46b06ca2c4a51dc06107d628be0c781af0a8d0926124847c923f03c4478491981e234523f2c38d0fc9245e0f88d5c922721a4119880a920f0d645ad8e42812f025c0bc48fb8d2633d204bc08b012e054a2a0ce890a8d041e2a081068a2f07a428b435f8c7e0d7a47bc64917e51f262ae87c886cf3c94139436586ce23f41b2836911b50d9e1b38369119d06d623f85e30369068e0d181a1113123c658d837291d7216c080891c8bf3204447189050fde24d42fc891c915702a423e83ad07e91ff6482892717d624d23d0c36b12091e063f78905124e21b4455892c8ef7241442d893510da249c49b89390cd7195417e41c984e209ec2f281c8820f041c47d43b3803e0eca2a1c80b0b6a2042244cb1f0f42295a0bfc38f02fd02ee2a380bb08b21222246cab70cd629521eec781023e046454e43d38ef630243fe83d307c60f5c1ee8a44814328bc050854309192296243838f114923a6474811500062aac12e8aa891d329ec561825d158d1ff61e987fd07b20f4452947fd94920f7c58a44f78ffa13dc4014395803e0e522bdc57b05ba15642ab8a70914b2a8c1e9c8a511d20f4c1ea8a5491d329441ed8b2091b33a4451948c3874a0ea46fd8546913b2c5c517889d14a914ee31f849d0a760b52460c4870ef511ae59288e3120a11ac496483585d620d2127c289049d05fe0bf8aa2914b2c5c58983e1148d03d600f801501e922761ea8c0b16410b7e32480d5059e0b7a44ac649055e1292443c5f10b1521f6408869110111236050848c8c23184452b47a187922c8a0dcc1b90f4208021afc63d06bd21ee1b48db11a2d1b0e3ec88fd10c6211c477854d0cae3a0c36148798b4e152c46048718f1e22ec68c483f839e0992043cb99010e120c2a3483b851a1a2237cc5511d1d189626f86248d3b19146a3432990fe21c443a869d11210c1e31c86f9060e1a22082c329020a0b8a2e8c8830ba119c628e810919021c441be847f093a063c2a3867116ae10f2007c68f001d198e2928662801f003c27687ff8cd21a2c27488888fd321fc31288748fcb0dec5d247cd81da039c3c747b18d1e1a2c420469796fa3692268c669018f351c44b400f8f8a1a5c00785b1018e1344048866f0d1e1e543a685b110fa1ec4443849309991a5e06384d1107e20cc0488651054619bc3cb868f0ffd031e34780c68b2b17a42bc863d0d2d13be2338b3e837f07c427740c78d16210433480c7001e0bda063c68b1112024441d866f0f2a1e5c3a1868b09a206fc43f84931e62035445085511456165442e87cd000a031c0f8889c8f9b0c7418a87cc837f1a2c0df887e8d2f38bc37444d18d0a1a2c34788410fd202443f285b10cde1e543a6868b0d1e19a434b895d1142134444446978cd21a5c44b47e98d161a3c42080910fca1fa2268c101073a13423f4c5b10cde1e543a687970ec61a2c3478d1d0fd20d84311889c8fd303f4248868b0d1e2dd4444469787021fa45b640cb821a043c065813e8aff31c45dd8a3e83ef17a473581e50afe0e340fb432f865e30ca22fc5270d2d0d6e22f835a905f0eec417475f86f22e021a8c35111ed1ae605c86b886f3155c1bc4307860e1d7a399c49d0e650e161c285d88db3009c36c406b80a201aa376c0a30dd9111e009844686b70d6c655482f87c220ba40fc5e51475205647489188fff351443e47e5801e12c23f0c68f0d1622742c48cb28fb71a2c66040c78a9a031a1c8c68d1129031e2498e8d1c91003e007831b018e17ac3ed435d8bd601f46bb428f960a2bfc0d48ae4818f003c0f4835d000a0abc06384210722090453883ab08420abc324865d0b421e7414747c986be18dc2d0470784160732063c391001e0c6c0f487c906ba001415786490cd2225c32e804d0a662aec700847d01520a74030822d018e03d402283f6818f031c5f7870687231f24007804d07211f2600781e906ba0014157831b0c9234340788bd70f921974320425784f6095c13c4517958a1eb412bc29b04ad052e0a58517081d1f6e32487d78cd21ef659a88968e0f088c1f8464f8d161a3c68d88ad10ea189444e428f841608941478a708ad31e74259c045072d0f1e599817487232a8c048868b0e0d0dd632e87bc86bb003c02682f11a3a14bc34587d6842b12ec5c9400f8cba003c0f88d4d0bce154c719864906ba0854157800504a719043ce84bb072108561ae865d001e07c46a6867b0aa638cc048866904a61f14693820b0442085436f8afd15e62c0c12d8cb2842b343410a435d8cba003c0f885531c661924475838106ea0d741578005078e19040628e0b09510d76007865d0aa638cc1ba88eb03e2353433d864906ba2f34259437386e603f2007c2f10d161f142b4884f0c9e1f6c0078c948fb71a2c3e285690d1e) (ReplayFast.packedGroup 6 0x320c0d88300839312640e441b184560a743f487d71461069e0048aa3071e1b7c1b28b1680a7064c05283a5061a2d4c029822c82a30c54157800516d6077c538822903de20d463b812d05ea0bc403b814d003e104c45281a10362069c181837302a201bc3e587dd0fc61d443ef437391aa2114468875111a50c0e3f98805100e1d4440441a1963614741b9839282a3000c50b811514ed02be3fd87d3108621dc445885f11260c0c453408d85ea01dc057815101aa02340d08347874222a2046c0af02a20bc4169808d1aba0b7603b82f505e23aec16782d10eba03d42508413114a2a4c124c6930601054603b82f505e20234057824902a2068634987ef034217e2124c1f105ba0d840028d5d05ea01dc05782f1011a0544349893910b624dc48e890519ea21b42a8865509262b8a0a8c7fb0fa621dc1c38880815f0bd432480af05a2054442982f5015e03c407482cf05a20b4c32485c50f1e0d1c25e84bb0702190444b85290491171603b82f502a202bc1788ebb011a341c1bd814b0af237bc34988a482a30bd444b852905e202bc168851d05a6357407882cf011a0bd403b81510326093447886d70493230c629415181aa054417287e5049211be2d38693114509263f3889f10aa248c2e28868815f1ed429482f505e211bc3da80af0c9217b4641831500ee09242bcc93911c6216c48e88110fde249c181886c849319243da846f015e17b4641831500ee0bd42bc86930fa6229c45188771116224c42f854d0be216aa0a4c00502922e52067cdd70b4e24ac45140af98ee147423782f5015e00245738723070623c431d851114761d3c29a8a570bb609242ee40af85e2023417a8077015e238c45488eb10221fbc0d0806f1502062c53e40af8a3a0bc404688f3015e1d3c00240af80ee0bd448682d5019e1f92046cdbf015e1b74046808f045a02640098218921b14743a748f380ee0bd418a85090fcb1a4c3fd87d310ee224c42f813300de29fa2bcc2f500ee23fa237c1f105ba1f940f882d50cf619f4237857891cb216411e847d161513ce47e84f31251233663e8254874f0e8c1d385469197305c19dc53506752326595870c918314a454948ad8dbe238c465890511d63952452c7fb0fa6210c45388771116224c037810107fe29e2429c5ed10a5226e1c786df155e291c08f811515ca062c565487996722e84344466b8a4214bc29481b7189e19aa3ebc69319d919ae3bd87d70d26210c42f88a7114621dc44588930cd622023bdc8e30ef624723ebc8fd11b6248c49989311bb623ca3e8c33b182d14f6633853c8f6b0bd444b475d8a52225a36bc005055e192453d44d19b4222a2252c521112d0b963f7886d05ca22a2180c32519ea0c0222ec6930743227c67688a310ee21e444043558d261fbc43682e590b6171449342878362070c518408390221a4c3fd4077850e0bc400783a10bfe23942ad865d0bca0c6c0f4864900ee354c21f822104f6020c17280c5004501de14382f1001e17941d08a4f0cba29d40f4843f1dda11742ef835500af015c110827c80af17fc472855b0cba192402b82cf007a129202bc5ff1de60b9403b853900ad0e86324828705e2003c2f2831b0fae0a1c1788649001e179418d84d1050e0bc400781e90fa20e8428dc81f007a0cb21d0cd1d0a5e226c652828705e2192400785e50636146c3e887b503d21d7414e83a104f208bc42886d691370a1c178800f0bca0c6c334864910a7320c44b47d18f8a226c3e8828703d20c6c16a82b30f6a0bc4334875d04560a7442981c3114a0fdc1f984570915214e31e800f0a52214c1b3c5e506ce17742ec80151a59226e14381e906360b5415987b505e2003c2f2875d04560a7462282790f8a214e08686390fd20f74428c68f0b491fa60528b73118d1f4614387d1148a34723eaca1d153e28d408a8ab88fa30a1c0f482f106360b5400785e5119a2a8c31e8a490eba08ac53188c08ebb0a1c178800f0bca0c6c0f4827b0eba28fa3dac28705e2003c0f48d5c850f0bc414381f10e2b357400746d786561e5c38a868b0d1e1ec41d888910fa20aa45c3409d8f3a0272050c0a115450ec634583b08b9f19742ff855b0b3a17fc32e84690d1116c642985ad10a1169636b85b30b5a226a143c2870b27347429dc52f09db1a2c34784ed11110a1e68e852905e2164c00782870b4a0abc18a86490cba156c55585cf0a7619022d2c2f10d1e14bc2d8868b0ffe1ec444886d7092e04041958cfd0f290a1e178852f0a52327400787b50cba17fc2ad8e370a6a0cec23482870b4a326c67c47b58d1e1ed4345885c8f6b16c434588411122228436b88890552125c2a587b48f6719742ff8a528b270bc400786690b26347464e87b3196a003c3458d1b0d1e1fa436b85290bbd1ece00786690bc61ecc3ea852f15191f56345800f0b8222b434787d10faa16a436b8d1f0cba294a3eac32b0f2e1d0c51587d48b27225c65888970c920c545628c9d0b2600145558ac88b2732744648649062a225c5628ac901d703ac072859305a60abc324865d0bfe2b0c52848c98c920c5444b8ac5119200145558cb50d1e2b1c48648c9912e14a464e8649112e03d415788c9196a192418a8ac515931a3c56348c98cba156c29788c8958f1a2c68d86d70fd12b162f18b348ac3158432e85ff15870d642cd415d8342))))) (q (q (q (ReplayFast.packedGroup 6 0x14a404b8ddb06e60d9c09f86931086228c125888a827f24dc192885b15c22472089c0d3003e043418e82e70c922cd42938077021e0a8431c82b1056614a4514887902f2025c6ed8373010210bc21c802306be0e6c1b3813f19ea044a09fc6931086228c45386550a96169c4434113902223ac5348938821f007c0868527063a23da069c01f021a149c18e864901de23140f387330bf60a445cf8b9501a62fcc08940d380ee007c08682f103ce03bc4628291063a1ccc5cf85270bf62e5409f8aa915460d4c1da810f0492034c0d14097812e22021b9c89f10d224c447e885503ca24cc6ed8655055236121b3c85f0d2621b21aac7690e921a4c172803683471a4c0d14347803e17ac3de4311914e1fb443589251d16240a086c4e9021a07c417880770622007c08682eb8a461d3a124c937123a0c940df839d05d62c22086c8970a5e043412482f100ee0c4644b8529060205fc34988431146217c440888305ca0b4601b86550a962baa124c4e9003e1924124810905a2225c562867084931d740868aa300ee0bc40d182490d261342124c2f10d8201dc0868aa3034600246458693037d068e44584eb034506fe4758937123a0e7456841a3913e210c451888b10be224c32a854b02020e741548ba2821b092400f857f037e01dc29b852f09fa04343e9885f0346220470188928493225c00f81bf0afe1b7c2f382f100ee192459a82d10a52322c1888ab10492228c445839d10e50c4612482e58fa6036c44042ad8a6211f2155c38118c10a6e1b2884c84fb1e84471424b8552203a0fbc933126a24c470a89131265079642a893310d21ee440541d7871e2a8c271848708d506c62ee85d70c0e32ea057c0af0d2615e20d3cae7112d068669685dc82ff245446c84e111f904a62508a928227128c34b410d8d261e0200fc2f5003e225a046c803119e01bc3ec401f8a5e1ed4086808d003e03bc16782d301aa0c7417a80770c92351c08985950bca069c1a3817f0a5204a20bfc52111ca0c44185816306662332094c1290d26238c48e8927120a24e41ff8cd318a22482089c529022504a647e88db122a24cc498892307fe334c2a887470e821de45c485cb1ba2385a089c07705ea023400f80ef02260bc406a81a7068e0eec47d869311c61efc42d893711d624744088935120a19542a58493153a0dac67787470e821d2c15582ad0ece1d343628571099e04a40eb839f192d044e294808d003e0b4c2bd836101de35741788ebb01aa0bd403b8def189e05fc34988a310ee224c4538113006d05fe471893711d620444938905127212dc1ff85510e8e2afc39b87790849044e3a383ff1ac1043617a88970a5201dc17a810d05e21924046831d1a8e179400f80d501de0b4c2ca834711f61a4c3bd410d85ea225c294810c812f211c47788ed120223f443180971d060aa438e410d80ee0bd4046801f01de0bc406a810d08ba238c42d8937123a21b449a890519ea19542a584931091043603b82f5011a007c07782f105a63574086869311c6216c49b891d102221b44938905127219542db410d8ff6210c451887710be174444988a70caa13c205dc23307fe367a04bc8471206200c3dc8862806f222c6698880803f023418e82f105ea01dc00f81e90b2a0b54159810d006e198c0e184d1012e033c29c8ad7156e1234762811315d9025e03b82f105ea00dc046831d003e07a416a82b30cc6070c2ca810d09a2033c56b8ab7022614f45764037811a0c7400f81e9000a0bc417a80770c92351c2f28c1d0cd5007e3da852905ea225c17a801f000a07c401b808d063a14840f78e190286089c11481df106a0abc17886491a8e01dc2f681a7012e30dc771817f07e202ec483417f85e2023400f831d0a4200140f78e19028619246a381f10bda01dc17a8037012e30dc77182270452077c41a82af170a02ee34083dd0176216c48e89270e42241205dc7d50efa187454c8a20812f0abc42c81ad012e0ccc1724097855e216418e85211ac6092c2998bb2806f198c046401f811a0c74290803703be07c40f782291c32025c00f81a1072e2f0c5518a2507a500de046831d0a420b541598a7302f238640ba8e2d006e00542bd8a5d17860ed4371817e811b0bd444b852905ea225c13e82f103620b3c06a808d063607a417a80770c92079405d85b901ea069c2598b510aca19040fb85f7053608ac5e1429b845a00e462f8c5283ef0d541a340bb8a3a0bc40d8808d03d207dc05d891f074e151c29a853308fa305460940bb85e202340f481b103ee147405d82f1011a07a40d881f70a3a0a6c1d38d00853714745948541045907de23380a5074614d45b480a904e202cc65b41e585e2023413e81b1059e0c6c0f486490bd2079477481f7168618d40228c2b03920a6c62f82831c020c3419a82e58a6602a213ec2f10362023418d81e905ea01dc32488970a3603541728d5d0bca320c22e41b1811a0c6c0f482f105ea001416a82b1056604340d8852904fa0c0c63b828684fb023418d81e905aa0bc40d885290566043417a8c77050e08ac61a827c83630bd404681e9000a0bc418d82d5056218e40d8829b112d0c0e183855e85372b4c2af81c9045a0a6c46541c984320a7c41d41b185ea02340f4800500ee0bc418d82d50566043431e86390c7e19242f28367165208fc0e488970c72) (q (ReplayFast.packedGroup 6 0x1a2c45040db839a2c6a069c3391959020e659808281a33cd40a640cf90ee229c1ff88928143181c30280a8813b08bc1fc8bb6812f015c007409580ce216a03bcdaf11f9019e3498842806f1474607401f8e5a0242002c2f105ea13a47058649006e007c32e82af000a019c210864101ca03bc18a8077013a12a41ac890b012a07a402686bf012e075c79683f2812f013412c885902aa197429f85331a8e305470080a9166601e473982711912324436f829b051d02567028649006e0abc00f865d1216008442c83151a8e380404b81f10ac2025204bc037055e0c5400f865d1c0219246a388591c3e03ac04acb470bda059c23d843c80cf1d7444b8037055e0c540028193012a128400f86490cba03d45a886410ab62a4c11e81e90aa63aec2c080770a66044455d8569075202a4033847d050601842c883f080cf105436f8aa309a60a6c4568b0d15e22b2c56d8b11089e060c0338d4f019e2bd42da822511390256324801f006e0c54157800501e203a41ba802103be09040c9824d048e379c25d84b91c3e225c2998c83082a2aec2f6847b010e10f2002c01f0cba00dc15783150c92001441a81df03d22aac10e8b6b012e02540a18b95170a0d6448587c8812f00dc00281ef03be007c44a855d0291025601b8005045220d404a828700ee025401b800503e2192400f865d055e0c540f48aab16d6077c5388b310c82152411481cf0a66380439e809708fa0284057c36107ed02862b8835519ea1ff449c4097806e001411481f1003e19741578649080e134c0504095806e0c5400281e9055e007c5558b6b03be29c45988c0d006e00140f881e91b7e054201bc2f5112e14bc17a803680af17fc7798e37047e0cea01bc037112d014e35186ca806f014c02b8527003e0c742998529012a00dc31e82b314e60f1c10781f8812b01dc02b8053063a19241788ac50cc639e400f86091bb600dc16a81cf04521cf404b80950ec21d0465c8a671235025e1b08369154611fc1fb403780ee007c02b860900a60bc418e8649158a198c73c80d50e7a376c32e8421012a1d0416f88fb006d02561b3870b012a1a4c421888b114e195c154854d0d350256192885b0d7a247202bc89700a60c7400f82f10a66148402b863d05660b3c50a83c70c1604fa02bc077012e07a402b805305e214840db80950a521cf4057869310da216c48e8cf51272241413e82a90cae3962057c84310ee222c42f8893114e33b4440865705f9025e00f82f100a60c743248d470a42173c2f681f11c3e025c15982cf142a38b204bc053003e0bc418e86491a8e173c2f681e703e2387c2a9865d1c5e0344294809c80a7014c44b4057803e19742f285ff1de6177c61c8bb90812102c02b405380a60b2c15082f1003e01dc3248529012e182456280d31cf20c040bf8ddb0d261f4c421888b114e195c06d8cfa812f007c17880530a520b3416782b10c7a01dc05780970bbe0c0c086810f02260fdc2428535027e182c455413f8cba38dc094c4690b39044e03b82f100a60b3c057801f0a52025c2ef82b105960b34181810d021e0c1c29a811302521cac6aa8d010442357a094c5470a1e19e40208256822706bc05b86db04e1043e14d889a821b014c069c2cb059a0b3c53140cf91b624d448a8933124611b40ad40af803e0bc42948077009a245c0574053912e14a403b82f1003e014c55581f103d2025c175810c80a714a403b80cf003e0bc408887b300a6034c086ce79060205fc6ed86931086222c42f82e5114e1e3401b40db8a9a33aa069c2f1003e197428480cf02221ecc43c851f1452034c26285f5123218ec38340d3803e19241c480d301d20852069c4c10f0a1c1c58d40cf8a5201dc00f82f100a6025c32480cf0cba0c6c16a80d309422b4c2af80f50ad20354299830116a2036c1f983f70b1a088c3448b2d0459036e0bf840f05362a8c36f8b110b6a0c44447887b0d85034e324801f05e201dc04b831b0a661974686805917ae0dd4010820b0e0e08ec29a80a9050637da067c65d0bca156c4978a4e812f173c29480ae80a7007c32e8649009a245c6a686090aa6387c33d86411a0a1e7416a82dd02960d4200fc2f5003d00be23d8b4e803f0bc4274801f0c92014c59e802f00a6025c03b80cf003e006439e4053805e014c3248315068d014e44b8053019e00bc157831501a614a409440d3812e014c03b80cf005e00140e780d3113e228c45483551ae9034e18a82af000a2dac09686930fde247448280db02ba1d5467d4053912e033c01782af062a014c0ef88c1012e033c02981ef005e077c478800915460c541578b6b191a2c6c324801f166a01dc3998b450452089c2b283b5087210cc32081bf01a60c2c34184890c221a4c30a88e90ff5034e62a846707b9014e0178529000a007c157831503262a4c594824700a6034c19a847b0785034e15783151ab62aec1d440cf8c92007c0178315158a225a04bc02f062a007c1738896805f13a4069810d063a007c20b80770c920b04087809704b207a428b85eb010a1eb40098b350456088426881c30dd2033c57c8af314aa2a3c0ec802f0d6a01d204bc2f100ee043c0698097034603543ae8e790226376c1b3813f0d26210c16888a2834704343a9801e8227227c0f2871903ed025e44b8077021e007c086831d01a60b9c08982d5039e) (ReplayFast.packedGroup 6 0x7b4032401f86c2007a079c03d0186059c07942918c7615d4261414b9052052a147c23700561baa143c2a511690a0e3658cc50f710a065ea8dcd0de509c60508b1884af112c20f83bd04e100e6060803904ad09fe27f876e84e31adc0394257800a03e20efc5031a5506964c4867e826f32146738bce816b001402681ed079e3ba431a80b5172e05cc34a80f71dba06946ae86df026e044455b413b89be13d40ef413786c209640488f01117a25742d78b55120a04ec41b40b58c8a17a40f68edd07163ba431a8695079e05cc026800504b2159c33f82e706ba095c218875f01ee018c09b82f309fa04441d987a5044202d209bc005026d09be349891c84db2d9c5ff40b5954a2ad45588a23016a2a9a135cd7b106d095e33f843704f505ce18f8172813b3a1437f8b890e26313404e8c5683c712540718dca81df149407781e2843f1f2c0718846842f145463241fd88b209fa0a5c1fd1059052610f87f080cb17a42aa8d93048a0b640a580650291077e4378693117105ae299853510ce02a2056c51d0c8e0df4388847f078619c40848bf3036a18fc0c78791188e05ac19080ad04de09ac58d81df042e196a0d1c6350c7a068a0dcc5810371094e0bd817701863b1a0fdc11b023a28e20e0c1c1000a07ea126c5e71af9092e5ac83b70f4a10ea124c1d5183d091e23f8a6a848328c454882410dca0484513424195221e4c50d423d80220e5210ac215076903a634a80e8822304443c4423b803a00440fd41738c8a05ca11ccc9d11fd089e366837f06f21cb42948b5683b3076434a88f51bd505ce293817284472a6c220421f9006038c3e0421b8bfe2b3a10ac21f06ad084e6db8d74821729b45be810a84171a4c409420583aa203a0fec8370b4e20c20bcc4dd1c7503b615a833118b5017e03f8178809301fc0f5805f070603b402441f98e221b4408441f7800a12c20f8c1fb038230020f7c405004507a65e9872e83cf030471f415b86c21c8a081c0050fb5025e002800f0cd2159c04b85b30b521a3c3ed88971142015c0f381d51965025e3d887db0546040c00785e30b8219a404b8cbf0d161a3c44b851f02b6191c6028c631966075426a88a11a3e3bc41828e36812f1ec43ed82a30ca2003c0818669197e1a2c34788970a5222440ad881d180a125c19080971142152c2828ba70e120d8467180d50da9056e33488970d1e1a2c43f8cb102b506f623f851f06fa03f4391854717ca2e6421e41038ace001447c868f020616cc06881cf037a079e04888410b4a349421f8a950dfe07f41918c5c837b040c2d98816820732fc4428669112e03440e7868b001e1ec468d82a31a4a1354380870511421d9c3788057152a14bc2b987f9064622241b683631b7a0b8417181030379034607a80d11939075e29a80a11a5214cc65640e586d612d2068c0050cd207a40f380d1112e0394330832f066234a432382b50a52075c5738641075235420ebc3310cc20ad424f8a4304723bbc14481d681a31a2c34780e5019a19a40688cb309d2205c2c4879709da0caa0f4c68f0cd20ec43458817112e32fc40e85291122125c3db8c1a83cf03d407280cd0cd2225c658864e829b140c46f405794ea015a072cd1d11f20394002800f0d1e1ec434588170ca22a542978529064622244488497029a19b421f8eed03fa0e6c45b870f09950536345868f001e14bc4448a950646001440b87b1054619443128caf029a32cc2c4870d0f15053600780d1012d039647c80f510a2053434780e4829b0014326854b0d1e1ec465f868b102e0a8c0f38caf103a14a444884970c562e9c38483610299079e75b8ce705b5079606685b083bf18ec1ad41d9893a0dda0ebc52f193d073629083c6837f0af433341b78cc231e20d7c03d04d9068e11082ee8307075461040d1848a207c0a4851b0022005453080690c7a0344637406980d21184206415d857e242a088c68b043503d6074804d0e2a03a407a815d0cca154c32282111c3e349c6f2818281eb1c5407486650aa6160416b810f0cd203d41dd8e1f1a9a19e41088c6b03f216846aa83e7045a2d2412a8af315f2081452a40f58e2a03a4332810f0222084470f8d270a6e03d20bfc3191be1054e18f85e90d3903a668e80e9055614bc6528d5d0a5e1c5429a8005021e19141958795037e14a434586850d1e346c1d885d1102e1be445040e9835e1c546ae81a302fe148433085330a5206dc32285350a5e06fc43c838d06f62eac45d801d0ab2073412980e902a6084c0d68a5b161505fe29081b70cc2191429a852f037e21e451b84bf01da18fc0bf8b1a8347043c29785290345051615a8145061906be2c98669035e225a0dfc661056a0cc46948d23050229b20d7c529035e043c155832b0f2a1d34334868b0d1e346c4ae87ff11423ccc44841af8f8a00140878ca50d1632fc347887f02b6205a0d1c71b01e9064e31d87cd1db5060e1c6837b10e105e6292801101da05e205ac3c901690316062857c82ff0824704415d8702387a0adc0e30c42362c337415181c6331c75b414d8a3a2964671414b862e09141c24149903e0104196413f832a02a2089c7a71a690446345850109f222ca087cd5d0121043603c8d9081eb0cac3cb87430d1e1a2c19440db81b61902078c48107e903ae33080a30672305a074c66114da02a419b8d2281cb))) (q (ReplayFast.packedGroup 6 0x566115816d016e250c09d8ed702b205d649f811b12ad05b605b813b02da05d40ac898d023a26b20bac6750cee25d40ba8115032226320b6c0b7027619d433b8119023e05b40ba819112e505b605b8125023204ec4cc81598cea19dc32386490322079a0a0c13b0cea19dc32386730c9226bc4ac8141023e266c0d2819101820b8a05bc64304420aa40ac80b70c5a18cc0d98d87062a063417741598c5a14cc158414383aa3c420a0c1190456256209dc52f1e1d043e323809481c7282c4ac8aa310562fec1ea89f4819f0cc429a866102b101fe130829480f30aec526405f848a0c642f2807904f21e8c14e81eb00bd01e618c807900fe017e02f8143028209c204ac669112e00140fb82810a761e5c04a8caf0e862e3406f87da812b14a40c1407d85021e5c5c8830501e9019e00282810f2e0334183402f8a66219c2f585350a5205ac23d807d188600ba00fc01f00ce19640028cc280cf001432c8241003f019c194831b0a52197432f864b0c6a18b404a801f158a033c0718599027605b40bc81cf021e0b641b0866f0f2e1d0c59d81838d160bc20bcc577057d05b631a8a3c827704ec679837f049a05b40da40cf8c5a0c6c00f8095065214a4330865f019e2cf404b817909be1a3c446883d06221f3a0bcc097104d007e00f809500ce0c6c330862d02f2363c1554179803e033e04a86610cba3274345868f19661ec40c188a0803f02540338329063614a4330865f0c9618b42f080f5039e038c72781790d160ec406787f7095e007c46e4179812a197c65240e3812a0c6c19485290cc2197c65f868b0d1e32943d880e319962242067c74b0e1234943d840958cb2198404a83291cae196432f84fa80cf198400780cf063614a432c865f1bb21974194800502f23bf40078f01063a019c6e386ff1ca1019e007806682f31964330800f0cba3c04067831d063614a432f8dd90652192c3168227048605e42f58b35117a038c6e5885a82f3196432f865d0cc20c6c294800f1bb2033c1218f01063a05e2113c659000a0b3c18d8661001e1964294865d1e02033c18e865f1bb2192c49c885b124e238c1518b6e82f324d442d891d1c1e2042067c31b0a52001432c86610cba197c32586351e0237640678939059e216c49385510546371c37f817911c60ffc77488111a4a388439a41798cb20c6c32f891d000a0b3c194865d1e02198442d82a30c6a089c551817906c23c9a067c659000a3bf432c866100ce0c6c29486590cbe376432e8f010c960a8c1958c590aa21e1c3498779019e342a195c6590cbe0fbc32c865d1e020cac2f88c5886570c6c32e865f044e0a8c29486591bb23c04325895d0b5e0e74349858b0aa2229a194c659064b32bc73c431d8a961544499431b8cb2225a0c2c68d030905de0bb8d2102f50c566338bec8623038c665430f97fa3c72185c21103223bd2183c7e10fb50c160e78bcf0761051671381448503033433488970a760caa062c645018901a60348280860701a45ed430180d21b9a17fc0690f050bf60348bbe801b01a400642f780d22e6a17ac069173909b6299826c85e707546748d2485d70bac1788bfd124d0bc6347889085d72ff434586931125016602c8b1a84bf0bac12f826113a90bae4d9825d13690b8e71f80f685a7100c1698c0283ff09fc0ff846f04ad0abe3c480cd055d04fe22c813e85bf239c48a403380d200ca15ec81b0f8e01bc3f842b985de0aa20f7c2b901ee0214731406980d21a3c0f74243800a0b3a0f7c0690d161ea2034cbfd0f5e1a4c3df405f98de091415e830f066a09c2011c63b093e126c24e802100d2017c01140818a4e178c5e48445010207ba0d0c98512fa18644c54021804217942b182430342176216dc5e5185d0616161818482b3056434442d587ce3aaa0fdc1fb1466049455e42b196a6231a120c68b059d03fe06a8009000a052c06c80df05620b7c16e852518e603fc44b82db0e460e0c11c81911d92090211cca5b0a8d03fe16f8f0104720354002814b01b2037c16f82e301fe0ac416e852518e62474080885b112e0ac4573863f05aa1ae448442e385c60b9616b82a88473169c11c42e38e7a0b7478085a710b60b8c44b893900120ac42928c731e021cc416d8ae70e4606ac46b86370c76127424d83831bde2eac536892704120ffc54b8a2d15820f9c56642e3912e06b40eb41e583ca16cc171885683cb0b940f2810112210b962d485ad03ca0b8e08086a085bf00142cf42dd8fd61f9a16dc00902120ac615881f71e050a860598a2e837720cc0488cda82cb06ec65440a58542059405242d581320cdc0eb8d2283eb0a8c45a4007800e07d2150c1890541017e18f805e821b0c7c08642d187620d9a167c7db106d001e3008006810f00f404342579e7a13ca105c3bb09ed041632b8104806300c412b41ed80562ea450f417383da05cc07a40b583da02d407a4185841620920acc331056a37f42898df2806707542a682a504662f3c5c78ded0e0a1bfc01986f10ef21c4c6b585c70b9630440ac841d08a206145d842cd8b923352165ccd719ee0bfa15fc8dd07610ade0a580df05610ace3f880df10050ac60668f02855f1e2404b87c28557025c64e42a9800a0bda150c16509dd044e15a8112813b04cc04e40cb9d7638e4065429b8f120ada129cd3104a5059e253821680cb) (q (ReplayFast.packedGroup 6 0x19dc13d86430c8e192414d800b00a2034408e83bb0302048c4bb41818b82191431686430c8e19241478261029220342ea897a82f719cc05b867704f6190c3238649137a277c4b4898304c205220bcc0b702aa05d44de89df12d22fd45e98bf082eb19d432286770c8e0d3c11384b302f1055e028811d07ca015404486750c8a19dc323815712a60d3c2168429044e12cc0ba817994962eb40bd40898c5e18b4146859b0111055e0ab80b7129604741f2845902f202c40558b65091602a40aa82590a7e2ccc4a181a9033625320bcc157023a0f944a88051128a02dc4a583bb0cee190c323867304f624ec130817502aa2fc43598bbd1d3a131c4004175928a02dc4a5893b04c219cc33b827b0c8a191c5f786430c923ac406881491279055e08e83e512a20d2c227845900a2251405b894b00aa0eec0058417086a24ec34c86b30d5e2ef43928c8f1d9610044ad85810b820a34306411d80161914321800900a202dc116810d84222fe205cc9450ad6253a053c0b704be25944af825b12c50226103820d039101560288045816e08b2005c459141e256402a800b00a2011404483bb016e27944e183f313fe00ac02e86a50d4e1ca45d786b11d9634cc50289d1061202e40534089808a256402a83bb0016014405b83e513ca270c01a805d0d4a1a9c5d786b11a66274405c89d9051e17041e080891426170c50240b98516270c05b89e50cee19cc0e381fd017202c44d7827b12de321c5f88157133d022605b89e5121e3cdc20b869912dd01164ac80550776002c02880b70cea19dc3398581008a0f9478a803500ba1a9c393810d1d860ee45028015068a04740d284ad06de105c20e896f0162022463d8be716ce09ca08ec6470c92366a086c9590016131c33a86770ce6208c0d28bcb023a266a022c95900aa0eec02886750cee19cc4e183f313fe00ac08684c710460f2c0d28a05008a089a086c05500a2160400583f3016e0ba4116829f0516007450080f1032e06340fd405580a225644e18a0f00aa043208bc3bb00b9043655180b70c8a19dc32186470ce60f641e689ef13ba0e3c21a827b12ce0984105400b8016014405b8959141e08b4092820f165e26ba02ac4570cea19dc3398aa30306015411184c7008a208c0d240a793b21704147407f83d21a62005c45900a202dc005803513ea25644f289c300fe02e45a5854509160eec20b805d0d4e1ac4393869912de1154502834906de19d433b86730c92283c25681af034901fe05b895900a2270c0058035135e029c35586fb00fe08b2053c05d024a05e203fc0b713ca27b419e86330cee1c7c5a6807f13b209644b78285166e02c409f830c814727044ab89eb13fa26b40c0805d06061aac229844f0df62844501871f187e275a01ac175129e00d44a2407183aa2062005cb4100a202dc4ac89e5138627b44ff802b00162d2c59785450776029c02e8417086a1a9c4b786b10d31002e4ac802b016e279433a86450cee191c33989af030201c42278a05085a0d3c214896f0966002c0d24071822e2562028c0b70c8a18bc31686730c9201c40238223044e08742d080a303e2177412c823f021a27fc50289e500a2113c0c589ed165e26bc0c0833d05e9062e038821d0c5a18bc02382230b42043c3218f010d0e045208bc1eb060504363228643001231f444b40a380e2011c111821d0c8618b431785a1021e3c0408a845b0c8a191c30680a3022e062c2c3895113fa04340ff8981023a14bc5378996831701c410e862d0c5e011c11185a10c8a190c08b810f1e02045422d860d0146191c4a389cf021a07fc061811d0a5e29bc4c8411780e20874316862f008e088c2d08643021e3c0408a845b0c1a19dc1448099016e19cc4ac89e513b2045c245843512de09dc12e887c822f283c2a28125135d04564e58f3a80e301c4115410d8c8a190c0f380fe8197161c78040c39302161c4bc4071818608f40d986450c8e19244ab89f3005a30ec35386b10196261c20182d301ee030412c8155133201c44b681af023226b2065c02d0776191432186470c9203fc1578581075e032c08a8998819719d433b821d0196273c16b8220818708f40d986450c86191c1f984570482030c49e882301fe045c09084c709ce24fc4a1818b090a05aa061c0b70cea191431686330cee190c32386730c92087420182d301ee0304061893f021a046c4a1816904ee2dcc15c4241816e1914323811d0486087420182d301820964120899284870494091811d0c86191c4b9897509ae15140e1424184821bdc3548c3b023a2652120c62d0c66190c14b861305520bbc08e8125133a2f744c6423d83660eec05b86750c8a19dc323867304563c544ac89e5005a08f40d2805d0d561bec16982590f3e3ad211ec9590246283a115c3f30365079e317862d1c5106ce55181e7036625620f3c22b15460f6c0f3422b9546253c0c189f2844f1914323834f08520e5a111c6450c8e0f945af4221992601720e4c62d039107ae1e68a0e83cf0f5c4ab41b382f2060e1f18f1882f327cc1ed8a0e82eb00b401589b882db27ec1e68a0882b30f444ab4141954619d432286470ce6282c4ac83bd13ea0e3c11e84470076088a03bc4e500ed02de32286430c8e192405b822b0282056407b82af12ea24f4092898682b302dc115813b02da250c0ac819102e9) (ReplayFast.packedGroup 6 0x7c411d800b12aa005c3238649194624f44ac861d012236d2025cbdf04e5011600a80b7045a0eec3228647008a012c4a7800b12aa374c1a68951078a255a025c00b008a05644aa4045801601140258f1b1411012e0058045077605b43228647071e002c00a89cd002e19d4339834d1e16374c614896b037226fa022c82f008300540224017801602dc4f0894b002e1a9c35880b7008225f409189e2808302dc32286470c92366c07b8155008225940138aa100e6276c20b84b28083191c32480f7016e38f40b480c1134a04644c94017816e19143238649002e276c0208bf50e5e01744da8965005225f41698d9b01ee02142594041816e0f7c4f14035802a002c4aa89cd137e04f46994015821a002c05b86450c86192401a89e11416052c08780150082075449a8293113d010605b800b008204343228643006a282c00483bb002a2fd435586fb043a278433b86470ce6192402a827b04e62ca417482b713d226145a680f702d226aa01ac0b70082043431986770c92087401a825900962ca459b82e905da0c3402889e5138609844b780f3014a0f72028c0b70c8a190c3238649021e0adc028899312fa046407b81631349014632286430c8e192430e89351152301c4db8977067a03dc0b189a080970964053804b00a2191432186470c9203fc4bb8b99007a03e44d080c10232263a028c10f0c861914324814b03aa24d43498050809702dc4f289c304b6276201ac21d016e010408686450cee190c32386730c9200d459482e905da012c0878055056e09ec03b861d00e222a44bb89b7067a17cc0b489a080ef02dc323897d132617cc0b48119134901c601583e10c3a3ad2025c0b70016012c4f289c313da266c01581870602284c61f80e3140a0eec2248302806b087405b800b021a19dc339827300aa27944e189d9006a0eec41580e30732284c6538a04806b02dc08686770ce60874139805513ca276402089c300562fd414786a50b823ad45e38619006a284c1068ed480ab1914321810f101900d605b862d13ca270c4ec8237006a05942e08a1305f20a345f187d080a31914321864900e2227a020c21d021a256408786430c8a02dc4a5800b12aa187449a87bb0c92052c33b8673128a02e460381d504f609cc2168b2912a60ba41768449129a24fc0c382f6806b00ac32186490c320b3c3228eb500ba075435689350e7e1a3423a4015843a26fa005c0b70c8a190c32380510016047402083f3002a252c4ab80b9045a00d475483af12b6184c4258934806b014405b800b023a010400a8957129602e411686450c86191c08789350c26256c1468c7d03fd0056005811d00820fcc0288035016e01544f189b513b615ac08b86ab0ee208b4044813b016e1cc4256897d136a15ac22b83bb0c8a19dc32186470ce6192476183b900ee277c00a80fb08fe12146a5815512ca01fc139808a81130fcc1dd86450c5e190c32386730b023aa41d583af041e16f403b847d012211fc2eb852b18c9015602880b7045a015408e83bb00a2010401a800b00ba1aac3b883f30c8a191c04485811d520ebc0468613138a27dc2b588e70b7902362c083bb0b7e08440fb4089823a0eec0288041006a002c32286430c8e19240a5810f0112184c49a8eb503aa26e476c827c8113002c08786430c8a015408e804107e601443238089011a0a140ff82ad109d02363218645126a02dc31786770c8e19cc32482731022301c05389b9138a09f41e0842b0bb9022630d800a80ff1cc432186450c8e0a1459480cd05ba07fc29684e11229015608e83bb00a2010401a800b00ba1aac3b886fb07e627044f9856b00fe280c02a8089011a184c50883c1187e170414789d6811b1914321893517ee033459489d681130eec2c08ea90b76184c508407f80a22704005804113e615ac08e83bb006a0174353872707e6115c05b8d4b069225b41b880b1082e122c63e822d050a0a3414589d7142208d44f54041823a0eec0058051016e0f9402a8089008227044ab89e313fa00ac02e86a50e5201fc501834b188209a42c08b2f14221a1c051407f816e278c4e086450cee191c339834f085a10a41848175096609ec4b680d10301010633b8041023a0f9405580b10c8a191c03f8bef00aa02240468459027e0734245408d8c8e192472f404180fe2804020815700a2002c08e83e5011a04944dd895f004e03c2092c673016e19dc13d86450c8e2fbc1dd86430c9200ac02e86a70d6203c44b3826117e2055475880d102922602078c3bb18820f2c2c084e10e610236028800b00aa022408e83bb016e27744da802b07963104264858113260bb410c407f8082055c028800b023a0f9402a8089077602dc32286430c8e105c23f8479086a03c40be807f13ba26d401583cb1882131c26d85a700ed01fe03f89bb12be113c013830280ff00ac02e86a50d4e1c94358869912ce3104227834b0b02160c2008e9312e101060ab811d0776014405b8041082e10a421a89bd13be01fc4b4404182ae0144005811d07ca015404483bb0c8a191c04680b1015610b402089f9137a0e5c015805d068a1a943948269140e116c2458b33024a26a2046c6450c8e2fbc0ab8051023a0f9402a8089077602dc33b86430ce6192413d81791d6203440bd8309030626d44b2897d011a0af40a18148830701440688673016e)))) (q (q (ReplayFast.packedGroup 6 0x6840e18675031e0184014864507da118c0548ef901fe284c016c9e50c32282a015c001001600a41dd8017000602dc33a86770ce6208c4c5897f034208a4112897712f229040d240298002002c00183e71b9e005c33a862d0cee190c32386730c6200a400ac4c709b2208c01c898b13020694783801480530004005800307ce00966e780170c86191c40a82250229002e000800b07d6000c00086450c5e18b432180290002002c7448aa3002e000c33a862f0c5a19dc33989f5034a0efc41189ff098e00941db400b80060004317862d00560094005402b80062a8c00b86450c86373c00489ff078a282a00bc01700060004322862f0c5a190c3238a0f0072261c112859d01fd005e00180010c8a18bc3168643002e283c014c009004b08942ce40179332000c50886450c5a190c3188a0f002e27f426c8dcf0b06079478040178002283c32383e707d208a404a8016802b160c780400b80162a8c00180b70ce619d432286430c8e00241cc8a1313ca282c4fa843b0c32041a001c0010452000c0148823098e009400a810f000202dc32286770c86191c33986490f12070c09084e1104223f403089c3135e07540d5804b056500a6507802580060094322862f0c5a190c01485a101fd00a61128000804b000c00a810f00020fa41f38017005202dc3218647095a009448289b50c3a26fa014c0b7021e276c4f8861d1b69009632286430c8e12b42b588fc802f02dc322864313c600944e04003802a043c00080b70c8a190c001822513c62704507801707d20f9c012ca0913e618742b58934802f273c507862f0c5a190c4fe85a10195000e00b8673016e19dc012827b002a043c00086750c8a18bc3218647034a000c40082250eee2032012c643021e19143238025005200ac00b89770ad623f412b84e10a5e0b7a00bc0010c8e00e400b402b8002005433a86770c8e19cc32481a5035e00e44d7811b1335009600080150cea18b433b86430c8e19cc32483eb004a06940d78ec700720b5412a402980020054323864912fe06bc01c89a702362652012c001044a005408786750c8a18bc31686430c8e19241f583e70b4207fc7808547035e030a001c0b712ee25f41308002802b0094551810f000202dc33a86450cee190c32386730c9208a4698825304f61e2400a829b12ee25f4130854303490096551810f0002016c05b86750c8a18bc33b86430c8e19cc32480b304522d740318d31002600ec13d802505661e24053869f051209442e9818908ca110c3018bb506ca00240a089ee804b19cc05b867704f619d43228643034a25dc4be897f000615ac130880a802f000431686330d0e1db45fc40158c8e192407b400b800219143238f0c800300940058001002e0054014861f023e26aa014c015004a002c0008017008200a430d8a0a805319d433b86470ce6192430e89af034a328c0608119133500560008045002e005400586430c8e192401589cd0052261407b802d02aa05a44df86d912d500a6014800b0056191432180ff141500a600580150056273400080450b0200d40168029130900b632286470c9203dc169815502d20964027896a8053190c01482e5044100ae00b861f004b005c0058015008a000401880250c861924167864717f20b5c0f6802b068622a4187828101be3622015c6750c8a19dc3238649134226bc0668db512ea366c169825903de238479c89a6804f1ec442d4025939a268c012805d0d561ab437d873f17aa271c34389d3089a11d414c819f0605009632286470c920094014802d004e00ac4bc89c912c226c407c80f701e60b4c61e8bee806302dc00a822d002a1914323803113a2014412c8bf905a603346da897880a3005401889d100020114323864917f203346da897901ee05540b48961009f009c650872e80630004022801700620a5c37b86a9178a01c40494031839e190c32482cf000201143228031021e24d40388db505921c143b3804f0b7e1dcc101404f808a2a8c00580af049100c60e78647012a190c32482cf0c8a24d4018804f00ba088435282f3175e153c100404f805200b457440318c8a190c49a8649059e32143b587091b6a0b22000c051127a00044a78015128e013c00589550c8e19246cd80f702aa00c44ad844d00e6105c20c841f12a624ec63282171c7a05a42818941017a030477281388063005402a86470c5a18cc321803112ae213c26b868705de2fe2018c00b12aa00544a3804f002e00044a7805500a224f4323864901ee05544a8844b00621a1c49d894d02d201a44a1407380a224f402a8017002a251c0058955008a19143238ea308e6096439d82d3178a251450f807185ae2fe2028c0550002253c321864712ae12b4023c095120900060058955002e000430e89588003005c020804700a224ec038800b12aa01143228647052e1bf439f807303ba000420b841b17de2f044a940018cee02dc3398051008a002c4aa8017008224ec0238071002a251c14b86f50d621bf439f807304ee3a8c03a8799089200044ad89530b0230fa039c6430c9219143238eb31022105c346847680e3191412c825d03822522028c95900a2002c4aa842d12a611240208017002a251c02286450c8e18747518297082e1bdc79c8bbd069a25442c38eca80ab002c00b861f12a901462168041008e1914339864904b2) (q (ReplayFast.packedGroup 6 0xc3c24a836b01ca1d1c3b3856d019602dc0ea8ef115660164122805c813b1a440464083912e019628e8083013a19e40028555094a007c062802d014e02240498065007e028650c8058813b020c04e806505a102760428679000a1554252851d003e031401f8693010e01f40598a1900d9021600280e88107001407480ed0a3a129404180850d2600b2042c0ed0a3a0274192408380fa027402340798bde31d405080b719b2006a01ac897000a00d400c8083001e010418c806900f202140788027010e0b3c04680b51a4a0a8c37f870909d22e243858097020a125c32b8e0f0a0a153c05b8a950646141c17083fb05fd03c60208319006a006403c80f1001d02160bf8331010903c604180410a5e008c073869303aa01c403986570202349415181f50dfe02dc3858dc9152903060608070803301042f1801881070104041405f8d260162000c3190001010602082a9063237cc078812d0cc20cc4084800f00be1534085410d80d2225a085c6890bde142c061405f80be006a084c3190bd20002083c069092e0a8c67186570dfe1c2c789869b0f1602dc2a68717003501762998a4f00ba297a081c3bb08e103f61f08aa281f713ac55140f9873a2a8a07ac503082103ce281814e81e3051c17540ed8a320baa011c52f00450086076802081df197410d40e9859e039e349807a81c71cdc5db83f90845036e32a81e281a307545e787050dfe1de438982a50595010e15282a30085014e32b8052819f183c05c400b801603366a182d0819718a473485710e96189c16340c7912e14a41758495000a0b3c05c807d189205441688331004d030e04386930111003e007873c8183003c13740bd801e087a05cc00f04d502de0078f00816b003c60340b3801e35ea058c00f04f902be0078860815b003c45e40ab801e076a053c00f1df502960078e828147003c3dd409f801e1eaa04bc00f1239025600788648127003c42f4091801e2262046c00f1151022e00788448113003c43b4087801e238a03ec00f0fdd01ee007881880e7003c421406d801e204202cc00f0ff50146007892c8097003c3fa4043801e20e201ec00f0fe500b600787d2804b003c4024019801e00646fa873c80430cc469485350a520ad43308d3500e6044c598803d182d006e0078b8a802f01b40b8400f8042005c007802103ee0ad400d809501a207840f983310cc22c6c73e802d0aaa155c3c78e11037e19f4148400f83ee0084007801b004a001419082e71a39003e0078c9d000a012a012c0b50041006e010809503b202540fb80050042006c0f081f3163600940218049009701f43ed4049856a00b2021c66103ed009604a801b02e600140e2819280470c640444021801e327200dc0f50d7603a2007c04b0cd2009404a80870c7e003c06682810f2e1d8c5c8801b01a2073c2b9856f06c2189c011802100b22c6c02182c30e463672011c00f019a0a043cb8763004a006c06881cf0ade189c5c88005058606ea00dc00f05021e5c3b180cd012a021c012804b0046006c66d857306c203bc04581ba8037073c046800f05021e5c3ba8763012a021c24d82eb0c7e18ec31b807b0096153400d8ccd154608bc0248b1b04120142046c087012a012c01280230d09022e2d1868f01aa1c8c1c8400f812a021c012804b001e008c04b402198fe0082043c1f7012a009404380d10a4a012c18f80cd05021e5c3b18055012a1a1468e8d650c45021e0e780870096025416d81cf012a025c06682810f2e1d8c2b9836101fa025c06682810f2e1d8c2b78627172200140c24087800a024400782810f2e1d8c5c8808a80f71a2c3478875004b012c2f580950a46009433482d103ee0a043cb8b9102062f4403d80d9197d01ee02585eb0cd20c7c000404b8d1e040c659804b03aa1a2c42e82a5179e135438488a10f360a04001800e80cf14cc43385350a5214840b58b3308f601ea025cd1d00ce0c64334804b0a5e021c15440678ace019c04b408b8b0a06ea044c04b010f37c419881b7091e02162e68d2881030aa433082b5066214bc0a2407b80f609d40bb407f892e2dfc3298b8280f317b4025407783aa0b2203ac53504d901ce18b86ec80e301c432c8b9700e32224345888a80d314a417540018002031a031c001019d01860008d8e80bb00040ae405b8002042a02ac0011b29014600080da809f00045f9404b8002351a022c00114d9010600086c8807b00042c7403b80023b3201cc00102dd00d60008e4e80630004721402d80021902014c0290e2218dc5cb4029912e00a42f585e3037900a60848523048e00f4014800503f100a60148897183a02b2015c0010cfd00a6702802906320df404f810908fe30740da80e7010203cc03c4029912e00041be8523021219c456281b5062e021a012c00118c5005e0ec8094802b000459e400b8002117a001cab30b9d000631886730c8e190c33b862d0cea00040018017001600a41f48dcf002a002c000802900060fa40124029801600a400b80030cea18bc32186470c9200ac07b83ed005a36ac1d68ef904aa2ccc0e1402d8002000c05b8029002e1914321802d13ce27dc5068a130c3a3c1c11489350ad62712016c647016e005c3228643006209fc0ff802c806314bc014800b0c8e00ac1f686491b363092015c0010016000c05b86430c8e005c01584c7109e) (ReplayFast.packedGroup 6 0x179c01c85968007022c00180510a5e00ec0018097006a01b40288069000a0b3c043800d0042035404680d701ba007400d8013045e004401386cb0e1a2e446e08d25001e073c16c8b0f176e18140ef4011801a000c01a806d046202340288069092e021c00282cf0146004437f8b890e26005c5b1813519ba141a00bc32705f601ca009c003011a00d40368051000a0b3c0068033004e075c0d680110e0a1bfc378871318ae3044096833f002d00460018005006a01b40288069092e0b3c043800d179e073c05a800f00260042019c8c90d95007606f8047011a035404b8497054a028c1ff823300660a0c00e800f004e02dc68980371cf50086001809700a201a40068005059e021c5e886ff1712008466a801a804301240018097006a014400682f9004101260018097006a01b40288069092e003400282cf054a021c00780770e0a1c243bc8505010602da01ac00300a201a40068005059e021c01d80610036012401a8bd08093000c028803b00c2006c0a9800f0a9a12940468069092e003400282cf054a035402680df00a6011c013816b016e03fc329815b174d00ee0018005011a0144034800d059e01f405584aa800700ec00188970d26012427480708093006c024800f018601a42a684971c8a01a400d83ff0c2e183c29980f50a6a3054580404d835a22c2024c0c302a6006c026800d00d215442f88693005a16ac01f403b8006225c01d805e807f14bc060403b8036003401f806901860ffc11982a516ee030424b801d016e197401d404196ee030201dc0d1001e00ec166403f800a039a018c2a50409000e44b800300622acc02b4031800a03a405b800300d200341528b77006202b40998e9b001e1a4c2a5806900fe01c2018c5e504b201542fe8090800700140738897001a0be400180218bc215540348d5d0e5a06c429981de8007003415282f9001e000c05b88b500bd00460328a64801b043401082d1001a3814018801100f900d637f8b8919a900c6168800d1c0a0084349802d002300d418c8080801b008416884e90082198415a8331001a01b40438097011a01bc24b8d291bfe17bc0088063025a04bc0988313045e2de41668049003614445598031004201b4046808700de00141678155067e0d0c03c816117b21b3c0078703007e0b240e7806a80f300140aa80aa80d72a2c5418a8903a6074403540638686057a008c2d100820cc4045800d00a214d401084e9012e125c036808700de023415a866102aa018c6ee812d1d9e35cc0af8011019201241a0808f1cfa068c5438a8480c70b440208331001a34a42f7802109d2025c00282cf010e01b411782cd013a022400d400d8042017c1688041112e0cc46948535010a00343ab87590eca1bc439b8779018601bc03c809900c6187c211842707fe0d8400d8ab3016e027c74a800e813f1bc407182d9045e20fa031c06f05a20554031867b066219841338263039e0754117800f1bba35340b38bb7182d003606182d100820cc415a84e900de1a4c038809f16fe2c9c66a812d025e04c41fd83fd00360c4c117808904ca1bbc17e870305920b0c07082a70019027603782630dde1c0c06c82c88113073c0ea8088811714fc44b4041800a03a4020809c80e73374286405d8cba14cc63a80a906661a22020c4e90546036467286ff112e03046e1874d020e125c32b8101064a003c68980fb0999008605382d10082006c02e808b00422ddc00280e9062e225c06180c100d217f424b83ff0bd2003c2a680a10d2601cc1518657184d028601386571b95022e02e8b77000a03a418b8041003603540458897018601a42fe83ff0bd2003c2a680c1092e02c434980a1004d02c60348497062e17f42f4800f0a9a035400280e9008201cc050c2a30cae360c1178ae70a6a18fc5b0408b80820086010889680bb043444b8041003601742f4800f01860ffc2a680050a5e02c405287571c8a1d943a283251e3e033c072405d8082008400280e9062e006c015808b07fe0c9424a805d01621d5c3a280a0809b013405b40a19cd20d8467080a080bb001405c805d017902c629780a50a0d022e043805d0115029e12c80050bca0b440748317014e225c29f80910055029e2f283170bfa225a050c0e5001d0276013869300e5017628f805c8137034400d40899aba003a00ec6531b3d004e0348259054a0b0420b82f90cf619f41908d4d016e194c00980bb0035004e03481d70aaa0b6404c809b035a077c0e585dd049e004c00e8a15047100ee2f782f90076006c2f880b71c6e37e42a9865d025100ee20b80690bde0be463685e1029a03bc05b84170bde0be42f8801b18da2c3c15486611a52144401d408385f201a40018ccf003500d601a85e10001017600280e901da001400f82a300ba003c041809d0036022418783ff092a029c05080b6814f15444578d0a814312940538089005a19e46a68553009a36fc06280a080bb030c0768325092a0014252836b0d260174053801b1cd215343a48e5b0a5e01c204ec693000a129433e808700fa011c16780b9112e03b4255849505a2018c013815106c202741b5800e813b19e4041801b1a1e02dc2a880da80c70084031409180ba020c00784a50d2601f4023805100da02c407688bf05a2031c3ad405d800a020c00784a50cf20224046809d01221474076801f014e))) (q (q (ReplayFast.packedGroup 4 0x6c2a68085000e19740148069092e019c021800d01a202bc681400d80b2012c029803c800f0014000800f000e004c190801b0cba003416886930021003600580030a46001403d8059001a024a009c00700060aa40178896800f2acc15440018016000c0148b770026001c00280030002002c014852316ee02dc00482150182002c001802901f203ec58e401396ee004c154866101d60ad4198805b1a45004e32e8b7705520ad410883311dea0c2c0cc8d291aa20112008c0e901a201b2006c0030056013c2f3800c80030064000400b810a225c005803e801b026c007400b912e002c2638003003e0f0c29a848300ea0aa4006833100ba0ad46ee81d70322348a006c0cd0649002e005800d01be0c92006c4c7002200340d68069014a007c2998075058a000c0d58be9035a005426382a91dfe008c0698867016e322c07c8ab115ee2c1c57d8c310dc22b72006c0030a3e001408880f716962ad400682a11445003607e8ab68017004c001847f001a003c00583248027000c23f819d00d20044002811101ee2ad400b8013008d005e29f84171a86359c63487410e960fe42248b890d8a1b4c38486cd16fe049c095800f00ee040c39c86c70d6202fc3bf8160802700440028111000611fc07b8ab50a66007c158861f155900462708324801b) (ReplayFast.packedGroup 2 0x2e9c06a815a802700b444b806902662b7c0ca80f280230004168400d80020b44042800b000600a40038009016e0014007800d016a04da006c001010a001c05b800f001a017c152800b03aa00c4109849101aa069a006cb77012a025c1438024800f0104003800d002a000a006c897001e000400580030f66)) (q (ReplayFast.packedGroup 1 0xc006801516ee0304008800f000a000c00680e90002001c005802900122ddc29185eb049602dc2a5865300261a4c03e82a50016225c03484970956) (ReplayFast.packedGroup 0 0xbfd0006002c0ec800b16ee000c0148007016e000407c80c08003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22821 : (runProg 6 (evenMask 217) (s22821,get4 s22821 0) p22821).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3076 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h8 h12 h23 h64 h69 h84 h92 h96 h108 h111 h116 h120 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u20 := (R u84 Z970 84)
  have u28 := (R u92 Z1394 92)
  have u47 := (R u111 Z2401 111)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s22821 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5268,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z940 u20 20) u23 23),Z6650,(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,Z1894,Z2863⟩,⟨⟨Z291,(R Z5615 u96 96),Z291,Z291⟩,⟨(R u71 Z1163 71),(R Z6944 u116 116),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2069,(R u127 (R u111 Z3254 111) 127)⟩,⟨⟨(R u12 Z503 12),Z5781,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z7721 u116 116),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u12 Z2262 12),Z3564⟩,⟨⟨(R u7 Z713 7),Z6142,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1752,Z2613,Z3824⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5380,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u92 (R u84 Z1001 84) 92),Z6743,(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,(R (R Z1945 u46 46) u54 54),(R u57 Z2940 57)⟩,⟨⟨(R u71 Z329 71),(R (R Z5644 u96 96) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1235,(R Z7078 u108 108),Z1235,Z1235⟩,(R u121 Z2123 121),Z3337⟩,⟨⟨(R u12 Z559 12),Z5821,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R Z1547 u96 96),(R (R Z7844 u108 108) u116 116),(R Z1547 u96 96),(R Z1547 u96 96)⟩,(R u126 Z2390 126),Z3610⟩,⟨⟨(R u12 Z770 12),Z6294,(R u12 Z770 12),(R u12 Z770 12)⟩,Z1787,(R Z2663 u116 116),Z3875⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5440 u96 96) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1054,(R Z6837 u116 116),Z1054,Z1054⟩,Z1974,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u65 Z415 65),(R Z5695 u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1288,Z7221,Z1288,Z1288⟩,(R Z2185 u108 108),Z3388⟩,⟨⟨Z628,Z5966,Z628,Z628⟩,(R u64 Z1616 64),Z2472,Z3707⟩,⟨⟨(R u65 Z843 65),(R Z6386 u108 108),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1821,Z2719,Z4935⟩⟩,⟨⟨⟨(R u84 Z186 84),Z5530,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1088,Z6888,Z1088,Z1088⟩,(R u71 Z2019 71),(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨Z457,Z5748,Z457,Z457⟩,⟨(R Z1363 u28 28),Z7439,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u12 Z2246 12),Z3501⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z6050,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,Z1712,(R u121 Z2550 121),Z3775⟩,⟨⟨(R u84 Z894 84),Z6514,(R u84 Z894 84),(R u84 Z894 84)⟩,Z1837,(R u126 Z2803 126),(R Z5039 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5296,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z945 84),(R Z6674 u108 108),(R u84 Z945 84),(R u84 Z945 84)⟩,Z1911,(R u127 Z2868 127)⟩,⟨⟨(R Z295 u69 69),(R (R Z5622 u96 96) u120 120),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u71 Z1171 71),Z7002,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R Z2079 u120 120),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨(R Z540 u76 76),Z5794,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1487,(R Z7780 u116 116),Z1487,Z1487⟩,(R (R (R Z2318 u46 46) u47 47) u61 61),Z3570⟩,⟨⟨(R u71 Z733 71),(R Z6162 u116 116),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1756,Z2632,Z3835⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5403,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u92 (R u84 Z1010 84) 92),Z6753,(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,Z1951,(R u57 Z2947 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z5650 u96 96) u120 120),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u57 Z1248 57),Z7113,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2131,Z3353⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z5841,(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,Z1559,(R u127 (R u111 Z2430 111) 127),Z3642⟩,⟨⟨(R Z782 u8 8),Z6326,(R Z782 u8 8),(R Z782 u8 8)⟩,Z1791,Z2668,(R (R Z4459 u96 96) u120 120)⟩⟩,⟨⟨⟨Z87,Z5476,Z87,Z87⟩,⟨Z1062,(R Z6861 u116 116),Z1062,Z1062⟩,(R u7 Z1981 7),(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u65 Z424 65),Z5700,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z7244 u108 108),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,Z2198,Z3446⟩,⟨⟨Z644,Z5982,Z644,Z644⟩,(R u1 Z1666 1),Z2507,Z3713⟩,⟨⟨(R u65 Z854 65),Z6418,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1825,(R (R Z2743 u54 54) u61 61),(R Z4963 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5575,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1107,Z6893,Z1107,Z1107⟩,Z2030,Z3071⟩,⟨⟨Z476,Z5756,Z476,Z476⟩,⟨(R u92 Z1372 92),(R Z7472 u116 116),(R u92 Z1372 92),(R u92 Z1372 92)⟩,Z2250,Z3519⟩,⟨⟨Z689,Z6078,Z689,Z689⟩,Z1726,Z2563,Z3782⟩,⟨⟨(R u84 Z901 84),Z6582,(R u84 Z901 84),(R u84 Z901 84)⟩,Z1851,(R u126 Z2816 126),(R Z5048 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5310 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z952 84),(R Z6698 u108 108),(R u84 Z952 84),(R u84 Z952 84)⟩,(R Z1921 u69 69),Z2884⟩,⟨⟨(R u7 Z315 7),(R (R Z5629 u96 96) u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1182,Z7038,Z1182,Z1182⟩,Z2083,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨Z545,Z5802,Z545,Z545⟩,⟨(R Z1498 u125 125),(R Z7804 u108 108),(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u111 Z2332 111),Z3579⟩,⟨⟨(R u71 Z742 71),Z6182,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1760,Z2655,Z3841⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5410,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1028,(R Z6760 u108 108),Z1028,Z1028⟩,Z1961,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z364 71),Z5665,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1270 121),(R Z7154 u108 108),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R Z2159 u46 46) u58 58),Z3373⟩,⟨⟨Z606,Z5855,Z606,Z606⟩,(R u127 Z1592 127),(R u111 Z2434 111),Z3651⟩,⟨⟨(R (R Z807 u76 76) u96 96),Z6350,(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,Z1813,Z2674,Z4506⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5494,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1072 u69 69),(R Z6874 u108 108),(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R u7 Z1993 7),(R u57 Z3022 57)⟩,⟨⟨(R u65 Z431 65),Z5723,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u92 Z1326 92),(R Z7276 u116 116),(R u92 Z1326 92),(R u92 Z1326 92)⟩,(R Z2214 u47 47),Z3456⟩,⟨⟨(R Z650 u69 69),Z6002,(R Z650 u69 69),(R Z650 u69 69)⟩,(R u65 Z1694 65),(R u57 Z2518 57),Z3719⟩,⟨⟨Z869,(R Z6442 u116 116),Z869,Z869⟩,Z1829,Z2758,(R (R Z4988 u96 96) u120 120)⟩⟩,⟨⟨⟨(R Z268 u8 8),(R (R Z5595 u96 96) u120 120),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1123,(R Z6897 u108 108),Z1123,Z1123⟩,(R Z2052 u8 8),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩,⟨⟨Z486,Z5768,Z486,Z486⟩,⟨(R u92 (R u84 Z1422 84) 92),(R Z7542 u108 108),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,Z2254,Z3531⟩,⟨⟨Z699,Z6098,Z699,Z699⟩,Z1735,(R (R Z2585 u54 54) u58 58),Z3799⟩,⟨⟨(R u84 Z905 84),Z6610,(R u84 Z905 84),(R u84 Z905 84)⟩,(R Z1867 u116 116),Z2826,Z5206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5350 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z969,Z6731,Z969,Z969⟩,Z1925,Z2888⟩,⟨⟨(R u71 Z321 71),(R Z5636 u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1207 u8 8) u20 20) u23 23),Z7048,(R (R (R Z1207 u8 8) u20 20) u23 23),(R (R (R Z1207 u8 8) u20 20) u23 23)⟩,(R u121 Z2112 121),Z3319⟩,⟨⟨(R u12 Z551 12),Z5809,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u126 Z1536 126),(R Z7823 u108 108),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u126 Z2377 126),Z3594⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R Z6218 u108 108),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,Z1764,Z2659,Z3861⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5429,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1049 u23 23),(R Z6791 u116 116),(R Z1049 u23 23),(R Z1049 u23 23)⟩,Z1969,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z369 71),(R Z5677 u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1277 121),Z7191,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2169,Z3382⟩,⟨⟨Z621,(R Z5869 u120 120),Z621,Z621⟩,(R u127 Z1598 127),(R u127 (R u111 Z2443 111) 127),Z3690⟩,⟨⟨(R u1 Z814 1),Z6370,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1817,Z2683,Z4666⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5504,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1076,Z6884,Z1076,Z1076⟩,(R u111 (R u71 Z2012 71) 111),(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨(R u12 Z452 12),(R Z5740 u120 120),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1352,(R Z7289 u108 108),Z1352,Z1352⟩,(R Z2239 u108 108),Z3491⟩,⟨⟨Z657,(R Z6022 u116 116),Z657,Z657⟩,(R u65 Z1701 65),(R u121 Z2542 121),Z3738⟩,⟨⟨(R Z885 u20 20),(R Z6486 u116 116),(R Z885 u20 20),(R Z885 u20 20)⟩,Z1833,(R Z2767 u125 125),Z5019⟩⟩,⟨⟨⟨Z287,(R Z5608 u96 96),Z287,Z287⟩,⟨Z1127,Z6911,Z1127,Z1127⟩,Z2057,(R u126 Z3207 126)⟩,⟨⟨(R Z490 u76 76),Z5774,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1447,(R (R Z7628 u108 108) u116 116),Z1447,Z1447⟩,(R u12 Z2258 12),Z3548⟩,⟨⟨Z703,Z6118,Z703,Z703⟩,Z1744,(R Z2608 u116 116),Z3806⟩,⟨⟨Z910,Z6630,Z910,Z910⟩,Z1871,(R (R Z2849 u23 23) u63 63),(R (R Z5244 u96 96) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5275,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z942 u20 20) u23 23),(R Z6658 u108 108),(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,Z1900,Z2864⟩,⟨⟨Z292,(R Z5617 u96 96),Z292,Z292⟩,⟨(R u71 Z1165 71),Z6950,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2071,(R u127 Z3255 127)⟩,⟨⟨Z509,Z5784,Z509,Z509⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z7728 u108 108) u116 116),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2295,Z3566⟩,⟨⟨(R u7 Z716 7),Z6146,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1753,Z2619,Z3825⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z5388,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z1002 84),(R Z6744 u108 108),(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R (R Z1948 u46 46) u54 54),(R u57 Z2941 57)⟩,⟨⟨(R u71 Z330 71),(R Z5645 u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1239 57),(R Z7080 u116 116),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u121 Z2125 121),Z3339⟩,⟨⟨(R u12 Z561 12),Z5826,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1553,(R Z7848 u116 116),Z1553,Z1553⟩,(R u126 Z2391 126),Z3613⟩,⟨⟨(R u12 Z771 12),Z6298,(R u12 Z771 12),(R u12 Z771 12)⟩,Z1788,(R Z2664 u116 116),Z3881⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5441 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1056,Z6856,Z1056,Z1056⟩,Z1975,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u65 Z418 65),Z5696,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z7233,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,Z2187,Z3437⟩,⟨⟨Z631,Z5970,Z631,Z631⟩,(R u64 Z1626 64),(R u111 Z2482 111),Z3708⟩,⟨⟨(R u65 Z845 65),(R Z6394 u116 116),(R u65 Z845 65),(R u65 Z845 65)⟩,Z1822,Z2735,Z4946⟩⟩,⟨⟨⟨(R Z189 u76 76),Z5549,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R Z1100 u30 30) u54 54),Z6889,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R u111 (R u71 Z2021 71) 111),(R u121 Z3058 121)⟩,⟨⟨Z459,(R Z5750 u120 120),Z459,Z459⟩,⟨(R Z1364 u28 28),Z7443,(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2247,Z3505⟩,⟨⟨Z679,Z6054,Z679,Z679⟩,Z1718,(R u121 Z2551 121),Z3776⟩,⟨⟨Z895,(R Z6518 u108 108),Z895,Z895⟩,Z1838,(R u126 Z2806 126),Z5040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5301,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z947 84),(R Z6682 u116 116),(R u84 Z947 84),(R u84 Z947 84)⟩,Z1914,(R u127 Z2869 127)⟩,⟨⟨(R Z296 u69 69),(R Z5623 u96 96),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u71 Z1172 71),Z7003,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R Z2080 u120 120),(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨(R Z541 u76 76),Z5796,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R Z1495 u125 125),Z7798,(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R (R (R Z2319 u46 46) u47 47) u61 61),Z3572⟩,⟨⟨(R u71 Z736 71),Z6166,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1757,Z2634,Z3837⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5405 u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u92 (R u84 Z1013 84) 92),Z6757,(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,Z1954,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u71 Z361 71),(R Z5660 u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1250 57),Z7123,(R u57 Z1250 57),(R u57 Z1250 57)⟩,Z2136,Z3357⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z5845,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,(R (R Z1577 u23 23) u63 63),(R u111 Z2431 111),Z3644⟩,⟨⟨Z788,Z6330,Z788,Z788⟩,Z1794,Z2669,(R Z4461 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5478 u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1064,Z6864,Z1064,Z1064⟩,(R u7 Z1984 7),Z3018⟩,⟨⟨(R u65 Z427 65),(R Z5705 u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u92 Z1315 92),(R Z7268 u108 108),(R u92 Z1315 92),(R u92 Z1315 92)⟩,(R Z2210 u47 47),Z3447⟩,⟨⟨(R Z646 u69 69),Z5986,(R Z646 u69 69),(R Z646 u69 69)⟩,(R u1 Z1672 1),(R u57 Z2509 57),Z3715⟩,⟨⟨(R u65 Z856 65),Z6422,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1826,(R (R Z2744 u54 54) u61 61),Z4964⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5582,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1110,Z6894,Z1110,Z1110⟩,Z2041,(R u64 Z3076 64)⟩,⟨⟨Z483,(R Z5758 u120 120),Z483,Z483⟩,⟨(R u92 Z1373 92),Z7482,(R u92 Z1373 92),(R u92 Z1373 92)⟩,(R u12 Z2251 12),Z3521⟩,⟨⟨Z690,Z6082,Z690,Z690⟩,Z1729,Z2576,Z3783⟩,⟨⟨(R u84 Z902 84),(R Z6586 u108 108),(R u84 Z902 84),(R u84 Z902 84)⟩,Z1857,(R u126 Z2818 126),Z5049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5345 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z954,(R Z6710 u116 116),Z954,Z954⟩,(R Z1922 u69 69),Z2885⟩,⟨⟨(R (R (R u7 Z317 7) u8 8) u23 23),(R Z5630 u96 96),(R (R (R u7 Z317 7) u8 8) u23 23),(R (R (R u7 Z317 7) u8 8) u23 23)⟩,⟨Z1197,Z7042,Z1197,Z1197⟩,(R u57 Z2086 57),(R u64 (R u62 Z3279 62) 64)⟩,⟨⟨(R u12 Z547 12),(R Z5804 u120 120),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R Z1499 u125 125),(R Z7808 u108 108),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u111 Z2334 111),Z3589⟩,⟨⟨(R u71 Z745 71),Z6190,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1761,Z2656,Z3854⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5412 u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1032,(R Z6762 u116 116),Z1032,Z1032⟩,Z1962,(R u121 Z2953 121)⟩,⟨⟨(R u71 Z365 71),(R Z5669 u120 120),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1271 121),(R Z7159 u108 108),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R Z2160 u58 58),Z3375⟩,⟨⟨Z609,Z5858,Z609,Z609⟩,(R u127 Z1594 127),(R u127 (R u111 Z2435 111) 127),Z3661⟩,⟨⟨(R (R Z809 u76 76) u96 96),Z6354,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,Z1814,Z2677,Z4582⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5496 u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1073 u69 69),(R Z6876 u116 116),(R Z1073 u69 69),(R Z1073 u69 69)⟩,(R u7 Z1996 7),(R u57 Z3032 57)⟩,⟨⟨Z436,Z5730,Z436,Z436⟩,⟨(R u92 Z1328 92),(R Z7279 u108 108),(R u92 Z1328 92),(R u92 Z1328 92)⟩,(R u111 Z2226 111),Z3458⟩,⟨⟨(R Z651 u69 69),Z6006,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u65 Z1695 65),(R u121 Z2535 121),Z3722⟩,⟨⟨Z881,Z6446,Z881,Z881⟩,Z1830,Z2761,(R Z4989 u96 96)⟩⟩,⟨⟨⟨(R Z269 u8 8),(R Z5596 u96 96),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1124,(R Z6899 u116 116),Z1124,Z1124⟩,(R Z2053 u8 8),(R u126 Z3204 126)⟩,⟨⟨(R Z487 u76 76),Z5769,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R (R Z7562 u108 108) u116 116),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,(R u12 Z2255 12),Z3545⟩,⟨⟨Z700,Z6102,Z700,Z700⟩,Z1740,(R (R Z2586 u54 54) u58 58),Z3800⟩,⟨⟨(R u84 Z906 84),(R Z6614 u108 108),(R u84 Z906 84),(R u84 Z906 84)⟩,(R (R Z1868 u108 108) u116 116),Z2828,Z5220⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5371,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z997 84),Z6733,(R u84 Z997 84),(R u84 Z997 84)⟩,Z1928,(R u64 Z2896 64)⟩,⟨⟨(R u71 Z322 71),(R Z5638 u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1209 84),(R Z7049 u108 108),(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R u121 Z2115 121),Z3321⟩,⟨⟨(R u12 Z553 12),Z5812,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u126 Z1544 126),(R Z7825 u116 116),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u126 Z2380 126),Z3595⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R Z6226 u116 116),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,Z1765,(R Z2660 u116 116),Z3864⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5434 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1050,Z6832,Z1050,Z1050⟩,Z1971,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z370 71),Z5678,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1279 121),(R Z7198 u108 108),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2171,Z3384⟩,⟨⟨Z624,Z5954,Z624,Z624⟩,(R Z1600 u96 96),(R u127 (R u111 Z2446 111) 127),Z3691⟩,⟨⟨(R u1 Z817 1),Z6374,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1818,(R Z2689 u20 20),(R Z4721 u120 120)⟩⟩,⟨⟨⟨Z141,(R Z5506 u120 120),Z141,Z141⟩,⟨Z1077,Z6885,Z1077,Z1077⟩,(R u71 Z2013 71),(R u121 Z3047 121)⟩,⟨⟨(R u12 Z453 12),Z5741,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1358,(R Z7373 u108 108),Z1358,Z1358⟩,Z2243,Z3495⟩,⟨⟨Z663,Z6026,Z663,Z663⟩,(R u65 Z1703 65),(R u121 Z2544 121),Z3739⟩,⟨⟨(R Z887 u20 20),Z6502,(R Z887 u20 20),(R Z887 u20 20)⟩,Z1834,(R Z2769 u125 125),(R Z5026 u120 120)⟩⟩,⟨⟨⟨Z288,(R Z5609 u96 96),Z288,Z288⟩,⟨Z1128,Z6912,Z1128,Z1128⟩,Z2058,(R u126 Z3208 126)⟩,⟨⟨Z491,(R Z5776 u120 120),Z491,Z491⟩,⟨Z1461,(R Z7669 u108 108),Z1461,Z1461⟩,Z2259,Z3550⟩,⟨⟨Z704,Z6122,Z704,Z704⟩,Z1746,(R Z2610 u116 116),Z3818⟩,⟨⟨Z915,Z6634,Z915,Z915⟩,Z1873,(R (R Z2850 u23 23) u63 63),(R Z5245 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5283,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z943 u23 23),(R Z6666 u116 116),(R Z943 u23 23),(R Z943 u23 23)⟩,Z1903,(R u127 Z2865 127)⟩,⟨⟨Z293,(R Z5619 u96 96),Z293,Z293⟩,⟨(R u71 Z1167 71),Z6973,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2074,(R u127 (R u111 Z3256 111) 127)⟩,⟨⟨Z512,(R Z5786 u120 120),Z512,Z512⟩,⟨Z1475,(R Z7772 u108 108),Z1475,Z1475⟩,Z2313,Z3568⟩,⟨⟨(R u7 Z719 7),Z6150,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1754,Z2620,Z3830⟩⟩,⟨⟨⟨Z35,(R Z5400 u120 120),Z35,Z35⟩,⟨(R u92 (R u84 Z1004 84) 92),(R Z6746 u116 116),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,(R (R Z1949 u46 46) u54 54),(R u57 Z2945 57)⟩,⟨⟨(R u71 Z331 71),(R (R Z5647 u96 96) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1242 57),(R Z7091 u108 108),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u121 Z2126 121),Z3351⟩,⟨⟨(R u12 Z564 12),Z5833,(R u12 Z564 12),(R u12 Z564 12)⟩,Z1554,(R u126 Z2393 126),Z3620⟩,⟨⟨Z774,Z6306,Z774,Z774⟩,Z1789,Z2665,(R Z4422 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5462,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1058,Z6858,Z1058,Z1058⟩,Z1976,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u65 Z421 65),Z5698,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z7234 u108 108),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R Z2188 u108 108),Z3439⟩,⟨⟨Z632,Z5974,Z632,Z632⟩,Z1659,(R u111 Z2489 111),Z3710⟩,⟨⟨(R u65 Z847 65),Z6398,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1823,(R (R Z2740 u54 54) u61 61),(R Z4949 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5557,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z6890,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R u71 Z2022 71),(R u121 Z3059 121)⟩,⟨⟨Z472,Z5754,Z472,Z472⟩,⟨(R Z1366 u28 28),(R Z7464 u108 108),(R Z1366 u28 28),(R Z1366 u28 28)⟩,Z2248,Z3506⟩,⟨⟨Z680,Z6058,Z680,Z680⟩,Z1723,Z2556,Z3778⟩,⟨⟨Z897,(R Z6526 u116 116),Z897,Z897⟩,Z1845,(R u126 Z2807 126),(R Z5044 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5305,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z948 84),Z6686,(R u84 Z948 84),(R u84 Z948 84)⟩,(R Z1919 u69 69),(R Z2874 u120 120)⟩,⟨⟨(R Z297 u69 69),(R Z5626 u96 96),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u71 Z1174 71),(R Z7023 u108 108),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R Z2081 u120 120),(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R Z543 u76 76),(R Z5799 u120 120),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R Z1496 u125 125),(R Z7799 u108 108),(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R (R Z2320 u46 46) u61 61),Z3574⟩,⟨⟨(R u71 Z739 71),Z6174,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1758,Z2651,Z3839⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5406,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u84 Z1019 84) u116 116),Z6758,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,Z1957,(R u121 Z2949 121)⟩,⟨⟨(R u71 Z362 71),Z5661,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1251 57),(R Z7124 u108 108),(R u57 Z1251 57),(R u57 Z1251 57)⟩,Z2151,Z3359⟩,⟨⟨Z599,(R Z5850 u120 120),Z599,Z599⟩,(R (R Z1579 u23 23) u63 63),(R u111 Z2432 111),Z3645⟩,⟨⟨Z799,(R Z6334 u108 108),Z799,Z799⟩,Z1797,Z2671,(R Z4462 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5486,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1067,(R Z6865 u108 108),Z1067,Z1067⟩,(R u7 Z1987 7),(R u57 Z3020 57)⟩,⟨⟨(R u65 Z428 65),(R Z5714 u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u92 Z1316 92),Z7272,(R u92 Z1316 92),(R u92 Z1316 92)⟩,(R Z2212 u47 47),Z3451⟩,⟨⟨(R Z647 u69 69),Z5994,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u65 Z1689 65),(R u57 Z2512 57),Z3716⟩,⟨⟨Z859,Z6430,Z859,Z859⟩,Z1827,Z2749,(R Z4966 u96 96)⟩⟩,⟨⟨⟨Z247,(R Z5584 u120 120),Z247,Z247⟩,⟨Z1119,Z6895,Z1119,Z1119⟩,Z2042,(R u64 Z3088 64)⟩,⟨⟨Z484,Z5759,Z484,Z484⟩,⟨(R u92 Z1375 92),(R (R Z7484 u108 108) u116 116),(R u92 Z1375 92),(R u92 Z1375 92)⟩,(R u12 Z2252 12),Z3522⟩,⟨⟨Z692,(R Z6086 u108 108),Z692,Z692⟩,Z1731,(R (R Z2581 u54 54) u58 58),Z3786⟩,⟨⟨(R u84 Z903 84),(R Z6594 u116 116),(R u84 Z903 84),(R u84 Z903 84)⟩,(R (R Z1865 u108 108) u116 116),(R Z2821 u120 120),Z5052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5348 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z958,Z6713,Z958,Z958⟩,(R Z1923 u69 69),(R u64 Z2886 64)⟩,⟨⟨(R u71 Z319 71),(R Z5634 u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1203 u8 8) u20 20) u23 23),Z7046,(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,(R u57 Z2089 57),(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨(R u12 Z548 12),Z5805,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u126 Z1533 126),(R Z7810 u116 116),(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R u111 Z2336 111),Z3591⟩,⟨⟨(R u111 (R u71 Z746 71) 111),Z6202,(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,Z1762,Z2657,Z3858⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5413,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1044 u23 23),Z6782,(R Z1044 u23 23),(R Z1044 u23 23)⟩,Z1963,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z367 71),Z5670,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1274 121),(R Z7163 u108 108),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R Z2161 u46 46) u58 58),Z3378⟩,⟨⟨Z615,(R Z5860 u120 120),Z615,Z615⟩,(R u127 Z1595 127),(R u127 (R u111 Z2437 111) 127),Z3671⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z6358,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,Z1815,Z2678,Z4614⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5497,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1074 u69 69),(R (R Z6879 u108 108) u116 116),(R Z1074 u69 69),(R Z1074 u69 69)⟩,(R u71 Z2007 71),(R u57 Z3033 57)⟩,⟨⟨Z440,Z5736,Z440,Z440⟩,⟨Z1339,(R Z7283 u108 108),Z1339,Z1339⟩,(R u111 Z2228 111),Z3472⟩,⟨⟨Z652,Z6010,Z652,Z652⟩,(R u65 Z1698 65),(R u121 Z2538 121),Z3733⟩,⟨⟨Z882,Z6450,Z882,Z882⟩,Z1831,Z2764,Z5015⟩⟩,⟨⟨⟨(R Z270 u8 8),(R (R Z5605 u96 96) u120 120),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1125,Z6900,Z1125,Z1125⟩,(R Z2055 u8 8),(R u126 Z3205 126)⟩,⟨⟨(R Z488 u76 76),(R Z5771 u120 120),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u92 (R u84 Z1435 84) 92),(R Z7608 u108 108),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,Z2256,Z3546⟩,⟨⟨Z701,Z6110,Z701,Z701⟩,Z1741,Z2596,Z3803⟩,⟨⟨Z907,(R Z6622 u116 116),Z907,Z907⟩,(R (R Z1869 u108 108) u116 116),(R (R Z2847 u23 23) u63 63),Z5233⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5376,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u92 (R u84 Z998 84) 92),Z6737,(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,Z1931,Z2897⟩,⟨⟨(R u71 Z327 71),(R (R Z5640 u96 96) u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1220 84),(R Z7051 u116 116),(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R u121 Z2117 121),Z3322⟩,⟨⟨(R u12 Z555 12),(R Z5814 u120 120),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u126 Z1545 126),(R (R Z7828 u108 108) u116 116),(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u126 Z2386 126),Z3596⟩,⟨⟨Z758,Z6230,Z758,Z758⟩,Z1773,(R Z2661 u116 116),Z3866⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5437 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1051,Z6834,Z1051,Z1051⟩,Z1972,(R u121 Z2962 121)⟩,⟨⟨Z387,Z5691,Z387,Z387⟩,⟨(R u121 Z1280 121),(R Z7200 u116 116),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2180,Z3385⟩,⟨⟨Z625,Z5958,Z625,Z625⟩,Z1614,(R u111 Z2449 111),Z3694⟩,⟨⟨(R u1 Z823 1),Z6378,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1819,(R Z2690 u20 20),(R Z4722 u120 120)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z5518 u96 96) u120 120),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1079,Z6886,Z1079,Z1079⟩,(R u71 Z2016 71),(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R u12 Z454 12),(R Z5744 u120 120),(R u12 Z454 12),(R u12 Z454 12)⟩,⟨Z1359,(R Z7379 u108 108),Z1359,Z1359⟩,Z2244,Z3498⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z6030,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,(R u65 Z1704 65),(R u121 Z2547 121),Z3756⟩,⟨⟨(R u84 Z891 84),Z6506,(R u84 Z891 84),(R u84 Z891 84)⟩,Z1835,(R Z2770 u125 125),Z5027⟩⟩,⟨⟨⟨Z289,(R Z5613 u96 96),Z289,Z289⟩,⟨(R u71 Z1158 71),(R Z6915 u116 116),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2061,(R u126 Z3209 126)⟩,⟨⟨(R Z492 u76 76),Z5777,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1464,(R (R Z7683 u108 108) u116 116),Z1464,Z1464⟩,(R u12 Z2260 12),Z3551⟩,⟨⟨Z705,Z6126,Z705,Z705⟩,Z1749,Z2611,Z3821⟩,⟨⟨Z917,(R Z6638 u108 108),Z917,Z917⟩,Z1876,(R (R Z2851 u23 23) u63 63),Z5248⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z5290,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z944 84),Z6670,(R u84 Z944 84),(R u84 Z944 84)⟩,Z1905,(R u127 Z2866 127)⟩,⟨⟨(R Z294 u69 69),(R Z5621 u96 96),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u71 Z1169 71),Z6983,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R Z2077 u120 120),(R u127 (R u111 Z3257 111) 127)⟩,⟨⟨Z535,(R Z5793 u120 120),Z535,Z535⟩,⟨Z1484,(R Z7778 u108 108),Z1484,Z1484⟩,(R (R (R Z2316 u46 46) u47 47) u61 61),Z3569⟩,⟨⟨(R u7 Z722 7),(R Z6154 u108 108),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1755,Z2623,Z3833⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5401,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u92 (R u84 Z1007 84) 92),Z6749,(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,(R (R Z1950 u46 46) u54 54),(R u57 Z2946 57)⟩,⟨⟨(R u71 Z332 71),(R Z5648 u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1244 57),(R Z7103 u108 108),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u121 Z2128 121),Z3352⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z5835 u120 120),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,Z1556,(R u126 Z2394 126),Z3633⟩,⟨⟨(R u12 Z777 12),Z6318,(R u12 Z777 12),(R u12 Z777 12)⟩,Z1790,Z2667,(R (R Z4458 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5471,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1060,(R Z6859 u108 108),Z1060,Z1060⟩,Z1977,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u65 Z422 65),(R Z5699 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1313 u30 30) u58 58),Z7243,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,Z2189,Z3443⟩,⟨⟨Z635,Z5978,Z635,Z635⟩,(R u1 Z1663 1),(R (R Z2506 u108 108) u128 128),Z3712⟩,⟨⟨(R u65 Z849 65),Z6414,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1824,(R (R Z2741 u54 54) u61 61),Z4950⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5570,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z6892,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,(R u111 (R u71 Z2023 71) 111),(R u121 Z3060 121)⟩,⟨⟨Z473,Z5755,Z473,Z473⟩,⟨(R u92 Z1370 92),(R Z7470 u108 108),(R u92 Z1370 92),(R u92 Z1370 92)⟩,(R u12 Z2249 12),Z3517⟩,⟨⟨Z683,Z6074,Z683,Z683⟩,Z1724,Z2560,Z3780⟩,⟨⟨Z899,Z6530,Z899,Z899⟩,Z1848,(R u126 Z2815 126),Z5045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5308,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z950 84),(R (R Z6694 u108 108) u116 116),(R u84 Z950 84),(R u84 Z950 84)⟩,(R Z1920 u69 69),(R u64 Z2883 64)⟩,⟨⟨(R Z298 u69 69),(R Z5628 u96 96),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u71 Z1175 71),(R (R Z7032 u108 108) u116 116),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R Z2082 u120 120),(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨(R Z544 u76 76),Z5800,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R Z1497 u125 125),(R Z7801 u116 116),(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u111 Z2323 111),Z3578⟩,⟨⟨(R u111 (R u71 Z740 71) 111),Z6178,(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,Z1759,Z2652,Z3840⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5409 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1023,Z6759,Z1023,Z1023⟩,Z1960,(R u121 Z2951 121)⟩,⟨⟨(R u71 Z363 71),Z5663,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1268 121),(R Z7148 u108 108),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R (R Z2157 u46 46) u58 58),Z3372⟩,⟨⟨Z603,(R Z5854 u120 120),Z603,Z603⟩,Z1591,(R u127 (R u111 Z2433 111) 127),Z3649⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z6342 u116 116),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,Z1799,Z2672,(R Z4463 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5491 u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1070 u69 69),(R Z6867 u116 116),(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u7 Z1990 7),(R u57 Z3021 57)⟩,⟨⟨(R u65 Z430 65),Z5715,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u92 Z1317 92),(R Z7274 u108 108),(R u92 Z1317 92),(R u92 Z1317 92)⟩,Z2213,Z3454⟩,⟨⟨(R Z649 u69 69),Z5998,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u65 Z1692 65),(R u57 Z2516 57),Z3718⟩,⟨⟨Z864,(R Z6434 u108 108),Z864,Z864⟩,Z1828,Z2757,(R Z4985 u96 96)⟩⟩,⟨⟨⟨Z267,(R Z5589 u96 96),Z267,Z267⟩,⟨Z1121,Z6896,Z1121,Z1121⟩,Z2047,(R (R Z3095 u28 28) u58 58)⟩,⟨⟨Z485,Z5766,Z485,Z485⟩,⟨Z1393,Z7513,Z1393,Z1393⟩,Z2253,Z3530⟩,⟨⟨Z693,(R Z6094 u116 116),Z693,Z693⟩,Z1734,(R (R Z2582 u54 54) u58 58),Z3795⟩,⟨⟨(R u84 Z904 84),Z6602,(R u84 Z904 84),(R u84 Z904 84)⟩,(R Z1866 u108 108),Z2825,(R Z5054 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5349 u96 96) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z961,Z6716,Z961,Z961⟩,Z1924,(R u64 Z2887 64)⟩,⟨⟨(R u71 Z320 71),(R (R Z5635 u96 96) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1205 u8 8) u20 20) u23 23),Z7047,(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R (R Z1205 u8 8) u20 20) u23 23)⟩,(R u57 Z2095 57),Z3318⟩,⟨⟨(R u12 Z550 12),(R Z5808 u120 120),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u126 Z1535 126),(R (R Z7813 u108 108) u116 116),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R Z2346 u125 125),Z3593⟩,⟨⟨(R u71 Z748 71),Z6206,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1763,Z2658,Z3859⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5415 u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1046 u23 23),(R Z6789 u108 108),(R Z1046 u23 23),(R Z1046 u23 23)⟩,Z1968,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z368 71),Z5673,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1276 121),(R (R Z7168 u108 108) u116 116),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2162 u46 46) u58 58),Z3380⟩,⟨⟨Z620,(R Z5866 u120 120),Z620,Z620⟩,(R u127 Z1597 127),(R u127 (R u111 Z2439 111) 127),Z3675⟩,⟨⟨Z811,Z6366,Z811,Z811⟩,Z1816,Z2680,(R Z4662 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5500 u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1075 u69 69),(R Z6883 u116 116),(R Z1075 u69 69),(R Z1075 u69 69)⟩,(R u71 Z2010 71),(R u57 Z3034 57)⟩,⟨⟨(R u12 Z443 12),Z5738,(R u12 Z443 12),(R u12 Z443 12)⟩,⟨Z1341,(R (R Z7288 u108 108) u116 116),Z1341,Z1341⟩,(R u111 Z2233 111),Z3489⟩,⟨⟨Z654,(R Z6014 u108 108),Z654,Z654⟩,(R u65 Z1700 65),(R u121 Z2541 121),Z3737⟩,⟨⟨Z883,(R Z6478 u108 108),Z883,Z883⟩,Z1832,(R Z2766 u125 125),(R Z5018 u120 120)⟩⟩,⟨⟨⟨Z285,(R Z5606 u96 96),Z285,Z285⟩,⟨Z1126,Z6902,Z1126,Z1126⟩,(R Z2056 u8 8),(R u126 Z3206 126)⟩,⟨⟨(R Z489 u76 76),Z5772,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R u92 (R Z1443 u76 76) 92) u96 96),(R Z7614 u108 108),(R (R u92 (R Z1443 u76 76) 92) u96 96),(R (R u92 (R Z1443 u76 76) 92) u96 96)⟩,(R u12 Z2257 12),Z3547⟩,⟨⟨Z702,Z6114,Z702,Z702⟩,Z1743,(R Z2607 u116 116),Z3805⟩,⟨⟨Z908,Z6626,Z908,Z908⟩,(R (R Z1870 u108 108) u116 116),(R Z2848 u23 23),(R Z5243 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5379 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z999 84),Z6741,(R u84 Z999 84),(R u84 Z999 84)⟩,Z1937,(R u64 Z2898 64)⟩,⟨⟨(R u71 Z328 71),(R Z5641 u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1232 u96 96) u120 120),Z7071,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,(R u121 Z2119 121),Z3326⟩,⟨⟨(R u12 Z557 12),(R Z5820 u120 120),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u126 Z1546 126),(R Z7832 u116 116),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u126 Z2388 126),Z3609⟩,⟨⟨Z768,(R Z6286 u116 116),Z768,Z768⟩,Z1779,(R Z2662 u116 116),Z3868⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5439 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1053,(R Z6835 u108 108),Z1053,Z1053⟩,Z1973,(R u121 Z2963 121)⟩,⟨⟨(R u1 Z398 1),Z5693,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1282,Z7209,Z1282,Z1282⟩,(R Z2183 u108 108),Z3386⟩,⟨⟨Z626,Z5962,Z626,Z626⟩,(R u64 Z1615 64),Z2454,Z3696⟩,⟨⟨(R u65 Z840 65),Z6382,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1820,(R Z2691 u20 20),(R Z4723 u120 120)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z5519 u96 96),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1082,Z6887,Z1082,Z1082⟩,(R u111 (R u71 Z2018 71) 111),(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨(R u12 Z456 12),Z5745,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R Z1362 u28 28),(R Z7381 u116 116),(R Z1362 u28 28),(R Z1362 u28 28)⟩,Z2245,Z3500⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z6046,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,Z1706,(R u121 Z2548 121),Z3763⟩,⟨⟨(R u84 Z892 84),Z6510,(R u84 Z892 84),(R u84 Z892 84)⟩,Z1836,(R Z2771 u125 125),Z5034⟩⟩,⟨⟨⟨Z290,(R (R Z5614 u96 96) u120 120),Z290,Z290⟩,⟨(R u71 Z1161 71),(R Z6930 u116 116),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2067,(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,⟨⟨Z493,(R Z5780 u120 120),Z493,Z493⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z7708 u108 108),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u12 Z2261 12),Z3563⟩,⟨⟨(R u7 Z707 7),Z6138,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1750,(R Z2612 u116 116),Z3823⟩,⟨⟨(R (R Z938 u20 20) u23 23),(R Z6646 u116 116),(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,Z1879,(R u127 Z2862 127),Z5266⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22821 ok22821)
