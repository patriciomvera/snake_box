import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s39287 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211591) (lf 8191327230915257237530) (lf 57349)) (node (lf 2885984291) (lf 9150359765465805717532) (lf 2885984291) (lf 2885984291)) (node (lf 1630279) (lf 918834384642424884) (lf 1630279) (lf 1630279)) (node (lf 1099008066820260036) (lf 9150612004428334268512) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1188972292932182022) (lf 3408241) (lf 8191327257303536304202) (lf 1188972292932182022)) (node (lf 8633859947400709554314) (lf 8486484144393913319452) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 62128917192783) (lf 1026943867054456884) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175177901) (lf 1103512760522489876) (lf 16175177901) (lf 16175177901))) (node (node (lf 14027202705) (lf 94567060111404) (lf 14027202705) (lf 14027202705)) (node (lf 1080969475564880016) (lf 15301640232) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 135804653084887) (lf 8043699256020504772672) (lf 135804653084887) (lf 135804653084887)) (node (lf 1108019663920054450) (lf 1103503967650562116) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 118759605043336) (lf 14362435670) (lf 118759605043336) (lf 118759605043336)) (node (lf 11732696719620923834398) (lf 9371810775139363586092) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 14832738461) (lf 126459138850916) (lf 14832738461) (lf 14832738461)) (node (lf 3260681) (lf 6051225687487578062860) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1204357) (lf 3260753) (lf 999917870841004064) (lf 1204357)) (node (lf 55528894308389) (lf 7084369465202851627036) (lf 55528894308389) (lf 55528894308389)) (node (lf 129206375243971) (lf 1026926274868150324) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407143297191) (lf 1103458883646619656) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 95117487743109) (lf 3416479) (lf 95117487743109) (lf 95117487743109)) (node (lf 130304007577765) (lf 9371981903129110954012) (lf 130304007577765) (lf 130304007577765)) (node (lf 1728595) (lf 1144042956669141044) (lf 1728595) (lf 1728595)) (node (lf 110621361578709332299202606) (lf 1103475377529241626) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 14161207443) (lf 1116987274916986924) (lf 14161207443) (lf 14161207443)) (node (lf 34638307581975) (lf 1117015860944044072) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777753) (lf 8634058116775067467840) (lf 1777753) (lf 1777753)) (node (lf 16712130791) (lf 8190984947447971807240) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143888236557) (lf 1008922873824018516) (lf 18143888236557) (lf 18143888236557)) (node (lf 140200551833759) (lf 8486421102795223040044) (lf 140200551833759) (lf 140200551833759)) (node (lf 140202833862871) (lf 8855401037858544992332) (lf 140202833862871) (lf 140202833862871)) (node (lf 3227925) (lf 7010555458514021908492) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1409359877) (lf 3359067) (lf 891813892429758502) (lf 1409359877)) (node (lf 88859811120682653817520134) (lf 9371810766343270563868) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912724082885) (lf 17046683700) (lf 114912724082885) (lf 114912724082885)) (node (lf 8121098281) (lf 1103463281961631756) (lf 8121098281) (lf 8121098281))) (node (node (lf 647185) (lf 819740903148535836) (lf 647185) (lf 647185)) (node (lf 4228243495) (lf 1053936877918584872) (lf 4228243495) (lf 4228243495)) (node (lf 8043744303020015894674) (lf 136351656640566) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1144045712696983726) (lf 134706147213344) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 117108525670533) (lf 128651921014836) (lf 117108525670533) (lf 117108525670533)) (node (lf 7010591510958326464662) (lf 981879282806980652) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272277) (lf 128656551526476) (lf 15101272277) (lf 15101272277)) (node (lf 136905573990584) (lf 7305649318299359805448) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 990878240020267148) (lf 1117015861950873696) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 6644359235) (lf 8634040091381441675308) (lf 6644359235) (lf 6644359235)) (node (lf 53332287299617) (lf 9150566961834990714964) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211553) (lf 972858889278324756) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13221666949) (lf 3375461) (lf 7969903263730184568880) (lf 13221666949)) (node (lf 3288670245) (lf 9371864809538799108124) (lf 3288670245) (lf 3288670245)) (node (lf 8117504253868195217548) (lf 1117009263874179124) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130307900137643) (lf 1103512759985618956) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1187857) (lf 94567328481320) (lf 1187857) (lf 1187857)) (node (lf 62126769446953) (lf 136347495333928) (lf 62126769446953) (lf 62126769446953)) (node (lf 9002984002601856041108) (lf 9150593966940080570422) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 974947) (lf 134702523826218) (lf 974947) (lf 974947))) (node (node (lf 7896026205551422750854) (lf 1144014369970962486) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12752142490) (lf 8486322023603420708908) (lf 12752142490) (lf 12752142490)) (node (lf 122610245001371) (lf 128657222615126) (lf 122610245001371) (lf 122610245001371)) (node (lf 140204243271870) (lf 855785093397463048) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 12819095703) (lf 1035913683047612444) (lf 12819095703) (lf 12819095703)) (node (lf 11953940561512599404548) (lf 8486529189186280128556) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6778806307) (lf 9371981935014948159574) (lf 6778806307) (lf 6778806307)) (node (lf 3277107) (lf 6494001593950499291158) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 548869) (lf 3342663) (lf 936839987327189024) (lf 548869)) (node (lf 11476967587) (lf 10469408796) (lf 11476967587) (lf 11476967587)) (node (lf 12027736550504854511622) (lf 1008906378532012084) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1099008066820014244) (lf 9150639026026098540640) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 352267) (lf 3391859) (lf 352267) (lf 352267)) (node (lf 26941055131661) (lf 9371927859933582409756) (lf 26941055131661) (lf 26941055131661)) (node (lf 101553901350691461298487312) (lf 1144037459110920244) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 8855504637150434525356) (lf 1103475377260806166) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1812111379) (lf 864785695515344940) (lf 1812111379) (lf 1812111379)) (node (lf 3691405347) (lf 16643981352) (lf 3691405347) (lf 3691405347)) (node (lf 122609976631495) (lf 7896161332227578953792) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023543) (lf 1103500669920936016) (lf 2023543) (lf 2023543))) (node (node (lf 10404368998033204142090) (lf 15033524320) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 12953575583) (lf 119858310889516) (lf 12953575583) (lf 12953575583)) (node (lf 69825498701915) (lf 139653278580836) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195149) (lf 7305604284502109274124) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1204359) (lf 3391829) (lf 855785095276511268) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 9371765730346996776988) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1053954476615417994) (lf 1116998268757737524) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1108012517094375590) (lf 134699301470216) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 112711552868493) (lf 3441023) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062946280693907620) (lf 9150666010240467468316) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5704933395) (lf 105565330604086) (lf 5704933395) (lf 5704933395)) (node (lf 132507192090799) (lf 1103496268250480666) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1220629) (lf 1105972) (lf 1220629) (lf 1220629)) (node (lf 101717107957927) (lf 1080990361923141672) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769429) (lf 8634103152771341254720) (lf 66526963769429) (lf 66526963769429)) (node (lf 17114783959) (lf 6493920521460625080328) (lf 17114783959) (lf 17114783959))) (node (node (lf 1946378253) (lf 1144030862041055243) (lf 1946378253) (lf 1946378253)) (node (lf 35738356162593) (lf 7896161321232462676012) (lf 35738356162593) (lf 35738356162593)) (node (lf 122610245099679) (lf 9150593979034708475980) (lf 122610245099679) (lf 122610245099679)) (node (lf 3211543) (lf 8191264172823892541452) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2483134469) (lf 3490139) (lf 999900283486847014) (lf 2483134469)) (node (lf 819750800901554310) (lf 119857237147676) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121509793849541) (lf 1008918473160097844) (lf 121509793849541) (lf 121509793849541)) (node (lf 1925227) (lf 1103472078054785036) (lf 1925227) (lf 1925227))) (node (node (lf 647199) (lf 918820094950866972) (lf 647199) (lf 647199)) (node (lf 12819243183) (lf 100059182432296) (lf 12819243183) (lf 12819243183)) (node (lf 48933972254741) (lf 9371900852629469298742) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856716849) (lf 1103486373316771876) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10256632915856606773254) (lf 136347495333899) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653869361651826838) (lf 1053936877918650412) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 117661971955796) (lf 1794139) (lf 1794139)) (node (lf 16376496348) (lf 7010510420318724866056) (lf 16376496348) (lf 16376496348))) (node (node (lf 2214846487) (lf 1117019160754192486) (lf 2214846487) (lf 2214846487)) (node (lf 15235326147) (lf 8265123224305089069100) (lf 15235326147) (lf 15235326147)) (node (lf 123710025212113) (lf 8855491114249139077204) (lf 123710025212113) (lf 123710025212113)) (node (lf 3195173) (lf 7305658332095684329492) (lf 3195173) (lf 3195173)))) (node (node (node (lf 73735) (lf 3228009) (lf 972885284000301124) (lf 73735)) (node (lf 10994466657705893576714) (lf 8412670146501176623132) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8707854109071898083468) (lf 1026938369496236084) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 129207851638955) (lf 1103472078591655956) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 5435957261) (lf 9328558120) (lf 5435957261) (lf 5435957261)) (node (lf 91882494649641645491159056) (lf 12885426216) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 52232775721031) (lf 116561118134336) (lf 52232775721031) (lf 52232775721031)) (node (lf 679987) (lf 134702926594110) (lf 679987) (lf 679987))) (node (node (lf 12416376969) (lf 12886040640) (lf 12416376969) (lf 12416376969)) (node (lf 532533) (lf 9371765739143089799212) (lf 532533) (lf 532533)) (node (lf 999920078253801626) (lf 123159932829786) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3162371) (lf 8191246156226359771144) (lf 3162371) (lf 3162371))) (node (node (lf 35736342749213) (lf 774704901304713244) (lf 35736342749213) (lf 35736342749213)) (node (lf 125907840311491) (lf 9371972904725949218860) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369789635) (lf 8855446081551400173658) (lf 15369789635) (lf 15369789635)) (node (lf 3424565) (lf 8191102048734865047574) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 286731) (lf 3293515) (lf 111063023042592) (lf 286731)) (node (lf 12013854883) (lf 981870486713958428) (lf 12013854883) (lf 12013854883)) (node (lf 126458200121478) (lf 1116992771199516724) (lf 126458200121478) (lf 126458200121478)) (node (lf 6912794663) (lf 9150621013826612281444) (lf 6912794663) (lf 6912794663))) (node (node (lf 1400971) (lf 3375481) (lf 1400971) (lf 1400971)) (node (lf 26941055082509) (lf 9150593952646429409308) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085556881) (lf 1117018059967332404) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129856929839) (lf 1103490770423824406) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 5570224147) (lf 981879282806915079) (lf 5570224147) (lf 5570224147)) (node (lf 12282388643) (lf 1008922871206674472) (lf 12282388643) (lf 12282388643)) (node (lf 122609976533143) (lf 8486457142587358347328) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121147447) (lf 5460866824533992112136) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537361555) (lf 15436177510) (lf 10537361555) (lf 10537361555)) (node (lf 140200686117039) (lf 128654404042796) (lf 140200686117039) (lf 140200686117039)) (node (lf 69825364451415) (lf 139653412798566) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162383) (lf 8781343810401557757964) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335435) (lf 3359063) (lf 8191264186018032074788) (lf 1335435)) (node (lf 125355869642914) (lf 7896071240443822080028) (lf 125355869642914) (lf 125355869642914)) (node (lf 1679437) (lf 14362001460) (lf 1679437) (lf 1679437)) (node (lf 8121016421) (lf 134702523547656) (lf 8121016421) (lf 8121016421))) (node (node (lf 112711552966797) (lf 85770966892555) (lf 112711552966797) (lf 112711552966797)) (node (lf 1433647) (lf 819749693805658152) (lf 1433647) (lf 1433647)) (node (lf 14698586323) (lf 112162400469046) (lf 14698586323) (lf 14698586323)) (node (lf 140203773485287) (lf 134701985955872) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 10182836931262867980292) (lf 117656804573236) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 135802505339063) (lf 1117024657037197352) (lf 135802505339063) (lf 135802505339063)) (node (lf 1549304248956297300) (lf 8634112159970596012096) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 16577650871) (lf 693629111553441800) (lf 16577650871) (lf 16577650871))) (node (node (lf 1946329101) (lf 1080981567373705302) (lf 1946329101) (lf 1946329101)) (node (lf 106115624272048) (lf 8486457131592242069548) (lf 106115624272048) (lf 106115624272048)) (node (lf 1008928926708973726) (lf 8043744303011894837332) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3326231) (lf 6125012668180596998164) (lf 3326231) (lf 3326231)))) (node (node (node (lf 9463472261) (lf 3277151) (lf 8191246172719034187814) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 128653330300956) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121510062301381) (lf 1117004865827602484) (lf 121510062301381) (lf 121510062301381)) (node (lf 58830516477995) (lf 134702523580428) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1302673) (lf 1026906486007955484) (lf 1302673) (lf 1302673)) (node (lf 16040452267) (lf 116553870114856) (lf 16040452267) (lf 16040452267)) (node (lf 1531272257522401300) (lf 8855401025763917086774) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 132507192107185) (lf 1103496268921569316) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10671546515) (lf 864791193073483830) (lf 10671546515) (lf 10671546515)) (node (lf 16711622839) (lf 7084369473998944649260) (lf 16711622839) (lf 16711622839)) (node (lf 1558297154224209946) (lf 128657088397396) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 1720444884563640382) (lf 8191102041038283653128) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 4228112411) (lf 1144050653854679160) (lf 4228112411) (lf 4228112411)) (node (lf 14161633475) (lf 8855419034664868462636) (lf 14161633475) (lf 14161633475)) (node (lf 123709958095064) (lf 8412697199984778100822) (lf 123709958095064) (lf 123709958095064)) (node (lf 3260711) (lf 7305793440084505690132) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1122439) (lf 3441003) (lf 1071965575314260038) (lf 1122439)) (node (lf 11745468587) (lf 9371900838335818137628) (lf 11745468587) (lf 11745468587)) (node (lf 7449747535) (lf 1144031961552699444) (lf 7449747535) (lf 7449747535)) (node (lf 1062978719843958954) (lf 134702523645972) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 3288604689) (lf 116557292929064) (lf 3288604689) (lf 3288604689)) (node (lf 106114751766673) (lf 1035933474257109032) (lf 106114751766673) (lf 106114751766673)) (node (lf 47834326425623) (lf 125357211287616) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007251) (lf 134704134553680) (lf 2007251) (lf 2007251))) (node (node (lf 14563844233) (lf 1116998270033264704) (lf 14563844233) (lf 14563844233)) (node (lf 434205) (lf 7896071249239915102252) (lf 434205) (lf 434205)) (node (lf 14832853205) (lf 136354072559706) (lf 14832853205) (lf 14832853205)) (node (lf 3350935) (lf 8781650052977196253192) (lf 3350935) (lf 3350935))) (node (node (lf 10625612834976808796176) (lf 7527046286976412385308) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 125907840311429) (lf 8855491092258906521644) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504007331) (lf 9150621008329054142554) (lf 15504007331) (lf 15504007331)) (node (lf 3162431) (lf 8191327228716233981974) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 548899) (lf 3490125) (lf 936856480001851424) (lf 548899)) (node (lf 8338730055520019054755) (lf 1053928081825628188) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979639883) (lf 954868679756480564) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407143526599) (lf 9150666050922397696102) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 81000833945388945089052676) (lf 3506553) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390292621) (lf 9150611967044938924060) (lf 97318390292621) (lf 97318390292621)) (node (lf 123159329734800) (lf 1117019159478976564) (lf 123159329734800) (lf 123159329734800)) (node (lf 69826438324327) (lf 1103512760656707606) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 12013707411) (lf 1053936877918584839) (lf 12013707411) (lf 12013707411)) (node (lf 3557187621) (lf 1117010363385823272) (lf 3557187621) (lf 3557187621)) (node (lf 9076798002144061571222) (lf 9371900858127027437632) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986798679) (lf 6124949611188743929864) (lf 7986798679) (lf 7986798679))) (node (node (lf 14698111123) (lf 16644137080) (lf 14698111123) (lf 14698111123)) (node (lf 17114325175) (lf 7896125292435443646508) (lf 17114325175) (lf 17114325175)) (node (lf 105785658223678075989245982) (lf 136355548954736) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3293455) (lf 972854491231813644) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597603) (lf 3211609) (lf 7010555472807673069606) (lf 1597603)) (node (lf 125355869642884) (lf 8486367050803601473564) (lf 125355869642884) (lf 125355869642884)) (node (lf 44535388872717) (lf 15435874356) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121016361) (lf 1103496267042521096) (lf 8121016361) (lf 8121016361))) (node (node (lf 7527046286980976582794) (lf 774704906874748956) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7449485359) (lf 963864884028997672) (lf 7449485359) (lf 7449485359)) (node (lf 14430134467) (lf 125356540198966) (lf 14430134467) (lf 14430134467)) (node (lf 1144046262788374758) (lf 134703730999328) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 117108525670547) (lf 123154362794036) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015642841239) (lf 11543150636) (lf 105015642841239) (lf 105015642841239)) (node (lf 136904298930391) (lf 117661435084876) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905708437720) (lf 999873890375434248) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 121506572181645) (lf 1035947770123173978) (lf 121506572181645) (lf 121506572181645)) (node (lf 1597507) (lf 9371900847131911159852) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 9150548947436481200212) (lf 1843297) (lf 1843297)) (node (lf 3277083) (lf 738671705165398036) (lf 3277083) (lf 3277083)))) (node (node (node (lf 10000375941) (lf 3408225) (lf 909828291610361904) (lf 10000375941)) (node (lf 26940786663433) (lf 7896125283639350624284) (lf 26940786663433) (lf 26940786663433)) (node (lf 130306155323533) (lf 1008922871206674484) (lf 130306155323533) (lf 130306155323533)) (node (lf 1630361895557480490) (lf 1103492968776024076) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1302663) (lf 1116978478555529244) (lf 1302663) (lf 1302663)) (node (lf 1450033) (lf 125351036878888) (lf 1450033) (lf 1450033)) (node (lf 119311307415701) (lf 8486484158687564480566) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507124990128) (lf 134702523793446) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 14429708439) (lf 963870384875814966) (lf 14429708439) (lf 14429708439)) (node (lf 12819259547) (lf 7896026213243641315372) (lf 12819259547) (lf 12819259547)) (node (lf 121510733439179) (lf 119861129461846) (lf 121510733439179) (lf 121510733439179)) (node (lf 140204310388927) (lf 828759097586614280) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 6375858207) (lf 10469310492) (lf 6375858207) (lf 6375858207)) (node (lf 55531042086981) (lf 8634085127377715462188) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859683) (lf 8412724221582542372950) (lf 1859683) (lf 1859683)) (node (lf 3244331) (lf 8191291198819703324692) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1122313) (lf 3244399) (lf 8191327250706466537534) (lf 1122313)) (node (lf 15772000427) (lf 9150548916650155622428) (lf 15772000427) (lf 15772000427)) (node (lf 6375989319) (lf 1053962166686400564) (lf 6375989319) (lf 6375989319)) (node (lf 15906726093) (lf 1103492969312894996) (lf 15906726093) (lf 15906726093))) (node (node (lf 11879456909) (lf 126453166161960) (lf 11879456909) (lf 11879456909)) (node (lf 864788446912544912) (lf 14227767336) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 103367511405016791359471638) (lf 136352327729216) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023603) (lf 1103496270666399806) (lf 2023603) (lf 2023603))) (node (node (lf 118757323341960) (lf 14227767303) (lf 118757323341960) (lf 118757323341960)) (node (lf 69823350956087) (lf 8486367059599694495788) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101305037) (lf 128657893703776) (lf 15101305037) (lf 15101305037)) (node (lf 3383707) (lf 7453151215494289850380) (lf 3383707) (lf 3383707))) (node (node (lf 10625756967207516225552) (lf 8412490002516081475612) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1026932878448541828) (lf 9372026947921477763116) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6778560549) (lf 9150666044325327929434) (lf 6778560549) (lf 6778560549)) (node (lf 3195205) (lf 972862187813208090) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 90117) (lf 3227975) (lf 792724797103849504) (lf 90117)) (node (lf 2886000675) (lf 9371720694350722990108) (lf 2886000675) (lf 2886000675)) (node (lf 12027664488512300269574) (lf 954863182198259764) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1099008066820260004) (lf 9150621011627589025888) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 79174032212100) (lf 3457393) (lf 79174032212100) (lf 79174032212100)) (node (lf 1417261) (lf 8634058096983858167836) (lf 1417261) (lf 1417261)) (node (lf 62128917192781) (lf 1053965465221333044) (lf 62128917192781) (lf 62128917192781)) (node (lf 15906676941) (lf 134700240994326) (lf 15906676941) (lf 15906676941))) (node (node (lf 936845489248239752) (lf 94561490010123) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1080969475564863632) (lf 15435874344) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 122610110881943) (lf 8633995066380284166208) (lf 122610110881943) (lf 122610110881943)) (node (lf 2040053) (lf 1103512763743715396) (lf 2040053) (lf 2040053))) (node (node (lf 1269787) (lf 14630838362) (lf 1269787) (lf 1269787)) (node (lf 96114251527134608588390430) (lf 112161729380396) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 8265136760400524181660) (lf 128658162139236) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3293449) (lf 6125012663782550487052) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335429) (lf 3293521) (lf 828753601907441700) (lf 1335429)) (node (lf 55528894341157) (lf 100066027552796) (lf 55528894341157) (lf 55528894341157)) (node (lf 129207314784459) (lf 1035933474257109044) (lf 129207314784459) (lf 129207314784459)) (node (lf 1108016365720846534) (lf 1103463281693196296) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 112709673787525) (lf 3359103) (lf 112709673787525) (lf 112709673787525)) (node (lf 130304007577741) (lf 8855491083462813499420) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839167571) (lf 1117024657037197364) (lf 5839167571) (lf 5839167571)) (node (lf 110621361574202983892762670) (lf 134702523695130) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 12013756563) (lf 1144008872412823596) (lf 12013756563) (lf 12013756563)) (node (lf 11437512784544503578662) (lf 1035953265466703912) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332287348821) (lf 8855419045659984740416) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130775) (lf 5682263782215928414216) (lf 16712130775) (lf 16712130775))) (node (node (lf 2214830107) (lf 1035944471588290644) (lf 2214830107) (lf 2214830107)) (node (lf 9371810785588483047582) (lf 8633995055385167888428) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 123710025162911) (lf 9150548943038434689100) (lf 123710025162911) (lf 123710025162911)) (node (lf 3277077) (lf 855785093665898508) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483101701) (lf 3391835) (lf 909828290939273254) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 112160655638556) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 121510062301387) (lf 954875276826345524) (lf 121510062301387) (lf 121510062301387)) (node (lf 1621361844068073572) (lf 1103464381473275916) (lf 1621361844068073572) (lf 1621361844068073572))) (node (node (lf 647179) (lf 864776899422322716) (lf 647179) (lf 647179)) (node (lf 7449600047) (lf 1080958476085461032) (lf 7449600047) (lf 7449600047)) (node (lf 1744981) (lf 139650191573046) (lf 1744981) (lf 1744981)) (node (lf 1974385) (lf 1103473179177041956) (lf 1974385) (lf 1974385))) (node (node (lf 954848892909928580) (lf 131948911951879) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651925158) (lf 1008900880973856812) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711885013) (lf 131955086458956) (lf 16711885013) (lf 16711885013)) (node (lf 2007277) (lf 8781388844198808289288) (lf 2007277) (lf 2007277))) (node (node (lf 120956816359564) (lf 1144037459715145824) (lf 120956816359564) (lf 120956816359564)) (node (lf 13356277955) (lf 8855401020266358947884) (lf 13356277955) (lf 13356277955)) (node (lf 1585320401457315920) (lf 8412724220483030745172) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3244321) (lf 999880487445200916) (lf 3244321) (lf 3244321)))) (node (node (node (lf 13221798021) (lf 3391845) (lf 8191327243009885143088) (lf 13221798021)) (node (lf 2751766537) (lf 7896161312436369653788) (lf 2751766537) (lf 2751766537)) (node (lf 8707800064226900869260) (lf 1144030862041055284) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131407411962059) (lf 1103464382010146836) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1140957193) (lf 3489988615) (lf 1140957193) (lf 1140957193)) (node (lf 91880723694654925561987088) (lf 139646432870440) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 9003002017000365523092) (lf 9371981917422762115126) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 974931) (lf 1103489672254357546) (lf 974931) (lf 974931))) (node (node (lf 10134659209) (lf 12885426183) (lf 10134659209) (lf 10134659209)) (node (lf 12752076954) (lf 8633895976193365557292) (lf 12752076954) (lf 12752076954)) (node (lf 120410684874907) (lf 131955757547606) (lf 120410684874907) (lf 120410684874907)) (node (lf 140204243140798) (lf 972878683709308936) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 14966579351) (lf 1080949679992406044) (lf 14966579351) (lf 14966579351)) (node (lf 11953940565910645915652) (lf 8634103141776224976940) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7181492323) (lf 8855491115348650704982) (lf 7181492323) (lf 7181492323)) (node (lf 3309875) (lf 828753600967917590) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 155655) (lf 3162443) (lf 972868784883023904) (lf 155655)) (node (lf 12013838499) (lf 918820090991247388) (lf 12013838499) (lf 12013838499)) (node (lf 127008023044291) (lf 1026920777309929524) (lf 127008023044291) (lf 127008023044291)) (node (lf 1892455) (lf 9150666047623862812768) (lf 1892455) (lf 1892455))) (node (node (lf 614411) (lf 3424627) (lf 614411) (lf 614411)) (node (lf 3020251173) (lf 8412724189696705167388) (lf 3020251173) (lf 3020251173)) (node (lf 12396716473473078771728) (lf 1035953265466703924) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1957999) (lf 134702523662358) (lf 1957999) (lf 1957999))) (node (node (lf 3422724115) (lf 11543830572) (lf 3422724115) (lf 3422724115)) (node (lf 3691405331) (lf 17046683688) (lf 3691405331) (lf 3691405331)) (node (lf 122609976631447) (lf 8043735284817523802176) (lf 122609976631447) (lf 122609976631447)) (node (lf 8523817079) (lf 1103503968455868496) (lf 8523817079) (lf 8523817079))) (node (node (lf 10404368998033136959498) (lf 15301927012) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 17114341567) (lf 123156845821996) (lf 17114341567) (lf 17114341567)) (node (lf 53332690001999) (lf 128658296356966) (lf 53332690001999) (lf 53332690001999)) (node (lf 3244301) (lf 7674539165976971395084) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335431) (lf 3424597) (lf 936849888569327652) (lf 1335431)) (node (lf 125905692565667) (lf 105563585773596) (lf 125905692565667) (lf 125905692565667)) (node (lf 1053962173263995018) (lf 1144019866924613684) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 1108016365720617126) (lf 1103472077786349576) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 95118293049477) (lf 3473791) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062946280693907596) (lf 9372026939125384740892) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6107619411) (lf 7822284278442500816950) (lf 6107619411) (lf 6107619411)) (node (lf 140203907735783) (lf 134701180551200) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 46732801122323) (lf 1138740) (lf 46732801122323) (lf 46732801122323)) (node (lf 101717107957911) (lf 1117019159478976552) (lf 101717107957911) (lf 101717107957911)) (node (lf 1549291054346977364) (lf 8855464081656258527296) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 17114783927) (lf 8191020976244990836744) (lf 17114783927) (lf 17114783927))) (node (node (lf 18143888187405) (lf 981902375571374166) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362477601) (lf 8043735273822407524396) (lf 4362477601) (lf 4362477601)) (node (lf 140202699612319) (lf 9371981929517390020684) (lf 140202699612319) (lf 140202699612319)) (node (lf 3227927) (lf 8191327223218675843084) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4630618117) (lf 3162463) (lf 1071957877524906022) (lf 4630618117)) (node (lf 1035923583015338118) (lf 123155772080156) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 112713566560397) (lf 1026932871938015284) (lf 112713566560397) (lf 112713566560397)) (node (lf 61030076801099) (lf 1103473177566429196) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 81605370723245044590002182) (lf 954848891969896476) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040468655) (lf 105557411659816) (lf 16040468655) (lf 16040468655)) (node (lf 1531272257522516036) (lf 8043744286519220420662) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 7583965233) (lf 1103489671851704356) (lf 7583965233) (lf 7583965233))) (node (node (lf 10256777031044682629126) (lf 136348770959412) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9076653868811560468630) (lf 1080958476085526572) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909840411) (lf 123159530176596) (lf 52232909840411) (lf 52232909840411)) (node (lf 2089087) (lf 7305658325498614562824) (lf 2089087) (lf 2089087))) (node (node (lf 4228128799) (lf 1144040758250029158) (lf 4228128799) (lf 4228128799)) (node (lf 13624729795) (lf 8412697176895033917484) (lf 13624729795) (lf 13624729795)) (node (lf 123710025179345) (lf 9150639019429028773972) (lf 123710025179345) (lf 123710025179345)) (node (lf 3162407) (lf 8191102047635353419796) (lf 3162407) (lf 3162407)))) (node (node (node (lf 188423) (lf 3309929) (lf 1071964475802632260) (lf 188423)) (node (lf 90068884478223274941366282) (lf 8634031075386093895708) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465227) (lf 1053959967663112244) (lf 5436465227) (lf 5436465227)) (node (lf 1071986469458690250) (lf 1103473178103300116) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 2214731785) (lf 105562444922920) (lf 2214731785) (lf 2214731785)) (node (lf 106114751783085) (lf 954868679756480552) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232775720983) (lf 117660629778496) (lf 52232775720983) (lf 52232775720983)) (node (lf 1666396739890462770) (lf 134703329247300) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14563860617) (lf 963875882433953856) (lf 14563860617) (lf 14563860617)) (node (lf 532525) (lf 105564659515436) (lf 532525) (lf 532525)) (node (lf 990912328639266970) (lf 125358956118106) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3260675) (lf 8781541966586139164680) (lf 3260675) (lf 3260675))) (node (node (lf 53328528793629) (lf 6715389547731715719196) (lf 53328528793629) (lf 53328528793629)) (node (lf 125908377182403) (lf 8634112148975479734316) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789603) (lf 9150593986731289870426) (lf 15369789603) (lf 15369789603)) (node (lf 3359031) (lf 891813891356016662) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 548875) (lf 3342667) (lf 118759604551712) (lf 548875)) (node (lf 15235080355) (lf 1008892084880834588) (lf 15235080355) (lf 15235080355)) (node (lf 1035945575395639430) (lf 1144014369366392884) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 61029808365639) (lf 9150666049822886068324) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1663115) (lf 3408249) (lf 1663115) (lf 1663115)) (node (lf 3288702989) (lf 9371954881531346681884) (lf 3288702989) (lf 3288702989)) (node (lf 132505178579089) (lf 1144039658134208564) (lf 132505178579089) (lf 132505178579089)) (node (lf 69826572574823) (lf 1103496267982045206) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 3422773267) (lf 981879285827190828) (lf 3422773267) (lf 3422773267)) (node (lf 12282388627) (lf 1117009263874179112) (lf 12282388627) (lf 12282388627)) (node (lf 135804653068439) (lf 8634031095177303195712) (lf 135804653068439) (lf 135804653068439)) (node (lf 8523800679) (lf 5682227753418909384712) (lf 8523800679) (lf 8523800679))) (node (node (lf 120407060603027) (lf 16107233392) (lf 120407060603027) (lf 120407060603027)) (node (lf 140200686117023) (lf 131952938975276) (lf 140200686117023) (lf 140200686117023)) (node (lf 69825364451407) (lf 131957099724906) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211535) (lf 738667307118886924) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597579) (lf 3424599) (lf 8191327236412815376420) (lf 1597579)) (node (lf 1026915284114751620) (lf 8043645193033766928412) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388921925) (lf 14630469684) (lf 44535388921925) (lf 44535388921925)) (node (lf 6913040425) (lf 1103486371437723656) (lf 6913040425) (lf 6913040425))) (node (node (lf 6346382602072256233604) (lf 9060122635) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288719403) (lf 864785690750451752) (lf 3288719403) (lf 3288719403)) (node (lf 14295916739) (lf 116560447045686) (lf 14295916739) (lf 14295916739)) (node (lf 131407411994799) (lf 16443179040) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10182981046450943836164) (lf 119852807651335) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 101717107859607) (lf 1144050653250650152) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622509781) (lf 9150639008433912496192) (lf 123709622509781) (lf 123709622509781)) (node (lf 9372063017957162926262) (lf 6125012661583527231496) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 86322065875085) (lf 1080981567642140758) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953567416) (lf 8634031084182186917932) (lf 12953567416) (lf 12953567416)) (node (lf 1144037465621479582) (lf 8265105231896812109908) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3162395) (lf 828747003763834900) (lf 3162395) (lf 3162395)))) (node (node (node (lf 10000343173) (lf 3318163) (lf 7969903258232626429990) (lf 10000343173)) (node (lf 26940786663461) (lf 131951865233436) (lf 26940786663461) (lf 26940786663461)) (node (lf 130306155323589) (lf 1144026463994478644) (lf 130306155323589) (lf 130306155323589)) (node (lf 1630363545429098570) (lf 1103486371706159116) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1433745) (lf 1035913685262712860) (lf 1433745) (lf 1433745)) (node (lf 12819226791) (lf 117653515960360) (lf 12819226791) (lf 12819226791)) (node (lf 119311307530437) (lf 9150548930943806783542) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507191877809) (lf 1103500666968145956) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12282159251) (lf 12214919222) (lf 12282159251) (lf 12282159251)) (node (lf 16711688377) (lf 100067101294636) (lf 16711688377) (lf 16711688377)) (node (lf 1558295504352788506) (lf 131955623329876) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 1720444884563509310) (lf 8781397851398063046664) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 6375596059) (lf 774704900767809564) (lf 6375596059) (lf 6375596059)) (node (lf 15235375299) (lf 9150566939844758159404) (lf 15235375299) (lf 15235375299)) (node (lf 123709958095056) (lf 8486484176279750525014) (lf 123709958095056) (lf 123709958095056)) (node (lf 3309863) (lf 8191237155624174780436) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1237127) (lf 3457387) (lf 972888582535184458) (lf 1237127)) (node (lf 129204361732267) (lf 8043744272225569259548) (lf 129204361732267) (lf 129204361732267)) (node (lf 5302214727) (lf 1008926169741606964) (lf 5302214727) (lf 5302214727)) (node (lf 1071985919098699946) (lf 1103486372243030036) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 5436088337) (lf 117656804573224) (lf 5436088337) (lf 5436088337)) (node (lf 132504104607917) (lf 1116998268757737512) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232641372183) (lf 126456722931776) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007219) (lf 134704671424600) (lf 2007219) (lf 2007219))) (node (node (lf 14564139157) (lf 1144019867529101376) (lf 14564139157) (lf 14564139157)) (node (lf 368669) (lf 8043645201829859950636) (lf 368669) (lf 368669)) (node (lf 14832853197) (lf 139652607492186) (lf 14832853197) (lf 14832853197)) (node (lf 3449251) (lf 6051198665889813790732) (lf 3449251) (lf 3449251))) (node (node (lf 10625756950164884652048) (lf 7822194192156302082076) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 125908377182341) (lf 9150638997438796218412) (lf 125908377182341) (lf 125908377182341)) (node (lf 15772442819) (lf 9371981937213971415130) (lf 15772442819) (lf 15772442819)) (node (lf 3277119) (lf 738675003700281370) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178833) (lf 972885277557686304) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 1080949679992504348) (lf 1351717) (lf 1351717)) (node (lf 99739700883462732043010058) (lf 963875879145439284) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407143526567) (lf 9150666053121420951658) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 81000834017446539126980612) (lf 3539321) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304007577771) (lf 9371972895929856196636) (lf 130304007577771) (lf 130304007577771)) (node (lf 131955422757008) (lf 1144040757645852724) (lf 131955422757008) (lf 131955422757008)) (node (lf 69826438324303) (lf 134700509429786) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14161191059) (lf 1053936879865249836) (lf 14161191059) (lf 14161191059)) (node (lf 3557072917) (lf 1053962166686400552) (lf 3557072917) (lf 3557072917)) (node (lf 9076770979996205891734) (lf 8043744292016778559552) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986798647) (lf 6272523563778688778248) (lf 7986798647) (lf 7986798647))) (node (node (lf 8043492070650799079562) (lf 17046757502) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 17114325167) (lf 8043699245025388494892) (lf 17114325167) (lf 17114325167)) (node (lf 123710025195735) (lf 139654083887216) (lf 123710025195735) (lf 123710025195735)) (node (lf 3326223) (lf 6494001588452941152268) (lf 3326223) (lf 3326223)))) (node (node (node (lf 7158066364012550996100) (lf 3227993) (lf 8191147093527231856678) (lf 7158066364012550996100)) (node (lf 56628540153895) (lf 8633941003393546321948) (lf 56628540153895) (lf 56628540153895)) (node (lf 1495239061920104516) (lf 15704342580) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 8121098341) (lf 1103500665089097736) (lf 8121098341) (lf 8121098341))) (node (node (lf 139275) (lf 774704907143184412) (lf 139275) (lf 139275)) (node (lf 3154468903) (lf 1008900880973791272) (lf 3154468903) (lf 3154468903)) (node (lf 14430134419) (lf 126456051843126) (lf 14430134419) (lf 14430134419)) (node (lf 1080995317913796782) (lf 134704133701664) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10537312389) (lf 125353386082356) (lf 10537312389) (lf 10537312389)) (node (lf 100617327796375) (lf 918828887084269612) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272279) (lf 123158993305676) (lf 15101272279) (lf 15101272279)) (node (lf 136905708437688) (lf 6272631650169745866760) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 86321998758028) (lf 1053962168632688730) (lf 86321998758028) (lf 86321998758028)) (node (lf 4765294659) (lf 8043744281021662281772) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018385) (lf 9371909876321398472788) (lf 53332690018385) (lf 53332690018385)) (node (lf 3293467) (lf 747678904554356756) (lf 3293467) (lf 3293467)))) (node (node (node (lf 11074117765) (lf 3440993) (lf 936849889374634032) (lf 11074117765)) (node (lf 3288670247) (lf 8486421093999130017820) (lf 3288670247) (lf 3288670247)) (node (lf 121509793800333) (lf 1026937269984591924) (lf 121509793800333) (lf 121509793800333)) (node (lf 13355938164155175485482) (lf 1103496267310956556) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1433735) (lf 1116978478823964700) (lf 1433735) (lf 1433735)) (node (lf 62126769446959) (lf 126450682724392) (lf 62126769446959) (lf 62126769446959)) (node (lf 121510330671253) (lf 8634058111277509328950) (lf 121510330671253) (lf 121510330671253)) (node (lf 1085498367919390896) (lf 1103490771497566246) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14429905047) (lf 981884783385329718) (lf 14429905047) (lf 14429905047)) (node (lf 12819194011) (lf 8043600165833586163756) (lf 12819194011) (lf 12819194011)) (node (lf 121510733373595) (lf 123159664394326) (lf 121510733373595) (lf 121510733373595)) (node (lf 140204310257855) (lf 7010555456314998652936) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10671579287) (lf 954848888546983964) (lf 10671579287) (lf 10671579287)) (node (lf 55531042021381) (lf 8855446056262632734764) (lf 55531042021381) (lf 55531042021381)) (node (lf 6913040483) (lf 8486511197877514797142) (lf 6913040483) (lf 6913040483)) (node (lf 3309867) (lf 6125012669280108625942) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9740061023700435124228) (lf 3285391) (lf 8191291225207982391364) (lf 9740061023700435124228)) (node (lf 11745452195) (lf 9371909845535072895004) (lf 11745452195) (lf 11745452195)) (node (lf 7449731143) (lf 1080983764853276724) (lf 7449731143) (lf 7449731143)) (node (lf 15906726061) (lf 1103496267847827476) (lf 15906726061) (lf 15906726061))) (node (node (lf 14026940557) (lf 136348770959400) (lf 14026940557) (lf 14026940557)) (node (lf 1080969475564880044) (lf 14362001448) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 122610110882003) (lf 139650862661696) (lf 122610110882003) (lf 122610110882003)) (node (lf 1859795) (lf 1103500668712976446) (lf 1859795) (lf 1859795))) (node (node (lf 118759605059732) (lf 14228185172) (lf 118759605059732) (lf 118759605059732)) (node (lf 69823350956063) (lf 8633941012189639344172) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101304989) (lf 131956428636256) (lf 15101304989) (lf 15101304989)) (node (lf 3178761) (lf 7674512144379207122956) (lf 3178761) (lf 3178761))) (node (node (lf 10625756967207516209168) (lf 8486276978811053899804) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1026937276495052932) (lf 9372062976718496792620) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1603336999258325028) (lf 9372026973210245202010) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3227973) (lf 6494001596149522546714) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 155653) (lf 3260743) (lf 101166210138144) (lf 155653)) (node (lf 3422904355) (lf 819740897712701468) (lf 3422904355) (lf 3422904355)) (node (lf 12027736546106338197510) (lf 963870381587218484) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1099004218327990436) (lf 9371981940512506298464) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 106507) (lf 3482023) (lf 106507) (lf 106507)) (node (lf 26941055131685) (lf 8855419025868775440412) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396644407632502292496) (lf 1080987063388209204) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 15906676909) (lf 1103472078725873686) (lf 15906676909) (lf 15906676909))) (node (node (lf 1204243) (lf 94567328546860) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 15704342568) (lf 1466419) (lf 1466419)) (node (lf 135804250415303) (lf 9150503900445091135552) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007269) (lf 1103512763877933126) (lf 2007269) (lf 2007269))) (node (node (lf 10404098780955983101962) (lf 15033171975) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12953575607) (lf 116559775957036) (lf 12953575607) (lf 12953575607)) (node (lf 1826911) (lf 131956697071716) (lf 1826911) (lf 1826911)) (node (lf 3326217) (lf 6493947545257412608012) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597573) (lf 3342673) (lf 8781397866791225835556) (lf 1597573)) (node (lf 55528894275589) (lf 7527091322972686172188) (lf 55528894275589) (lf 55528894275589)) (node (lf 129207314768067) (lf 1053947873035026484) (lf 129207314768067) (lf 129207314768067)) (node (lf 1108016365720846502) (lf 1103464381204840456) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 95118293082253) (lf 3383707) (lf 95118293082253) (lf 95118293082253)) (node (lf 130303739076749) (lf 9150638988642703196188) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107603027) (lf 1144046255204073524) (lf 6107603027) (lf 6107603027)) (node (lf 132507192090855) (lf 1103486372645683226) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 14161240211) (lf 100064618266676) (lf 14161240211) (lf 14161240211)) (node (lf 11437512784544503578646) (lf 1080989262411497512) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526426882133) (lf 9150566950839874437184) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130743) (lf 666607513789169672) (lf 16712130743) (lf 16712130743))) (node (node (lf 15944730714125) (lf 1117009264881107028) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581121) (lf 9150503889449974857772) (lf 1581121) (lf 1581121)) (node (lf 140202833862815) (lf 9371909871923351961676) (lf 140202833862815) (lf 140202833862815)) (node (lf 3326229) (lf 972878683977744396) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630585349) (lf 3440987) (lf 936849888703545382) (lf 4630585349)) (node (lf 127005875298467) (lf 116558702215196) (lf 127005875298467) (lf 127005875298467)) (node (lf 130306155323595) (lf 963882476215304244) (lf 130306155323595) (lf 130306155323595)) (node (lf 1621357445350457384) (lf 1103466580496564236) (lf 1621357445350457384) (lf 1621357445350457384))) (node (node (lf 385031) (lf 10470088732) (lf 385031) (lf 385031)) (node (lf 11879702699) (lf 1116987273641295912) (lf 11879702699) (lf 11879702699)) (node (lf 48933972369429) (lf 9150503894947532996662) (lf 48933972369429) (lf 48933972369429)) (node (lf 7584211025) (lf 1103475378200330276) (lf 7584211025) (lf 7584211025))) (node (node (lf 1237015) (lf 136347495333895) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 1026915279751774252) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711950553) (lf 136353133035596) (lf 16711950553) (lf 16711950553)) (node (lf 2007261) (lf 6272640657369000624136) (lf 2007261) (lf 2007261))) (node (node (lf 1302559) (lf 1117018061242564708) (lf 1302559) (lf 1302559)) (node (lf 13624713411) (lf 9150548925446248644652) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401457315872) (lf 9150593983432754987092) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3277089) (lf 6494001592850987663380) (lf 3277089) (lf 3277089)))) (node (node (node (lf 7231862348606289805445) (lf 3424613) (lf 891817192172601406) (lf 7231862348606289805445)) (node (lf 3288670217) (lf 8043735265026314502172) (lf 3288670217) (lf 3288670217)) (node (lf 8707854109071898132620) (lf 981902372551442484) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131407411962027) (lf 1103466581033435156) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 2214731789) (lf 9060122664) (lf 2214731789) (lf 2214731789)) (node (lf 91882494582086001678942224) (lf 12214255656) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9003002018649834291348) (lf 9371999931821271629878) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 974899) (lf 1103490771766001706) (lf 974899) (lf 974899))) (node (node (lf 12416376981) (lf 12886007872) (lf 12416376981) (lf 12416376981)) (node (lf 11946770586) (lf 8855256905078282829868) (lf 11946770586) (lf 11946770586)) (node (lf 999920078253867210) (lf 136353804124246) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 140203706269886) (lf 999900281473581064) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 14966841503) (lf 1116978477548240924) (lf 14966841503) (lf 14966841503)) (node (lf 11953940565911115702276) (lf 8855464070661142249516) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 15504023779) (lf 9150639020528540401750) (lf 15504023779) (lf 15504023779)) (node (lf 3375413) (lf 7305658333195195957270) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 548871) (lf 3195211) (lf 999890383049900064) (lf 548871)) (node (lf 15235063971) (lf 954848888547082268) (lf 15235063971) (lf 15235063971)) (node (lf 117661100425350) (lf 1053942375476805684) (lf 117661100425350) (lf 117661100425350)) (node (lf 7449927751) (lf 9372026976508780085344) (lf 7449927751) (lf 7449927751))) (node (node (lf 1155211) (lf 3506547) (lf 1155211) (lf 1155211)) (node (lf 24741897609229) (lf 8634085118581622439964) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396716473473078755344) (lf 1053967664244621364) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 62129856929895) (lf 1103486372377247766) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 5570207763) (lf 11543863340) (lf 5570207763) (lf 5570207763)) (node (lf 11289650596080848748562) (lf 1117004865827602472) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 118211661586583) (lf 8265096213702441074752) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147495) (lf 1103512764549021776) (lf 8121147495) (lf 8121147495))) (node (node (lf 10671595675) (lf 15301959780) (lf 10671595675) (lf 10671595675)) (node (lf 106115691372719) (lf 125355869110316) (lf 106115691372719) (lf 106115691372719)) (node (lf 69825498701911) (lf 131956831289446) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260685) (lf 7969687071156861091852) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597575) (lf 3473749) (lf 972878685588357156) (lf 1597575)) (node (lf 125905692565637) (lf 7527136358968959959068) (lf 125905692565637) (lf 125905692565637)) (node (lf 8634058123378647646346) (lf 13690830900) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 9076870067985174806694) (lf 1103473177297993736) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112710479093893) (lf 3506559) (lf 112710479093893) (lf 112710479093893)) (node (lf 1062944631225090188) (lf 9372062967922403770396) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5839151123) (lf 7896071254737473241142) (lf 5839151123) (lf 5839151123)) (node (lf 132507192058031) (lf 134701314785312) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 46732801187861) (lf 112159514787892) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015777091751) (lf 1117021358502264872) (lf 105015777091751) (lf 105015777091751)) (node (lf 1549304248486510676) (lf 9150611986836148224064) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 16577781975) (lf 6124994647185017716744) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214830101) (lf 1008923973335646294) (lf 2214830101) (lf 2214830101)) (node (lf 106115691389105) (lf 8265096202707324796972) (lf 106115691389105) (lf 106115691389105)) (node (lf 140202699579551) (lf 9150639015030982262860) (lf 140202699579551) (lf 140202699579551)) (node (lf 3277079) (lf 7231799298206673846292) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630683653) (lf 3211615) (lf 8191210143922015158310) (lf 4630683653)) (node (lf 1035927981061849222) (lf 125354795368476) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121509793849485) (lf 1035940071326974004) (lf 121509793849485) (lf 121509793849485)) (node (lf 61030076801067) (lf 1103475376589717516) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1187979) (lf 963856091224653852) (lf 1187979) (lf 1187979)) (node (lf 11745452199) (lf 426024) (lf 11745452199) (lf 11745452199)) (node (lf 1531272257522515988) (lf 8412679167994082541622) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1657386792661942320) (lf 1103490771363348516) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10256777044238822162438) (lf 139647037456436) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12953526455) (lf 1116987273641361452) (lf 12953526455) (lf 12953526455)) (node (lf 1558297154224275530) (lf 125358553464916) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 69826438225983) (lf 7453232278088559411208) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 6375612447) (lf 1117021359509012586) (lf 6375612447) (lf 6375612447)) (node (lf 14161600707) (lf 8486484153190006341676) (lf 14161600707) (lf 14161600707)) (node (lf 123709890961617) (lf 9150666041026793046100) (lf 123709890961617) (lf 123709890961617)) (node (lf 3211559) (lf 936849887495585812) (lf 3211559) (lf 3211559)))) (node (node (node (lf 319495) (lf 3359083) (lf 972886383511928902) (lf 319495)) (node (lf 10994736874783114616842) (lf 8855392004271011168284) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 5436465223) (lf 1080981565829988404) (lf 5436465223) (lf 5436465223)) (node (lf 1071986469458690218) (lf 1103475377126588436) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 3288473609) (lf 1105960) (lf 3288473609) (lf 3288473609)) (node (lf 132503030849709) (lf 981890277923356712) (lf 132503030849709) (lf 132503030849709)) (node (lf 48934106488855) (lf 119859653066816) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023669) (lf 134703463465030) (lf 2023669) (lf 2023669))) (node (node (lf 14564139159) (lf 1026926277485690944) (lf 14564139159) (lf 14564139159)) (node (lf 532509) (lf 7527136367765052981292) (lf 532509) (lf 532509)) (node (lf 999919527894007962) (lf 126458467762266) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3318163) (lf 7969903241739952013320) (lf 3318163) (lf 3318163))) (node (node (lf 53328528777233) (lf 7084324429206577840156) (lf 53328528777233) (lf 53328528777233)) (node (lf 125908377247941) (lf 8855473077860397006892) (lf 125908377247941) (lf 125908377247941)) (node (lf 15772475619) (lf 8855464095949909688410) (lf 15772475619) (lf 15772475619)) (node (lf 3424567) (lf 999900282413105174) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 286739) (lf 3391821) (lf 122058139484192) (lf 286739)) (node (lf 12013887651) (lf 1026906483658752028) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 12885426228) (lf 1663051) (lf 1663051)) (node (lf 56631493189671) (lf 9372026978707803340900) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1155085) (lf 3424633) (lf 1155085) (lf 1155085)) (node (lf 3020201997) (lf 8634103132980131954716) (lf 3020201997) (lf 3020201997)) (node (lf 132506252353681) (lf 1053968763756265524) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129856897071) (lf 1103500666028621846) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10134659219) (lf 981879282806915083) (lf 10134659219) (lf 10134659219)) (node (lf 1466531) (lf 1144030862041055272) (lf 1466531) (lf 1466531)) (node (lf 9076798002144061571270) (lf 8855392024062220468288) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8523800663) (lf 630578716770140168) (lf 8523800663) (lf 8523800663))) (node (node (lf 14698127515) (lf 16107266160) (lf 14698127515) (lf 14698127515)) (node (lf 12819292335) (lf 136350985551916) (lf 12819292335) (lf 12819292335)) (node (lf 105784551419033653416149022) (lf 136355146301546) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244303) (lf 747674506507845644) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335443) (lf 3490135) (lf 828755801064947750) (lf 1335443)) (node (lf 125355399856260) (lf 8265006121918684200988) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535388921869) (lf 15033172020) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121098343) (lf 1103489669972656136) (lf 8121098343) (lf 8121098343))) (node (node (lf 7526974222789667537028) (lf 1105931) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288719399) (lf 11543085096) (lf 3288719399) (lf 3288719399)) (node (lf 14295916691) (lf 119858981978166) (lf 14295916691) (lf 14295916691)) (node (lf 140203773485231) (lf 134702925594656) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10537312403) (lf 119855827861556) (lf 10537312403) (lf 10537312403)) (node (lf 135802102669479) (lf 819749693805723692) (lf 135802102669479) (lf 135802102669479)) (node (lf 136903762043093) (lf 9371999937318829768768) (lf 136903762043093) (lf 136903762043093)) (node (lf 2039929) (lf 747672307484590088) (lf 2039929) (lf 2039929))) (node (node (lf 121506572230805) (lf 1117010364392734806) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953567408) (lf 8855392013067104190508) (lf 12953567408) (lf 12953567408)) (node (lf 1144037465621446814) (lf 8412679184486756958292) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3195163) (lf 7969687075554907602964) (lf 3195163) (lf 3195163)))) (node (node (node (lf 11074084997) (lf 3342687) (lf 8191327237512327004198) (lf 11074084997)) (node (lf 22542605918217) (lf 136349911810076) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912724033677) (lf 963886874261880884) (lf 114912724033677) (lf 114912724033677)) (node (lf 1630363545429098538) (lf 1103489670241091596) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1302667) (lf 1053928083772227612) (lf 1302667) (lf 1302667)) (node (lf 16040452263) (lf 119852807651368) (lf 16040452263) (lf 16040452263)) (node (lf 117112149942421) (lf 9371909859828724056118) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507057660081) (lf 1103503965503078436) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14429642899) (lf 12214951990) (lf 14429642899) (lf 14429642899)) (node (lf 136352328261814) (lf 7527091331768779194412) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610379350219) (lf 136353669906516) (lf 122610379350219) (lf 122610379350219)) (node (lf 1720444884026638398) (lf 6494019600652427411464) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 4228112407) (lf 85765396955164) (lf 4228112407) (lf 4228112407)) (node (lf 1613893) (lf 9371927868729675431980) (lf 1613893) (lf 1613893)) (node (lf 123709958062288) (lf 8855419057754612645974) (lf 123709958062288) (lf 123709958062288)) (node (lf 3162411) (lf 8191246162823429537812) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1368199) (lf 3506539) (lf 999917876880851032) (lf 1368199)) (node (lf 11611234467) (lf 8265105201110486532124) (lf 11611234467) (lf 11611234467)) (node (lf 6375989323) (lf 1026940568519524404) (lf 6375989323) (lf 6375989323)) (node (lf 16175177963) (lf 1103489670777962516) (lf 16175177963) (lf 16175177963))) (node (node (lf 5436219409) (lf 119855827861544) (lf 5436219409) (lf 5436219409)) (node (lf 132503030833297) (lf 1144019866924613672) (lf 132503030833297) (lf 132503030833297)) (node (lf 103367511432038939215151174) (lf 128655746220096) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023651) (lf 134705074077790) (lf 2023651) (lf 2023651))) (node (node (lf 14564139145) (lf 1144019866924613643) (lf 14564139145) (lf 14564139145)) (node (lf 1564735) (lf 8265006130714777223212) (lf 1564735) (lf 1564735)) (node (lf 14832853149) (lf 125359358771296) (lf 14832853149) (lf 14832853149)) (node (lf 3482023) (lf 6124985642184786214924) (lf 3482023) (lf 3482023))) (node (node (lf 10625756967207516225564) (lf 7895981168451274506268) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1026937276964839618) (lf 9371999926323713490988) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15772442787) (lf 8855491117547673960538) (lf 15772442787) (lf 15772442787)) (node (lf 3350935) (lf 747682203089240090) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1106053) (lf 3211601) (lf 999906875724562464) (lf 1106053)) (node (lf 29140078370853) (lf 1116978477548339228) (lf 29140078370853) (lf 29140078370853)) (node (lf 99740291179273090748661770) (lf 981890277923356724) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 127008828350631) (lf 9372026982006338224234) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 81000834017453136398098442) (lf 3187075) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 95119232770189) (lf 8634112140179386712092) (lf 95119232770189) (lf 95119232770189)) (node (lf 1080987069898653840) (lf 1080992560946430004) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 69826438324271) (lf 1103472078994309146) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10403111059) (lf 1053936877918584843) (lf 10403111059) (lf 10403111059)) (node (lf 1387137825643986964) (lf 1117012562409111592) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9076798002144061472918) (lf 8634040102376557953088) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986667575) (lf 6493884492663606050824) (lf 7986667575) (lf 7986667575))) (node (node (lf 1286173) (lf 963886877550231636) (lf 1286173) (lf 1286173)) (node (lf 17114325151) (lf 8265060173910305767468) (lf 17114325151) (lf 17114325151)) (node (lf 140202833862875) (lf 139654620758136) (lf 140202833862875) (lf 140202833862875)) (node (lf 3178773) (lf 828753600296828940) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1089541) (lf 3277145) (lf 855785095410728998) (lf 1089541)) (node (lf 88858040197222780681601030) (lf 8855301932278463594524) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1495239061920104460) (lf 16107044916) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 7584129065) (lf 1103503963624030216) (lf 7584129065) (lf 7584129065))) (node (node (lf 253969) (lf 85770967089180) (lf 253969) (lf 253969)) (node (lf 4228243499) (lf 1026915279751708712) (lf 4228243499) (lf 4228243499)) (node (lf 14698569923) (lf 128655075131446) (lf 14698569923) (lf 14698569923)) (node (lf 1144046262788374702) (lf 134704670638112) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 14295474325) (lf 125353654517812) (lf 14295474325) (lf 14295474325)) (node (lf 105015642742935) (lf 954857684640104492) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711885015) (lf 125358016593996) (lf 16711885015) (lf 16711885015)) (node (lf 1121531563521802424) (lf 6493992579054663139336) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 120956816408724) (lf 1144034161180262490) (lf 120956816408724) (lf 120956816408724)) (node (lf 5033730115) (lf 8265105209906579554348) (lf 5033730115) (lf 5033730115)) (node (lf 53332690018337) (lf 8265123246295321624660) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326235) (lf 101165002129428) (lf 3326235) (lf 3326235)))) (node (node (node (lf 13221601413) (lf 3490145) (lf 999900284157935664) (lf 13221601413)) (node (lf 2751782921) (lf 8633995046589074866204) (lf 2751782921) (lf 2751782921)) (node (lf 130305886822541) (lf 1053958868151468084) (lf 130305886822541) (lf 130305886822541)) (node (lf 131407546245323) (lf 1103500665357533196) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1433759) (lf 1144000076319801372) (lf 1433759) (lf 1433759)) (node (lf 62125695672361) (lf 128649974415400) (lf 62125695672361) (lf 62125695672361)) (node (lf 9003002018649834406084) (lf 9150566945342316298294) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507124760752) (lf 1103503965637296166) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 118209782145171) (lf 1035927978913873974) (lf 118209782145171) (lf 118209782145171)) (node (lf 12013887643) (lf 8264961094718503436332) (lf 12013887643) (lf 12013887643)) (node (lf 122610245066955) (lf 125358687682646) (lf 122610245066955) (lf 122610245066955)) (node (lf 140203773386943) (lf 7305703361494888349704) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12819095707) (lf 1008892084880736284) (lf 12819095707) (lf 12819095707)) (node (lf 11953940565911115702338) (lf 9150593961442522431532) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7181475939) (lf 9150593984532266614870) (lf 7181475939) (lf 7181475939)) (node (lf 3178801) (lf 747680004065984534) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1188959098322862084) (lf 3309935) (lf 8191327254005001420868) (lf 1188959098322862084)) (node (lf 15772016811) (lf 8265123215508996046876) (lf 15772016811) (lf 15772016811)) (node (lf 7449862223) (lf 1117012562409111604) (lf 7449862223) (lf 7449862223)) (node (lf 16175177957) (lf 1103500665894404116) (lf 16175177957) (lf 16175177957))) (node (node (lf 11879456905) (lf 139647037456424) (lf 11879456905) (lf 11879456905)) (node (lf 1080961229026328720) (lf 14630469672) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 119311441748167) (lf 7822338327135587500096) (lf 119311441748167) (lf 119311441748167)) (node (lf 1859763) (lf 1103496271069052996) (lf 1859763) (lf 1859763))) (node (node (lf 972878684649324680) (lf 14362001415) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 69823216672815) (lf 8855301941074556616748) (lf 69823216672815) (lf 69823216672815)) (node (lf 14832804045) (lf 136354475212896) (lf 14832804045) (lf 14832804045)) (node (lf 3211529) (lf 7969660049559096819724) (lf 3211529) (lf 3211529))) (node (node (lf 1335331) (lf 8633850931400998748188) (lf 1335331) (lf 1335331)) (node (lf 8412670172895966150788) (lf 864791188308672564) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 125909316706469) (lf 9372063002007264231514) (lf 125909316706469) (lf 125909316706469)) (node (lf 3342661) (lf 828753601236353050) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 286725) (lf 3293511) (lf 891803990382395424) (lf 286725)) (node (lf 11208532131) (lf 864776894657495068) (lf 11208532131) (lf 11208532131)) (node (lf 12027736550504384708614) (lf 981884780365135924) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9003074083391570215076) (lf 8855491120846208843872) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 221195) (lf 3359091) (lf 221195) (lf 221195)) (node (lf 3288703019) (lf 9150566931048665137180) (lf 3288703019) (lf 3288703019)) (node (lf 12396716465226540220432) (lf 1117015860944044084) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 15906480301) (lf 1103473178237517846) (lf 15906480301) (lf 15906480301))) (node (node (lf 1543675923) (lf 819749699241558060) (lf 1543675923) (lf 1543675923)) (node (lf 3691421747) (lf 16107044904) (lf 3691421747) (lf 3691421747)) (node (lf 119311441649815) (lf 9371864829330008408128) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007253) (lf 1103496271471706186) (lf 2007253) (lf 2007253))) (node (node (lf 85232590831888008332066826) (lf 15033491552) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953575599) (lf 117659287601196) (lf 12953575599) (lf 12953575599)) (node (lf 53332690034775) (lf 136354743648356) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178765) (lf 828747003226963980) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1138823) (lf 3375445) (lf 828759099465662500) (lf 1138823)) (node (lf 88253503491431971867082756) (lf 9150404801462079504412) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 981896882577490058) (lf 1080969471201902644) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1071983720075411622) (lf 1103466580228128776) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 112710479126669) (lf 3408255) (lf 112710479126669) (lf 112710479126669)) (node (lf 792728653582860428) (lf 9371999917527620468764) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5704933443) (lf 1144050653250650164) (lf 5704933443) (lf 5704933443)) (node (lf 140203907735787) (lf 1103489671180615706) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7748434236364146507923) (lf 105562176487476) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512780695877238806) (lf 1117018059967332392) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526963769431) (lf 8634085138372831739968) (lf 66526963769431) (lf 66526963769431)) (node (lf 17114783975) (lf 6124985639985762959368) (lf 17114783975) (lf 17114783975))) (node (node (lf 1946378261) (lf 1144030862645379156) (lf 1946378261) (lf 1946378261)) (node (lf 4362592289) (lf 9371864818334892130348) (lf 4362592289) (lf 4362592289)) (node (lf 140202699612375) (lf 9150566957436944203852) (lf 140202699612375) (lf 140202699612375)) (node (lf 3162391) (lf 999900281742016524) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1409392645) (lf 3473755) (lf 972878685722574886) (lf 1409392645)) (node (lf 127005875364007) (lf 117658213859356) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912724082829) (lf 981896874993221684) (lf 114912724082829) (lf 114912724082829)) (node (lf 1621361844068073512) (lf 134699569905676) (lf 1621361844068073512) (lf 1621361844068073512))) (node (node (lf 385055) (lf 10470121500) (lf 385055) (lf 385055)) (node (lf 11879702695) (lf 1144008871808172072) (lf 11879702695) (lf 11879702695)) (node (lf 46734814781461) (lf 9150539923744552026166) (lf 46734814781461) (lf 46734814781461)) (node (lf 7584210993) (lf 134702523777060) (lf 7584210993) (lf 7584210993))) (node (node (lf 47832446984211) (lf 136348502523956) (lf 47832446984211) (lf 47832446984211)) (node (lf 9076626847213796245654) (lf 1035922479140732972) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1117015867454570708) (lf 139651667968076) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 1941725) (lf 828753600028393480) (lf 1941725) (lf 1941725))) (node (node (lf 2214846491) (lf 1053968765970890854) (lf 2214846491) (lf 2214846491)) (node (lf 14161584323) (lf 9371909854331165917228) (lf 14161584323) (lf 14161584323)) (node (lf 123710025212121) (lf 9150611997831264501844) (lf 123710025212121) (lf 123710025212121)) (node (lf 3326241) (lf 828753600833699860) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1105927) (lf 3506533) (lf 909831590682116158) (lf 1105927)) (node (lf 1400875) (lf 8265096193911231774748) (lf 1400875) (lf 1400875)) (node (lf 8707854107422429315212) (lf 1008923970718318644) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131407411765419) (lf 134700106776596) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 3288473613) (lf 3489988619) (lf 3288473613) (lf 3288473613)) (node (lf 91882494649641645491191824) (lf 1116992771199516712) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1761367) (lf 112163071557696) (lf 1761367) (lf 1761367)) (node (lf 811091) (lf 1103500667370799146) (lf 811091) (lf 811091))) (node (node (lf 14563860629) (lf 12885426187) (lf 14563860629) (lf 14563860629)) (node (lf 104465551409306) (lf 9150404810258172526636) (lf 104465551409306) (lf 104465551409306)) (node (lf 999920078253867162) (lf 139652339056726) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 1148553160883421374) (lf 8191210127429340741640) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 999903581552459926) (lf 1144000075715117084) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 117111747289283) (lf 9150611975841031946284) (lf 117111747289283) (lf 117111747289283)) (node (lf 15772459235) (lf 8486511200076538052698) (lf 15772459235) (lf 15772459235)) (node (lf 3391797) (lf 7969741119849947774998) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 155659) (lf 3244363) (lf 101166881308704) (lf 155659)) (node (lf 11476983971) (lf 963856087936040988) (lf 11476983971) (lf 11476983971)) (node (lf 126457193447558) (lf 1080963973643681844) (lf 126457193447558) (lf 126457193447558)) (node (lf 7449927719) (lf 8855473108646722584676) (lf 7449927719) (lf 7449927719))) (node (node (lf 1269899) (lf 3252619) (lf 1269899) (lf 1269899)) (node (lf 3020251149) (lf 8855446047466539712540) (lf 3020251149) (lf 3020251149)) (node (lf 132506252353741) (lf 1080989262411497524) (lf 132506252353741) (lf 132506252353741)) (node (lf 69826572574827) (lf 1103489670912180246) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1812127763) (lf 954857688062918700) (lf 1812127763) (lf 1812127763)) (node (lf 1499315) (lf 981901273039798312) (lf 1499315) (lf 1499315)) (node (lf 135804653068487) (lf 8412670166292385923136) (lf 135804653068487) (lf 135804653068487)) (node (lf 8121147479) (lf 1103503968992739416) (lf 8121147479) (lf 8121147479))) (node (node (lf 120407194837147) (lf 15436144742) (lf 120407194837147) (lf 120407194837147)) (node (lf 140200686117047) (lf 126455380754476) (lf 140200686117047) (lf 140200686117047)) (node (lf 53332690001951) (lf 136354877866086) (lf 53332690001951) (lf 53332690001951)) (node (lf 3326221) (lf 8191048000041778364428) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1204363) (lf 3490133) (lf 999900283352629284) (lf 1204363)) (node (lf 94569074278532) (lf 7822284264148849655836) (lf 94569074278532) (lf 94569074278532)) (node (lf 1053962173196812426) (lf 14227767348) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584145509) (lf 1103475376321282056) (lf 7584145509) (lf 7584145509))) (node (node (lf 112711552835717) (lf 85771235328007) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062946280693858444) (lf 94561490010152) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430150867) (lf 8855301946572114755638) (lf 14430150867) (lf 14430150867)) (node (lf 140203907735727) (lf 134701583253536) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 46732801122309) (lf 116557292929076) (lf 46732801122309) (lf 46732801122309)) (node (lf 105015777091735) (lf 1144042956669141032) (lf 105015777091735) (lf 105015777091735)) (node (lf 1549304248956297302) (lf 9371972915721065496640) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16577781943) (lf 8191029983444245594120) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214830093) (lf 1035945571099918422) (lf 2214830093) (lf 2214830093)) (node (lf 106115624272048) (lf 8412670155297269645356) (lf 106115624272048) (lf 106115624272048)) (node (lf 1144037465621479638) (lf 9372062994310682837068) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3293463) (lf 6051225691885624573972) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4630814725) (lf 3244383) (lf 7969885243834116915238) (lf 4630814725)) (node (lf 1035927981531652230) (lf 126454307012636) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 130305886871693) (lf 1053954470104891444) (lf 130305886871693) (lf 130305886871693)) (node (lf 61030076604459) (lf 1103478675124649996) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187975) (lf 1008892087498440732) (lf 1187975) (lf 1187975)) (node (lf 12819226795) (lf 112155286732840) (lf 12819226795) (lf 12819226795)) (node (lf 1531270608053633044) (lf 8634040096878999814198) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 132507192107217) (lf 1103492970386636836) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10256777044239291965446) (lf 139646432870411) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 136902151184567) (lf 1144008871808237612) (lf 136902151184567) (lf 136902151184567)) (node (lf 1558297154224275482) (lf 126458065109076) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 1720444884563640414) (lf 7969741112153366380552) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 2080595991) (lf 1117024658312331376) (lf 2080595991) (lf 2080595991)) (node (lf 15235342531) (lf 8634058105779951190060) (lf 15235342531) (lf 15235342531)) (node (lf 1013431976714764496) (lf 9372062998708729348180) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3227943) (lf 999900282278887444) (lf 3227943) (lf 3227943)))) (node (node (node (lf 581639) (lf 3391851) (lf 999907981276201030) (lf 581639)) (node (lf 10994736874783047434250) (lf 9150539909450900865052) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6376005711) (lf 1117010363385823284) (lf 6376005711) (lf 6376005711)) (node (lf 1071986469458493610) (lf 1103478675661520916) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 5435957257) (lf 1138728) (lf 5435957257) (lf 5435957257)) (node (lf 132504104607919) (lf 1026926274868150312) (lf 132504104607919) (lf 132504104607919)) (node (lf 52232641470535) (lf 123158187999296) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007267) (lf 134703731900490) (lf 2007267) (lf 2007267))) (node (node (lf 12416360585) (lf 1035933476740448320) (lf 12416360585) (lf 12416360585)) (node (lf 434221) (lf 7822284272944942678060) (lf 434221) (lf 434221)) (node (lf 15101305051) (lf 131956025983066) (lf 15101305051) (lf 15101305051)) (node (lf 3326211) (lf 8191327221019652587528) (lf 3326211) (lf 3326211))) (node (node (lf 53330676293661) (lf 94568469331996) (lf 53330676293661) (lf 53330676293661)) (node (lf 117111747289221) (lf 9150620983040286703660) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007363) (lf 9150612001129799385178) (lf 15504007363) (lf 15504007363)) (node (lf 3522871) (lf 8191246163922941165590) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 548883) (lf 3457357) (lf 999903577189629984) (lf 548883)) (node (lf 15235113123) (lf 1035913683047710748) (lf 15235113123) (lf 15235113123)) (node (lf 58829979623499) (lf 918839882200645684) (lf 58829979623499) (lf 58829979623499)) (node (lf 61029808136231) (lf 9372063007504822370404) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 80999653353768227677749252) (lf 3449251) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390292645) (lf 8855464061865049227292) (lf 97318390292645) (lf 97318390292645)) (node (lf 131956429430988) (lf 1080990361923141684) (lf 131956429430988) (lf 131956429430988)) (node (lf 69826572574767) (lf 1103503964563554326) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10403094675) (lf 1026915282369413164) (lf 10403094675) (lf 10403094675)) (node (lf 1466515) (lf 1008923970718318632) (lf 1466515) (lf 1466515)) (node (lf 8191327264458147414166) (lf 9150539929242110165056) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8523800631) (lf 6051162634893771505672) (lf 8523800631) (lf 8523800631))) (node (node (lf 14698143899) (lf 16644104312) (lf 14698143899) (lf 14698143899)) (node (lf 12819292319) (lf 139649520484396) (lf 12819292319) (lf 12819292319)) (node (lf 105785658228184424664121374) (lf 139653681234026) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3260687) (lf 101164465258508) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597587) (lf 3178841) (lf 828759099599880230) (lf 1597587)) (node (lf 1026915284114751620) (lf 8412580074508629049372) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 42336231399437) (lf 15301640244) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584145449) (lf 1103490769484300296) (lf 7584145449) (lf 7584145449))) (node (node (lf 7527046280383705464964) (lf 85770966990876) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228259887) (lf 954857684640038952) (lf 4228259887) (lf 4228259887)) (node (lf 14698602707) (lf 123157516910646) (lf 14698602707) (lf 14698602707)) (node (lf 140203773452463) (lf 134703328296992) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14295408787) (lf 119852807651339) (lf 14295408787) (lf 14295408787)) (node (lf 135802102669463) (lf 864785690750517292) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564384981) (lf 9372026958916594040896) (lf 14564384981) (lf 14564384981)) (node (lf 206716307161176) (lf 792708304429383688) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 121506572230797) (lf 1144031962157006934) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953518256) (lf 9150539918246993887276) (lf 12953518256) (lf 12953518256)) (node (lf 1144036915530088606) (lf 8855401042256591503444) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3244315) (lf 8191048004439824875540) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13221568645) (lf 3375457) (lf 999900283755282474) (lf 13221568645)) (node (lf 2751782949) (lf 139648446742556) (lf 2751782949) (lf 2751782949)) (node (lf 121510062301325) (lf 981901273039798324) (lf 121510062301325) (lf 121510062301325)) (node (lf 1630363545428901930) (lf 1103490769752735756) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1433739) (lf 1080949681536499740) (lf 1433739) (lf 1433739)) (node (lf 16040583343) (lf 123151745187880) (lf 16040583343) (lf 16040583343)) (node (lf 121510599237829) (lf 8412697182392592056374) (lf 121510599237829) (lf 121510599237829)) (node (lf 132507124990160) (lf 1103512761596231716) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 12282224791) (lf 954863185621057590) (lf 12282224791) (lf 12282224791)) (node (lf 12819259563) (lf 7822239236948668891180) (lf 12819259563) (lf 12819259563)) (node (lf 122610379350171) (lf 139652204838996) (lf 122610379350171) (lf 122610379350171)) (node (lf 140204310388959) (lf 7305676339897124077576) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 6375596055) (lf 864776894657396764) (lf 6375596055) (lf 6375596055)) (node (lf 55531042021443) (lf 8412724198492798189612) (lf 55531042021443) (lf 55531042021443)) (node (lf 123709823844560) (lf 9150566962934502342742) (lf 123709823844560) (lf 123709823844560)) (node (lf 3195179) (lf 7674755343157132083220) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1630343) (lf 3162479) (lf 1071978769453793374) (lf 1630343)) (node (lf 129204227498147) (lf 8634040082585348653084) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449731147) (lf 1035947767908483124) (lf 7449731147) (lf 7449731147)) (node (lf 15906726117) (lf 1103490770289606676) (lf 15906726117) (lf 15906726117))) (node (node (lf 9731940489) (lf 125353654517800) (lf 9731940489) (lf 9731940489)) (node (lf 132504104607889) (lf 13690830888) (lf 132504104607889) (lf 132504104607889)) (node (lf 103367511432038939215151126) (lf 131954281152576) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023635) (lf 1103489673596534846) (lf 2023635) (lf 2023635))) (node (node (lf 101165137297544) (lf 13691314252) (lf 101165137297544) (lf 101165137297544)) (node (lf 35738356211759) (lf 8412580083304722071596) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101305045) (lf 126458870415456) (lf 15101305045) (lf 15101305045)) (node (lf 3547567) (lf 828743704692031500) (lf 3547567) (lf 3547567))) (node (node (lf 87046201075363972919820304) (lf 8264916049926136627228) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 954875284410613892) (lf 9150666019036560490540) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1876069) (lf 9150639022727563657306) (lf 1876069) (lf 1876069)) (node (lf 3178821) (lf 101165404782618) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138821) (lf 3244369) (lf 999907975236206624) (lf 1138821)) (node (lf 55528357437477) (lf 1144000075715215388) (lf 55528357437477) (lf 55528357437477)) (node (lf 120410282221763) (lf 1008911876090232884) (lf 120410282221763) (lf 120410282221763)) (node (lf 135805726941383) (lf 9372063010803357253738) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 81000834017453136196747268) (lf 3219847) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 97318390243469) (lf 8855473069064303984668) (lf 97318390243469) (lf 97318390243469)) (node (lf 131956429430928) (lf 1117021358502264884) (lf 131956429430928) (lf 131956429430928)) (node (lf 110620845065368920025317422) (lf 1103473178505953306) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12013723795) (lf 1116987274648551468) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 1053965465221333032) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 8412697187890150195264) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114800375) (lf 7305541231908302716936) (lf 17114800375) (lf 17114800375))) (node (node (lf 18143888236565) (lf 981901276059746388) (lf 18143888236565) (lf 18143888236565)) (node (lf 140200551833775) (lf 8412634126500250615852) (lf 140200551833775) (lf 140200551833775)) (node (lf 123710025195679) (lf 9150539935839179931724) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195157) (lf 8191102043237306908684) (lf 3195157) (lf 3195157)))) (node (node (node (lf 872488965) (lf 3342681) (lf 882806693175001126) (lf 872488965)) (node (lf 88859811084653856798556166) (lf 9150449837458353291292) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1495237412451287052) (lf 16643981364) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 8120999977) (lf 1103512759717183496) (lf 8120999977) (lf 8120999977))) (node (node (lf 385041) (lf 85771235524636) (lf 385041) (lf 385041)) (node (lf 7449468971) (lf 1035922479140667432) (lf 7449468971) (lf 7449468971)) (node (lf 14698569875) (lf 131953610063926) (lf 14698569875) (lf 14698569875)) (node (lf 1144046262788341934) (lf 134705073340448) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 14295408773) (lf 126453166161972) (lf 14295408773) (lf 14295408773)) (node (lf 135802505322647) (lf 963864884029063212) (lf 135802505322647) (lf 135802505322647)) (node (lf 136904298930389) (lf 126457528238156) (lf 136904298930389) (lf 136904298930389)) (node (lf 1121531563521802424) (lf 828752500516749320) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 120956816408716) (lf 1144034160575987723) (lf 120956816408716) (lf 120956816408716)) (node (lf 5033746499) (lf 8412679162496524402732) (lf 5033746499) (lf 5033746499)) (node (lf 53332689952801) (lf 8855419056655101018196) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178785) (lf 936830091722489876) (lf 3178785) (lf 3178785)))) (node (node (node (lf 11074183301) (lf 3514795) (lf 1071957878195994672) (lf 11074183301)) (node (lf 26940786647049) (lf 9150503880653881835548) (lf 26940786647049) (lf 26940786647049)) (node (lf 8707854109071898132676) (lf 1080980466318344244) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131407546245291) (lf 1103503963892465676) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 783713206245867654) (lf 1144000075715018763) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 62126769446957) (lf 131948911951912) (lf 62126769446957) (lf 62126769446957)) (node (lf 9003002018649834406036) (lf 9371927874227233570870) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132506990543024) (lf 1103512761730449446) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 118209782210711) (lf 1116992772475125814) (lf 118209782210711) (lf 118209782210711)) (node (lf 12752142506) (lf 8412535047308448284716) (lf 12752142506) (lf 12752142506)) (node (lf 122610245066907) (lf 126458199326806) (lf 122610245066907) (lf 122610245066907)) (node (lf 140204243271902) (lf 8191147077034557440008) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 14966579355) (lf 1026906483658653724) (lf 14966579355) (lf 14966579355)) (node (lf 11953868503918561476612) (lf 9371954890327439704108) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 6778806339) (lf 8855473100950141190230) (lf 6778806339) (lf 6778806339)) (node (lf 3309873) (lf 828752501456273430) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1188972292462395396) (lf 3375473) (lf 8191327255104513048646) (lf 1188972292462395396)) (node (lf 15771984035) (lf 8412697168098940895260) (lf 15771984035) (lf 15771984035)) (node (lf 1712209) (lf 1144034160575987764) (lf 1712209) (lf 1712209)) (node (lf 16175177933) (lf 1103503964429336596) (lf 16175177933) (lf 16175177933))) (node (node (lf 14026940553) (lf 94561490010119) (lf 14026940553) (lf 14026940553)) (node (lf 8855301943827497320592) (lf 15033172008) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 122610110881991) (lf 7896125303430559924288) (lf 122610110881991) (lf 122610110881991)) (node (lf 1728691) (lf 1103500669115629636) (lf 1728691) (lf 1728691))) (node (node (lf 118759605059720) (lf 14362402902) (lf 118759605059720) (lf 118759605059720)) (node (lf 69823216672799) (lf 9150449846254446313516) (lf 69823216672799) (lf 69823216672799)) (node (lf 14832803997) (lf 139653010145376) (lf 14832803997) (lf 14832803997)) (node (lf 3227913) (lf 5682272791614206427148) (lf 3227913) (lf 3227913))) (node (node (lf 2617548835) (lf 8855211860285916020764) (lf 2617548835) (lf 2617548835)) (node (lf 1026937276964839556) (lf 12214255668) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 130307497435301) (lf 8855464099248444571744) (lf 130307497435301) (lf 130307497435301)) (node (lf 3162439) (lf 999900282681540634) (lf 3162439) (lf 3162439)))))))
set_option maxRecDepth 524288 in
private def p39287 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x181e382860689cb1c1c27244e18e0e138226ec70709b9138e38384e2810701c4041473b8e061cea39ec7030e79422e047908a8337023c0cd441180ee10428f3c7210e7147961e590c0a1670154859508780ea421a8f1c2d701bd46068c0807aa3c3021c084819f0309469e2e091a6a3bf17cc01d51dd8d061d228edc68708bd45ee0e8806d064245ea209c077082547662d985b523af12dc2b551d58cf60aaa8e9c6a70ec9204e3fa88128f6722743d951d1810a039c1488049012d473e0838148a39b00dc1fe51cb811e077c8dd51c9835a07ca8e3c1170075471601c83fca387081c11a51c182a6049a8dfc2d10d811e5e03880550105032e3cb80caa37b14ec2eb51bb8202037a8aed15d01351e8e43d87a2a3731b2424351b7875207c28dac41715f946ce3ff877a8ee301a40458771233d44b615d912ca3632004406c89f101946be04882c501bd10ae049842aa35b0bd406f51ab80d246aa3efc0cb0fbe052a8d5c07d0012100a8d4c48f0dbd469e040916503f146961d48a2aa34700fc04d51a18efe1f628cfc46b00d20efc202519d80d210128cdc81b090d466607c86dea32f124c06f519585a2464e31486c08f371e6c065519180d2052a857c5bf215d463e3bf881e8f231e440654239847208fa444c8a111121baa8c6c06904aa010c03d47af88aa126215ac0eb04b20ad43d7515780d2011403e42e987520ba28a0c5bf09150e0e0e280d101ba1d3435083830d861f4e1d283008f5f01a43d788530fa608f400a800722811ebe03487830f5e455a3f9c87b0fe54516065914503f1462e3d587b68fb7214c3ed518985961b023fdc88f0ff520263fa8808a2bb4574065518780b60a748c2c209045d1e4e3c980caa297032c8a58184a15f032c24590af0f21460e16586d6a30345940f85151840e45428b3c05f22cd45fe03480e3012e01f48bec77f0f1545ee0878148a2f312ac2c3854e910701d44415177894a132a134c08904d145d63d587c2a2e70bcc1175171904a1fd43c7516f81f20a7c17c5161811a03e414f9160a2db0b1c1244883858e220a8b5c8a710872284421485b8b8a216c39b4895912e22523ccc799019520a64508828a2d31c542c6875291472294451911a8f3f1e7c44f877ca2b703dc8ad5167840e08ba3eac89d0fa91f3e44787cea2cb1f0c3bfc88f0efd458e0cf81f08fbb0f142344789913e1e22172c7dd05c944de375913710c1458602d80b28f9b1f343ebc89f0fad45660369158a2bf071c0d080cb013245763c8889d0f0d456e046805101651dc640480cb0ee21e6a3cac7950195200e4478802a2b3080c11f515780f600140a442e785ce032a8aac09301bd1eae44787aa8fbf1eac447879485cf1e64173876d8eda1f7a3d3c89d0f4d454e03d912b819644ac3bd515185a601d419682488f7321ec3dc513d844237623e5d13d0f95453e0e78148a29b22743e547b5913e1ed23ffc89d0ffd452e3da889f0f2545263df81f2a28f07c40659145a2561efa8a1c0d105f11eb63d6887b0fa145060a4807b227f1e9c89ec89d0ef544ee3e09139913e1e7a89bc8a5110d10be049842ea26b1db43e951338ca644c6453886f914221ba897c165076d08e63e980cb0eda1e62118c231004608e2896c20304791f7606587dd225722743c8512980ea0b4c441c20704911dd63ba8882a24f0094892c039045d448e02b90a6a24311fc22f47ef8d561d823bbc7770fdd084e38385350e79084610882130e011de63bc88a2a23f056c1a3511d814e11a288dc70b0ea51f9e45087e68ef31de44488736a2331c2c39b5117a18a00ea88ac82b0999444e38b87528fd722943f55111827a06f2887c707095e14dc2bf813d09bd44365bb910b86d22d12884c47f0dad441e1b889f8a20b129426651038e46440629e87389117222c37550ff89261b6a415c897105543f638f8760a1f7209c420c8a5108143e642088a511211ce638187388ee71dcc3f68324a1ef153c87ac6eb108a225c4454831914a20c2879c36106c60c5414047e9912e1fa2878c3b521df0bdc17780dea1db160487450eb842e0b4414050e9814e06fa873c6ef213543961668280a1c715f434183ed08bd438633c85730846117a43fc8a3114a21fa86fc5c310b7225444b885aa1bb1c5c1bc8322a1b7190455a50d98946132a86bc021006e0fda86ac20b04120d92869c36106ca024410482cf050143461c58360a19f0f2c21350cd81260f2c21747f183c614442d8440f913a1fc2206c077081e1cb420650cb80120014000846d09da100c0a590c9900a431e43d87aca18b082c1068700a18701dc20750c180ee103285fc71f0e4616ba85ec57908c91cfe390873ea17711ac244484b913a212a85cc57908d142de34387488e831c0c3a050b58e061c7c39e50b380e203f404150b1890a1ffc857c89d1035147616586be884f024c21345178a3a1bdc28b50ad8b921d22855c5190a2e1cb485450a381260f1485150a980ee0f0c20750a780e203fc04150a580e2103a851c441084d4286343909ca13f142c27d817aa13b1bc484dc5810e91426620b865690c7228443150978de21a1c84ac5790e91424e20b8552a1232244847c8a51145423637b86f106a2151439e508b824a066a844c7110e6d12d625984b50075421e10782cd04a142162c384ab0a99420e675852719dd) (ReplayFast.packedGroup 6 0xe8a992c4b109b94c8e33a8748a6430d4c39e531f8796430a98ec4dd0dee1ce298dc6850e914c6633e86de87ff19ec3a443f587ea00941ff531788960ffa98ac0fb016d4c4e02e844b26230f141fb530f8ae212c426f530d8962138a985c7050e914c26345874ea60f056c398851ea60b1cc41a25303895e1382980c8550cb14bfe37d86030c02018c1e383f6a5fb12bc26f52fb87da181a97cc73102b60d1297bc27906c94bd63478656a5e7179c33552f18de61d22977c37506c14bb62b984230ac94bae2949118a5d317a430052e790b2170a972c73102b614dc28c52e38bd600ea2a8c5890aa14b86043808b047e129488ad11510894b7e4498736a5bb15d496dc1950acd4b660a084e2a5af17ac2f4803aa5ab14a4266812903854b4e2588564a35b0bb48d652d18dda1d22967c6af259b037c965c4950ba54b2635780dea58f225484452c5827a137a961c2f307694b0613c866ca57f0bcc36f52bd82e606f295dc5e70c054ae613c835e902f205c42352b784120a0295ac89510e14ace3ad8360a56345e4957c845255b225439b5135892a037a403c5dd0cb108fe252855280db1ca43b3401180da201c40191350f2a004411f52ab811611dc3c852a9804208ba953c5730ad54a961e190c0a43f07c490f8096a547017405a52a1885610bc1e290b8a53f017c11a529d8f1220027d0c2b905863e8294dc04700d6039494b888725331e9c3c352978356025a94ac70504694a4e02280ed04ca01ea948c5ed0cd54a3e07384370096026a946c57b03854a2e0228405251346cc03e52878ade15e40cd802101694a1602880b4a5070b2c36986baa50312dc2b2527f8d0e119a93ec55f211547fe06991ff0bda1af293dc7290ec149e6164923d05f949de04b921f03e549d625b856f0b361592939c1610a060602938c3c324df1444860526d81d2012c21c809aa42f19dc90b526b8b9a1d228efc5f523bd49a601b81190236104c933c6190c3e1c02932c57d24c71c1c3a4517b811a07028a5c57f0e910f3e1e783cd0e011eb604482bd229508f6190917b0f5a08f2930c3c907ed497e436925d908a153292dc58703e549661b88226a31b0b2c3b047cb83fe46343e5823ca4af0dbc0985255834207c2929c46f0f21494639485a10ec5493e01f8439249b01f4925d17d0131492633c8670a2931e9c8a452478bce1802922c67524871a9c337524185960be291fc6d50e9148f633f8748a4770e8c91cc30f06c948de1808681055948d61c480dea4670b240f291baa46307948f1522f8d7e1af42f68670a45b1704242522b8776100a914c11502c1489e03183f6a44b078403991e2a447182c861522183e6026490fc7890f8148761e483faa4370cfc19c8700a433144420852178bce19c290ac7a10f15484e2f68628a42319d4338520f8eba47fa906c4390131482e2be84dea41317040f9520787860fda902c03907f1480e3818748a2eb16f427581f322ea052a900c7912291466e3c8919aa3ff0b5c35f51fd899204ca8fdd0d5045d47e60ce81428f471e8c3b551f78786104a8fac2a50e9147ce1dd8404a3e31ca43af51ef903612128f6c6790e9147ae3ae82d7074520d641a86eaa39f115c3a451b98f0e1ecc0c251a7812e45043c551a381f6115405b519d87860fea1e4c3c9078e1c028c8c05b054a117405b517f83a61e428afc07b227e453a8aec7290b421d7a8a0c77f00f51f4642e85c2869344b43e890c7229d0d061a086f906910e0e23e8382914b01a48d348a1810a457211cc06d0471227e072915e913b03d48dc477188e61dc244bc0ef0909223e237914085d30adc174488d810a45fa445d08319f1221e0e491ce910b01dc8dd487d8392464215ac1c9056921ee236919c90ef02148d1487380be08ba03dc06900f501fe034807e80fb01a403e408180d202020c2c087030908f6036823c8137021404d409f810a027a135c08904d5061e04381868317021c0c5440780de101a202c06f0809025e0428096883b022c20e440380de100a204c06f081106260438188848301b4120424380da090a11fc06d047d052e035814a829b01ac0a6414f80d6053a0a4c06b0291106e045841a8133021404c409d810a0272137c08904dd09b6044826c90db225c4454833912e20ca3f6c8970fd9219644b8864902b228440a4869911e21a241dc88f10751e8644787a08f2322743c84769913a1da242fc89d10ed202e44e880a90bb217c42e484990be212241ac85f106920be42f882e9033217c40c4855910a21ca40bc885102d1f8645287e090a7229443647f58fea215241fc7f5107d20963fa88248ffb1fd43fe476f90a61dba435c85310f92146429886a861b21ec186483d90f621423fcc87b10791f1643d87c48fc7227c3fc47c9913e1f22375c88d0dd51f8644386ea861b1f84186476f8fc60c3200dc76f00351dae3b5801a8ed31da400d518181d601a48c0512d80da44b28a7c10f00d6453a8f4c57f222147860e391e0a2db01d48b642138e46084a875c09121d5439604890e48e7f1c0c39f40b7811a02da301c7050c05092603a82488853024c214442d812610b2128c07504a1093603a824c849701d4125424f80ea093a140c0910501137e38384de82c301cc0b040b5811a02d2059c08d016502e604680b88c031c1430046098e0a1822302c7050c09)) (q (ReplayFast.packedGroup 6 0x11c07286e4a8ff01dc03a872d0c510ad619082b4a8fb0a4404d445d88b61172a3dc07700e61bec37a851ea8f31bfca3bc6f90a3d51d63878736a8e70dc4466547185764d828acc2bb22b11f2e12a87caa8df1a043a4546d839207e2a35c02d003a51a6383870507f550b6395942c919f233c1b88938a8cf1c8c29c8738a8cb1f844485463900a200c8638795001e052aa30c5e50c05517e37d86f50a35227e043889e8c570dc446c46278c561bd4313545783923fd2372c1ab28ad117622e874889eb1ba437284f4a8bb1c2c3a7545b8d0e02c42345459805a007433f867d07f13cde3938f369e6300b4a2a4f25877e106a791d09b03353c562b887489e233c547928f1103423c8a78ad4591e2a069479854598356067c78954578132485690a8132a8ab19fc33a8428a87f1c7c39d543da8520d4c39d8721287e263ca1e80750c224122a29c43107f9514633e8600a89f011403e83e10fc61df2a26c2f3076d512e4a9823b11d9255e4ab88f0a53b4a7404c54498e4a0d3c39d528b87764a2a4a8c36912a1510606c807700e616d4a2085b292af268c11d8956a87f0364391943ea88f1f8c1ef54458e3e1ce2a21c07700e601c47b78f2f09da3da2a20c4b70a3550fe38f85b4a87b01dc837543ba86e1d4aa1cc74f286f1f4445654358aea06540de4f3780ee01d4355862a9e6b3cd412d8f36a007097413290029e73403412e8f38a8670a5c17c543187160ed2a17c5750e913ca6794825d1f8950b603a807307320c3c1a5542b86424a6a813c25904aa409aa14c965284f0da449454258bca18a2a11c02b0469508603a8073071e0d028d5c781100a46aaa0fc731079d507637d86ff0431506e1878360a83312148a0d141103d505e012802d006600e425a84e0a82b1fec407541381a61d7436054118896503e1e28426a81b1cac3b0540b8572039c3ca540984220922a03c41d0d3e21ac40854038166426c05b509987a61c026f1c561219d090e15d8242995f03dc0414c0f9b421c024d8c9b10e2249441c58399195e0da46074ddf8922174a6d0c66313670f4c21449b18e1e1c443848cd1136237542ce83990ec526c6387871119a20e6438786e30e121c443868ddf19a21d8c3b085a50d161adc358830f1bc615244d989b106be0d841338183280636848499099280b2154423540381be1244a01828101521a1c950540381be00d4122819b06960d0c053816525194a8695090bca8030d341d953ff8d564ff6393875ea7f712bc9fcc7310e014fde3928738a7eb15ec2e953f38e560e3c3b153ef8b124fbc37386e327e3194c898874ea7df16249a593e4898f1b9c26385faa7db1d1c0df81bd00b202da9f5c5e50c014fa640c8866a623180c300806326214f9e2f382730cd94f962c4854ca7c71a342f18652a7c31a1c05882aaa39b00848e653dfa06a410c327904aa7bb272431b88faa7b7150c39e53d9906213da3f7c7270fdd4f5e390873aa7ab00c412453d38a724e8a3bbc6750eed4f461ec93cf8dd64f3641784caa79720bc37553c9882e42127d9c6710ce619d435f4f779f7a3ecc0d08f76a77f15bc9df53c78cea19ba9e2c08d003e0244018823505594f0e046809105560a9c3429242a75f023404882f3275d4f062bb853325f93dce7dc81a11ee54efe049808f0b3a15a29dec4170a994eee3918738a76f024c0478571276d4ee620b8658a76f12c42b553b58e8e06fa9d9c08d011e3fd47d881ab1f054ec694a82aca75f1a0415553ad855a490e00f80310469226e25b85a70ad91dde049809124850c9638883248ee71dcc4544325864a1cdc3bb889aa75716842e853a9893e11929d3c5890a9d475e049808f23ad45f601f887780fa45f443b53a5811a023c2bd81bea7471c8c39e53a190da22a29cfc6a70db54e76391853d0e793e660d28f98a7370b34107824aa733098c2fc8b00a72f455c89f8148a72b0b1c9c5539380ba02da9c8c215042e1c029c7c701042e0d929c6d0850a4e161c42188590b891e6604482b30f314e2e103824aa713040424e53878c2e102283ec08b08ea1e4280ec0592709406e80d85bb0b82407280dd07d0b7e406a9c2c0f9053202da9c1c7130ea14e0631d8d8c9147228c448537f894a153a9bac07326e94df625b92daa6f717742fd5379a6d2037c0478364a5134a242015377a2d6153a9bac0770a2d4dce01f843501314dc62a5841aa6df1ee43c68098a6db073c0878184a6d70b2417c51fd809a47f29b4c091059e037a9b3c6790cd94d9616982488f3f132403e879f02651f7e03587dea317073c0c2918b029546868d08268a6c7018c01d536184020a34134535f8bde4d763978700a6b7034c3ae86bca6b30bc4343935781520aaa9aac47b0c1a10129a9c1db023a05829a8c4ff08214d3e32a934d86ea099c1af534b909222b442388550d1e194c9a4c6e10e9d0c0e07c80b685f70c0c06982fa8d370e14187835e8b27164c34d874ea68f160405881c2a68b126c2e95343a6864d14570863d19214d16320863b15b14d0e6518adf0c7e323a99fd33f076d4cf61a9933ca6830d4c2a18740a67f48cc2eb533d8a8a1d0299dc4a30a46133299ac4a326694ce6291858d22d24cde2e2885d11594cd62919169099a4cce41588a8a6631514997c57b0ba14cb62bb84dca65712dc2b3532989ba1bec3005327859e) (q (ReplayFast.packedGroup 6 0x39bc784c37106d228d2737ca1306da307a467d2d10ec505360a6857306b61d243768763119e31641b88a66919f1c14381827506b606640a68f09083e024c1419547119e529c01d80e1020203fc24982af2036017c73794c92685551e382870304ea06640a68f090ae6107c0498469119e529c01d8063055e0bd49a1946b86e251aaaa2c34d0681550e1b88a6aaa8314a46c3553f86d233e2a43c5291b293f3629085290a46521a373c6e70cb13ef67e68fbd0b7e3f3aa9ec235055d28bea9e837106d228baa9eca0d06da3062a9dcc152a730db4504552b94320db461248c3918654aaa9bc2d10db154d63b287630e4e53827d0c82f26753ac638f87628fa3045c0a142e58a52148c6b2414d9e12158c2b9841f04ce024c20a8431050606641ae835b04ea1d2438186ed0e0a1d8c3e894a70076038401e814d0202110407f8493055e406c02f93431cde5324172809b0f161dfc75881ab2a693ac675b8eb1252638a2172ce531c42397c7308e4f1f420764034826505c95326381812d28d72764529864114a939be73f8e731c463a0473781d900d2099416182e588fa1b1c172414d807a0384382870304ce10c4141846907aa01840318057055e0bd480d93431142026c3c5877f0f5651ac0a694c92a6b276c537864114d953260d58e291d564e06131807e829b1c0c37786ed025a04ac52894c90bba4e0432c86250c4621c48b690c110ca0c7c273815b0bf6053411091a71c4953263828703299a2a5a9c0d38129922aa2a35ce7f1cf616fc73348a19cb6397c2df8e468fa31c143768703082a10c400e807300ea01dc0a1834b0a3e51ac23f84410fa22284465c3711195228603b807500e2019ca9b88a1025a54d2450ce7f1ce639d47358e771c46076402582c108f2038c450553780ea01cc7298e411c86392c096832111811f46497893b129a54c44a089310bba19642c687d110e951aea358468aa6b01d40398071111a23047198e2d06423892784c573083e024c2258447015e02a478488cf294d54ce1b88a8ca94f09c40cb80de9e133c24049819904ea00ec83dc8cb06e224ba784c19902863c22461c37106d2230a784cf090e9128ee1b4837114753c260498f08a0370b4435e4f0f86b60ed2784c70304ea00eca538fbf1e1e3c2280cc37111893efe2908fbf0b76170480d84c91f853efe7df907b0b7a4062a98c5290a4631ba787cebd0b7e3c3aa97c63f159554b61aa8ef2a56b14a461f4fd9a56a19627dfc4c91fb216f47df552b917a0db4493541981de5062a03c477280d49de0729276a4e7078c9395175839a45d23d6c1d10f59229607788a4aa5303bca63549381e2524aa40c0e529014ec63a193b0a35703bc8d5540b810a502aa93c0eb03e508f6160823c913b11c444e477181de1dc28f1c08d23c552ce33d94b2a90b0424a42547d809251f29f7c68f27dd4fee38393faa70f11ec9c353818c624e02906c0e92419462e087918aa50f15ec9435297808e4a5a927c0e9249d09a615e8268911f03cc44742e981e20ba2446c03f111954762ba951caa0715c4a8154bf88d652faa5ec1df297954960ef94a8a917011ca45545b8b02516a9f3c67b27cd4f6e1a993daaa470de488951eb83ca47aa9bec57526f9548633e92ba910f01ac44352f38cee4bca657c051195d49f61a9939ca1d7077c93e46658cca43aaa8dd5112a35547e215842909620f1427152db885610a41e892daaa3b06542b4551b816e54660128428aa2f1d1ca8ac1952a27159c37f8364aa23034c14080390851543e16880deaa1b13fc952550b8962542609e84e2aa0f120c2e155058df20d7aa81c1952989540639d87390c4a188c169832d09fe4a9430294ff840e0922a7ec30f068553ee38794f9a55e4212a7bc2c7049d53d601a8021046953ce103824ca9e3109c90b54efa56a1cdaa76c6fd0c5153ae2f386770c0553a637f8346a9cf44fc03e54e5a4520602a71c0fb0171538616886670d75090e0f2875d0b65080e1018242a9bf169c99554dd80be050aa4fc3d926f53fe61b8837316993e66a4f8f991ff1536e2bb84dea9b3362c6c8868d1b2d362e349868f1b15535e39794d58bca188aa69d4d30c6a190458154d3961218dc6c754d186ca0a5c86954cf986e35340968a4ca99b361c3208b00a9970f6457b54c98c5e18ec6c751a7807e469a8f1c07101ee478aa63c5c109154a1607b92848467082411954c58962159aa61c701079253062f8803aa97f0ef4219841aa1cb083c87251a781c6469aa5ec5610b6552ee33c85f3084219aaa5cd4b9297627a411089f8a977087410f8a14a973274c4ef822313a952de2bd946ea96b07841d154b384f20aa24d6c05d016526864d689a10a4e26724d6c5290a4a26b2a58c5810385524e0d59492a95f15f427154ad8e0a4252a55c7790e9d52060239480a95315840cd54a780ee01cc37887070dda147c2a354a5839203c43ef54a3845e181a3edc57303351e6613487db0f31487e072921ea943036c06782fc91cb173498548b791e222dc09688e4a93f06ac0cf8f8ca93b11243a4549b88620fdaa4cc1d709e6052aa4bc4412146525698783f6a9270a4404b5491898604caa47c57308c95236039807102ed522e0d580e501315226398834aa90f4dd44da5485808e069409954838f421eda91ec579247952060d592208dcb) (ReplayFast.packedGroup 6 0x553484b8a11142614a432b87290e56283c502908521f2422232bd0cd04ce105432b876707322814844889310de4f8c32c8aad142d195e3828267082a1a2ca708657085e179443883d1112a1c04844830f1409425e1b68c1f183a14a470d93e30cae1964611868b155b17645564e1b894a21c443a882b1092569a556c7270c5a1d9c1cc824894cb0e2ca9a41a7aa5655ec0a690cd082a552c0d34a3d947628f45328aab06e20da431d8a3695570dc41b48a3e94cb28bc46b92f50d1e21c442a88ab15521c2c3a8837514ca0db4ac64a6598423074aaf85dd094a060c5324aa9943a0db46144a3d947a55320d3c26714fe15e43a486f30dda51ac0d34aa3870a506a54dc3711551069e53f95a1034e2a3e62f8c610c76316a0d3d0971536566c84b81a7151e2a8c97a868f0e1621d442a8849115608fc8b58750954718ec6494a8f8c7631d20d3cc7d194e129497a887110ea20ac424823f0a9a069c2c884cd151e31ba54dcc7b194a286c64784a50bba196443888751056212411f854d034e16442668c6d151f148428a4a7fab462a8c53f8371150b565c5334a7f94fe0dc45488a8b0c762a3a53fca8506e22a5c53f93ef0c762a6a53fc63b14fd2a5e54393ef15592a161b88aab150a2a5a551d5432a662a8c1b88aa50c762a52551ce1d1bea2a8c70d9115ab1612942949114ab475684ad18c571bdb37b463155a3ab463204643863b1909568ead195a50c7631d49f78c92ab4f08fc0d384ccab4b31f49f78ca6ab4731ec6528c8f26034c04ac555a1993e323431d8c9caa9751aca9a838b2a960db450d959b943a563631d8a14aa9354d41c58a3aaa7b417446b516b86ea060c1b04c0d8bca55aa550c3012a7929c61b48d1294cb21b4182836094530d4c39d49dd990632746508c5d18f232542c4958b22d61a4e38986930e9d1c6e38187490af255dc13a8271219a099c20a8c0d289229b453289dd06e229c454d8aab15422a2451485dd27c61294183871b2a9129b6a24959a94cb2994ac9865710ea21245368c571bdb317c9f78c5894db30d4ac58c7518ee18bc63d4a65994a324c3178c9a93bb27746f6837114da29924eec3711516277431e8a8e9bdb37b49f7837114fe18bc5404ded950a37b4707958b280a196a542c5dd0cb20dc443a958d1509303638187490af255dc13a8271219a1054606837114a130366418c9d1942317463c84a50b124f9442488ad2892303438b874f0d263254acdc2490c4d56461b68c1cab0b0e5c1a2552b829a55ec38187490af21134a95556b8e42188aa95d591085e00941e283d32aee09d413890cd04ce10543008235055e0c040689585147655aca9d4a3b947654aa51ec37106d228f26e4c12d1f9d2a8e551812d1b9141761b883691481416e60a837917fd403e82d900f0b7e4172ac8c42f005a5644178959b235d567e34786991b19567611d8326ab370e24accc3530765565e5328a7114db4fbc53655958b1216346d855938d1e1a6464b559186a60edaabbc703085e0f441e99576ab1f149c6a4558d9092562e25293e4ab0b14f4ac2558980760c5cac3c4bb0e015616391873d0a2e145437f908b06c20cbc1d15581894a560411f558398f2320c64f8ca1094a14a49f29581a1f6132aabfc33d02ed55f62c88ddaa71b31fc50f8c71271a329aabdc14d2af15586ab08e08aad70da4ab5957b0bba19641b88875146628c44249084aaf70dc451b55778e3e55daabccf0f2aeb55d4a9d55778e020d5c3b155618b1237da7e1c39d119d068e133952b034655e41b68a11143a287c5028a0d1f7f3efc252908921f24f920d1cc1d140e307c61595610b12068c0d38fc2a02f31e450c8c251906303480b8ca0a58f03d48cd4fbd84ce05140f083612836233c18283552aee28bc51d83691e123efc7de85dd0cb20dc44388a3f258e28827deca37025a3ef2abbca2f182a55dc7df957986da284aabbc8d706da28745028379064955beab7957586d255a2ab7c4152ade55841b69573943a55c650a863f13a955be56e8c8d0c7e327aab6c42f07a60f443818eb124061c042218721237e1b5aab5c371146955a61b88a2aaacf558c21750178b1207bc1bc9016aacb0d540bb538d83de4e32ab1c02504695586aaf8c188aa328ec1b883691e1228cc5208a3726021542aafcc1d184208fc980c5dd2602211a787c27101260bcc217802d078a3c3caaf956108861b7aab0c74908d21bcc249923506c1557e04980a9089a037c3a483890de60d820a6d0a102995576a72817eaab70bc415750a18ae606548508566aab3552432d48a391461cda32dc5e30d32196aaabc2090c0d05360a695549b17362c6c955558ae6554e2b395518de21d22aa7c77922d1553650d836d184d24ee6418a1918ba328449d8c6a9fb33f64844554b984230a499cc63b184d41ee60f8a07183624ee99a81ad2671235e50f836d185523561f888d1845a181a0a6c14d119b0d6c2b987490dda1d8c1ae893b0ac6099c04984151bbe529c039807500ee0d2c28f89410e0a1c0c83d837111aa234446e88d711b2233446085dd25ea1c2c25183072a9321b44384941891e174a49dc5630ae6099c049841506b61d2437687631276377ca53493b8e0a1bb4381807300ee24ec4a08947125e253428f85dd0e1624c432c852529dd551e24982f5299311a403182aea5a3)))) (q (q (ReplayFast.packedGroup 6 0x1af438188b30e3643340368087010a1d2422680bb1f163e4436483011f09030e45988a1219a01b436180bb034610bc05487dc817702ec00980c3010e0214218844d1f123e2c7c78487103e200c3bf840309d213cc7c68f7f0176000c043808502d601f478941a391661c6c450955f04e201b4043826701261054901842f01be00dc01283c51f86050c0f383970aa2068a0f3c42f006e00940a1955f012609c406f83c5240610547de81e691671c6c450827504e20d6c68a88b1116625d42268aa094ff228413384152a9629fa4bac267082a1d24a9a870314fd22ce38d88a106b60d7403680872ada099cab748b181a2348238dc8a1082a099c7878a6514fe09c435e871a914355541ad81990ae6107c13a806d010a024c45084470e921bb472f8e530ec622c4461803b294e551c080901b1c8e393c73083a90e9a25d2458c35b012622c4a53810107692286aaa81990ae6107c13a806d012622cc461803b015e1d2404288a125a122ceaaa81990ae6107c13a806d012622c401d94a7015e0bc4a6448b191660dc44584d378e521c0269ac1ef204134be09c803a9a5718ec61e4aab95562aa2693c607053a11a2692c09309ba137c1e291c69a43066c01b842e9a3f16346e84d15804a10ba587c3c5161d2cbe2be83ef25b12c5638592ac961f150c26e414d90864b9a036c06d029a2a3caa186e7139a0da46744a8395060da431d8d0e95070da468a49cd8dce07b44e68a8f04e2099caa48ded0162557c20a8b0f2b22201c54192f51a4d2a0e20a88070b023494690870b231614845414b0f961e0da431d8d1e961f0da469146e783da273413880b12abe099c20a8a6525aa1b9c5878d53162a4fbc3208b10962b190458a4b0f9b7e190458746e78162557c96a84150dce564459792f50cb21b846958d2d8a5235fa695c0b10b02462a597c0b10b022cbc385865b23152cbe5978e0c8dcf1b9c3208afc8dcf02c420a8dfb1bd21c2c29486e70e6d2cbe2948b2e9a4337fc5468e14963f14a4a7741ed939a2a3c13880b10b02557c0f68b1f06d2480c68b4b1f8b021054532920325aa373c6e68dc127de37120f6cded03da27345478267082a2c7c69095912b2e4bd41b488071a55349e1b48d2e9a4b0da469b4d2186d2348c68f8c8f8c7a2bb258fc267082a55dc69295910cb217741b48d2c83db273413880b10b02557c133841514ca480c96a8b1f1ae256446ce92f51c1634840f64b2f894a02c42c09347037e04a40c184cd21f608fa58fc5812406105458f95910cb2177470992f51c2d2c7e2c092031bde37e431e8b1c96370c1c18e49cd951e273458d8a71151e273458d827101621604aaf8093082a2c7caa48b2f1bbe349a597ca8d1a692c7e54789cd191e2c6e1388a651aa202c4aaf92d5082a2c6c5978e070c822c7a597ca8d1c3a19045974b1b9bea190458d4a838b02024c0df8a830ba9273654785812b42568c4e692031b95273613889cc9a4f0da46934d3586d234d24e6c4a50162160420a9203139a387c96a8e092b1621144159487212d568e2c092031bed5686abb8a6506d234caacdc3691a1d173e24785cea31712948c5559786d219642ee8d2eaaf71774a77d4ef0cb1557e016842e9a4b0da46925543829a54cc0365097899a34860949346991f0da46904a8389222a0a547cded151d1b9e449909710de1b9a547c267082a54ccabd95432b2e557c6479591151d323e32c85dd19264bd464755978b02480aac8c0b10b02105443a8849047e56360c181beab071c5c1bc8750aa8716046468c9d2406550a96ac5810126377e6ef92d4aaf754ccaa4555f98ea31f4aacc63b18f555260588581037e0d6ca9a55438c76327aa99c27128d554ae24786d6a60332446539301190d535631f8ad4a8d702c42c08093085e00b41e2945b09264b5606f818d037d462e39b88931052210c266823f0252060c0e050f987a610ba3b3c3990ecd425e2c0889310524b526f6c58126152a3625285812b16211441592d4950b562c2c48849115a1d3a541c18d01bd2a0639685148ecf1cac3b34a6b8bc61c4caac469d905e219a32bc42f03d70f4c55641a7842e0824301406d829a4334133841504e255eca9581a70e0a01b435e81eb212a195c1b88a8514d5195e62b8ded18b907ae38281eb0d3a195c541909506e22a3497a868f0e162154455874f15024fbc5254a8194fa163431a8a7315022a6e39694d4951b0dc452b4a8386e22a9c5418943212a2a324a1c70b0a524abcac546578e0a195c84a8942952f285c1b68c22942356445084943988230cc9f78c348caf1c1484a86568d3b1a741b88aa5152e4254548469d993e569484a8c8683d71c1434e81eb06e2294a0f5c431193a286c84a81ea8d3b2a6c651465b8a5235ea2c9c6fb0dea14520f6c4a52b162114423882b10aa133c32d83d527d638620f5cca5190a31ec4a1870b0a521624ac58849108622b442c945d0b2617142e1869d03d607b48cd49dd83b604740cd465793ba560c1ea93ea80db1c1420a8a65212a552432b837106d23c245178a3f1466129484b90f90ece01b4384872b0e4e28c45108a39210a0c1c2f190f4a1f314a41ba839914420c1c38883250e6e224c421823f210a462a84bd4e1085e1794556c3c50c011ba637484cc8caf55245328aa9145e1c1484a8a6504ea09c48668267082a) (q (ReplayFast.packedGroup 6 0x284e25084cc941f0dcc59b49b3aa3210a401c893b87a60f14a51464d80b602d2061c093018626a449d8dcf0c9a480c2ad83650dfa0c544d98429005a46b406f8a7f055526ce0688429004a0f1405a82ad0c0208d2326c64d018626a449d8a9b145d19364d4864d119e28ec061893b1352373c32688b3073a283c4678a3727fe10544d98a13147e281c51a8a39144214a42f1870d060e1cdc449886f1112194c251868b23e228c2509c9a913660da45044a0f812615bc214802d259926ce32688cf1365275e3188c228c9b193406189a912762a6c4eb8a2b142628b438283692ae5275e06189a912762a6c4d9c36d11430dc460a464d818626a449d8a9b147624ec06189a9153616e45538dcf143e27345308a0f148228fc50389d70e1614a439b8891211e1fac4d98a2106aa0c1c3268a3111420e8c1af86f90a3e296c0a2959d1471373e06982ed08520aac01280b48c9b423c38584a30b1a1f84a2e864d20ad2a6e17982a90556016c05a8a7f81f61b7a50fc6ff0ac60d924d9ca3f0e160c3c1b2835f0ac60dd48b4875114621a644d98a38941f283c1b48a1c941f14a41b48a1f0e161cdc448908f14fe28141bc958322d21a2c34c8a0f1536285a53fc30f06ca0d7c2b1837522d21d4450786991366285a530c93b154e030c4e689a906da373c1b88529082a30ac60b8acb14c22ff4844889314fe0f549f58de894c30c3c1b2856314c237a631c8a96942728d41b48a12954f26a45538aaa9b9f0dc46144aa79352373c55395709bbf03ec05a4dcf86da0dc4698d52f18412c7e3459108954f0da45154a83a93e4fa421f4a61861e0d7c1ba907b13671cbc0ad851e9277030c4d4893b0e0a28b44d98a83119e28bc51d8aab27fe28dc1338415163e29845028a13154e285a58fc371146e4ffc133841506da2a5c60f8bfd154f178c2948fd8936724ec0618a5b1a420a5c4d9860294ef00dc2144a6194c229b61b48a3894c3178c3868b1f1e11296e2f2860114b30f142144a2d8ade1d22512c4bf0332159a49dca25145a233c49d89a906e22912512ca2d119e0bcc13a827101862894901855b154629b46904a259b9e28b4467893b05e6099c06189cd135210545128a5907b2296c5528aa70e1618c454e8a610e6e224c41484d106362972530c5210a4a374453b4a5d8e6e224c4318829098e132a52dca2d119e0dc449d4a5986e22972512c80706e221c443a8865103234c444a85dd14be2984385863114b6377c512830710da1cdc25084a30a422a0452c4ddf870a0d341d84a6d939a29b26e7ca2d119e24ec4d48dcd86e22932467c38b119e1d8c2ad8d278df2434249dca2d186e24ec6174c958d161b6249dc0c3139a26a46e68a191942313c64a8c9f240615bc49d4a6d8e42349c536493b85e60ed41ba927d127532561ec870b0c6232546e785210a4a31ac6e8c4b71501373e20a92df14ff20544148a7e9b9b0bcc1338415100e21c443a8865103230b4698c3d9293e10fc10d8095055d349e6d08249232934868df86d89a2b18c46984c0f8c622a5a56ec63119292a0e381871f1d62480c3af83570ab2303a51bc3990e561d8a516c9a9145e2a0c13380c31352105451d836906e228dc516880710e22194a4f822113ad2a8637c8738951f0f6486c4a83935254ea53fc4d1036210fa51ec72d0c4528ce187935e9423323431f8adc939b0f2c21449bf8dfe0d824d4c57503db0654aa940c38ae601b4a8a80bb818602ec0f684490345253e1af86fd0c0107b698580bb80da030c38d955f012607b4226844305560ab417694f50176253c4ba81dd085e4354ab14975833648ea4a7c35f062a559a05dc8b3073a02ea46fc6f906c922cea82876283db250403680c30e3607b451748a1914207740f0947706c922861af83630df2076c28f41ed80da22cc0618fc324061c6c20a81ed06d2228478448d78a4a29d23eec30f072e0d7a0f6c0c3116610bc01b802502860f141e88fc3240601b438d90cd082a235c1ba81dd03c20e5c1b286f30df207b428f8e6f0fba4e345548a1106da3efc50248d79f8610bc1e292030e3610541af83050de60c3c0f690171cde237c2ee8aa91422235c38584a521ea562a46fcc751922324c7df8c0a916701b445988cda5e20d92459c0c31a4122861b8905d147e250c51947dda0f630aa38dc2f305520aac22691f5085e1bcc01b83650dcf0d7c0ee819a818715cc98580c283db111c91f82aa817746b437380ba8187024c036841f0ae6544c06181970332230c8d680bb03da0aa4155820b088e0d7c373c2d70db507b68d6803b03cf02bc15540c38ae6024c3a482f326b21bc437982a90556159c1af80af032e0e1ca1180de817746b49ab80de80db01b46f680c3017601b454781ed0dce273454140c3817654cc03640bba14201b603682670126105413880bb0af2480c061955f0fba1c6c223848f0922037caa586bd147a15e404290950712397c7298e610ba21d34290894f03ce26a23eed4ad01751c6e05d85518af2174a061c8cd2aa902ee05d87050186110c3a441e7937e237c09692e08187030c22488a10176068e21783d30c01030e05d88a1085e0f4c1e28d268177228405d84432af2480c53f40bb91424334138806d010e021445980c314fe1c0cabb86bd034602a47c58f910e921b1405d41a3818609c44508a7f2aee) (ReplayFast.packedGroup 6 0x2dfa5a2c36906de2dca553ca81182a2a544a18a9d86d62d3254ac36b16852a0660e8a7786d62d0252eca4106d20dbc5c04a41969e0dac6154a31aa664f82036c0bb00da4f82506c0c30856030c05d806d27c20bb4a354a0b860a0d7a501c63f15d927e631f8ad693e318fc57145cf93e2173c52049f580720a024f9c48f085527c60ce80c3017610aa2e7c3710b9d27a60c18362919f2f4cac58bdc8b9f06740618415119e10ac05d89e90bba0dcc7038b4f0886173c55349e98186233c215819d01760dcc7038b450886112436b93eb1f1d233e0ce80c3085602ec51889e88b9f0dcc5a088751c36212429088cf0af2173a4f4c19d018610ac05d8373168a25d649d842e919f2d04ac58b428ab3066c4ba83628187233c061867f155e15644f4868113e527a61b888cf81861a0433f8aaf0ab22cf41b98a0c8ab3030c33f867d0e8e1d0c46793ff13e22abc2ac8c3b06e22a54552863115391566061867f119e1d1c40c89f507161d0c4f889e90ab20dbc34089f906d22dfa4fcd3ff0d0227e41b4863116f127e633e868106d22dda2acc747103227d41c587430cfe27c49ff867d0d0210542ac89f914030dac61449f993f237bc1b58295140e201c133951693f30dac61045598ab22d324fac67f1e621a04049876511661abca8880de93e31c7c758875f085236841e8856706b21c024f6c267100d27a606188cf06e20dcc4f449eb871622ca4f4c68113d22d34758838b141d27a6340867d27fe1562467c0c30cfe1a0455788cf14321a0452048cf919e0dbc46780c30d0219fc55789f9141627c47de8a0301861a041b489ed13d2385c50049e981861a043a18f310cfe1d1c512836913da27a44f58717060e0f642ee89cd098a297443088670fc220bc25084a309a227d42908a8094bb030c340867d14ed13161ec85dd06362974a4f84c5226d3ef61b888ce93e3030c340867f155e27c44674a0b81861a0433f8aaf119e19f488349f98cfa1a0420a89f914160dc44fd8fbd14050d3e187869b070a1c941a790e506852a0e1108ac6941719fc34089f186e227c24fcc67d0d02441a467c0c30cfe2abc33e8415119e27e450583d9052a201c147828b15050a561ec82949f7b37ec438886514ed282e33f8373141528d61b58c1693d31cbc0498aa30d36158ca8c9391146600ea467c0c30d0219fc55789e9119e0db459b8a35169a385e3908a28946b030c340867d146937462c6874e955f1d1c96d49f986e62852467c6810cfa2d145a38633155d20660cb839d0ace06a637b8762818706a42b9930b0352206406189f90ae607b44678dd127fe285450b863313a927e670b881891731484a224819903222e40d48573018607b44fc4fb78c12180c1f892e290330dc406188b910313e468c186de9f1f462436f4f8d8ae606542b386fb0dfe434c303844b037d29fe37e90d2917306a42b9930b117129862b18700917322e453f81a9018615cc0f68a609f132dfc7bfc36f185129862b98a6106de480c5004a61a40628724fecbf306de327a45cca7f0352030c7bf88b90ae607b44fe48b9835215cc4a08f891efe29fc0d48573018607b42b98093082a0dbc45c89ed0e921bc43798567032e43bc530826706be0e1c8cb86de9e273c4c34d4f8b86de2dda7c4c3691efd3e161b58c249eff29fc0d4857303da2822789c2672af53c261b58b38954f2a9c3294e61a1d24de270ec73102b6146253fc0c303520dc453f85731c0e28c61b98a3095371c7c3af41a9818606a470e8e61119e2a6c6e84e6f86de27b2730ca9b119e393e4f4836b140d385e0618e169c3b030c0d48e1786e2233c5074def989a18c46254559968a18c45a341a98352383406185591bde27e64f98a0c93672ecc1b78c5c8ab306a470680c31bde15644fe80c3136627e270ac36f140137461b7836913d927e606181a91c1a37bc2ac89cd1ba215644e6836f13e227e45008a0306d2480c4f6855b0d3638541b2836313d6229c37e83750e2e1d4434586992ad627ea6e8c36f1c1a27c44fc8a030e1618c44fd8e1511261cdc29085251ba227d270ac86314ed15664f489b32ae2287438189cd06d6480c50385590ab61a6c1b283630df21bf41c3873b075a50248c986d89c1b15d4a8a4def818637bc520c3711481382e1e890989bdf0dc46f74dd98a4a14a46ec4def818626cc6f7493b8072009449d4dfb8bc61a643294def8352273406184151bf6382c2ad836306ca0dd437e830f14fe17741b98ff9169e2cd438b8def0d161a64ab58b469c1737ec0618e07a4063fe26ffc10105f137ee0618a3e9bdf44cc3a84aa78d161b5a53fc3731689283e1b68a0e8353030c0d48a7f1bde2a9a6fac36f176537be4d489f386de27ca6f4c3691b9f0dbc5b74aa7941a2a6e2ba92da94ff0dc406181a910330dcc59e41a9818626cc1338415035226a450c89a91032296c403887106de21944f88a77a972527a40cca0b13d228541ec8807052b21c443a88651032527c14a843e943328644fec36f13f9298652d880706de21c450189f7112a4baa52dc36f13f106a60618a7713665464133819d0286296c1b88a41082a0dcc7fc8b451676480c40383d90ade156c4388875168620ac40c843f087606a40d88fb70b76134252dc371147d29061b98b48947f0dcc51acb45146318fc5574a2186de2dea50fc36b1691))) (q (ReplayFast.packedGroup 6 0x34528c5d34b0a994626862822e96eb0dbc1b48b74a3070b5435e4f858e4a0c3c1af90e51f0945ae2a18d32a1d343a406f5133825206f288ec30f07320d8284cc30f07320d7a83dd2ef22d1415e2c685c29f1b15d496d86831f19405e382868321353fe601d831529853f66419884494cb0dbc5c849eb94ca27aa672c70b0e2233927e1c059016528861b48a209a6704f42724d298cfe480a4e9c22d045600ea036c06d13a634a268fc36f17752c3e2c48d1e93a701b4258857113a634cc58784289a6701b42b88d329f0b0d44a7e4f23858e1b62614ca9d18513c3e1118221158939be2c885891bb9393e872835e9c2b15f405683ef08d137ee1b28361059e0a02694cd170855274e4e98d29085537be39b889306de210c5ba8b73210a2dc26d5c36f16d534ce33f92629a5301b468bc67f24c934561ba836295d71bf41af49d380da1c1c2b895030e921a044e98aeb1a1f3fe450e4aeb93a601b42b887070e921a04a818a3f86e238524e9c06d0ae21c1c3a4867d2a06274cab889d300da15c438387490cfa1a0451f4a5b843e2b8a4e9c06d0e0e15c43a4867d0d02540c1b88a5b06de18fc4e94a718c7e2ac251dc67d27d528be385870d1b5524ee396870091630c3c1ca835e8e371c1c3408f148aa315c4258806300be138a061d16b223501b62a8806d18ba37d42a8806d18ba030c6f7871b14e102ee33e893a80db02ec6f7867f00da030caaf90cd012628bc458920308862bac7c8842f00720f4c51d4aeb8cfe480c22186d70d8210bc01b8d14945f37bc33f806d0e06426c2a88a2e817737bc33f806d0e0602ec3a449f38cfa1b5a4bac703061e1c94380406d818601b44f9867d08561c6c4ba4a31a1320a024f9c06d0aa2030c6f789f30e362b74061867f0e3622c4aaf90cd012628c42178039006e0f4c68a8d0f0926110c9788aea9a2b03741c382d106be0d8c3798f229a1f19fc3608a3b85021a6c36f82f722da2bac37c86289463030c33f871b0aa2557c86680931476124c221842f0e9200e41e986f30dda2bac1c3835f21ca28c2575c0df05020e241af4a3b8cfe1b5a518c62d14751c6e33f8a311e1e1c6a518c2f314612b761b78bb694770dbc5d78631176101b62a880c314762bac68b806d0aa24ffc68886311a1d28ee2a880c3082a2b7451d8aeb1a1634646868589085634542e78d109a2b19f42f2860107d210ba575c36913e52b762a889f315ba0da468b85510c7e2baa5f0c30f06cd2b762a8959b13e52aa629394f8947719f480b49f38aa230ba2e7cdfb226237b22a8c0c30b9e01b42a885cf1162030c4f98703085619fc84d8a3a93ef3e145a449f5860e4f424f9c5510b9e4ffc45889f31a66345469449f38b9e4ffc2a88369191a2b7464f406d80da27da458c0c313ea01b6036842a8aa3030c45889f30aa237ba433d3cd10cd27de33e8974916322c4061867d1bde27dc4ba48b18b9e030c6f7867f00da27d445887032136283e7378a0f1c9d22c655480c30b9e37bc03689f52abe10bc01c83c511621abc1408be11cdf0da41b88e6e981f0dc452d4be18cfe426c2c088b30de63f0c9bc8493181d22c6217803911612aa606185cf1bde01b455489f587161d9445986af13ea10ba554c0c30b9e37bc5f0806d0cfe4ffcaaf8093085e00e41e28fd90d5e0a04459839d01be124c5548c0f8b024472554cc0f15513f66061842f0072173c6f7806d116319fcaaf80930eca1d7c1cd839d0df21bb406f8281213622c41b2406d8cfe030caaf8093017601b47e191ac97c328dc9ff84151902324463a8c8b181614a42f1870d29f231a4394875f0d164224449886f0ca528661b889fa941b0da45b645cf8b9e030c33f842a93e30dbc5f045cf818627c450687030b9e3f6450c909b08553f660618a0d0e06415a506cfd913e2030c506907aa13317acaab507b882a428487d907b226642647045133a20e4426385958b0b1214a44248843115a216458fc74f163e170a83dd07b21f5441e1b78bd8a1f72f3c1b78c78a14332841b78bf4a133250c84bc36f17e541ee64f8943190527c64f880c3085641ec2219202a0f71c0c86686d71f221b04217872100720f441e98a3320bb092431450578e9210ac05dc5810175405e38287490af210aa5bbc36916ed27c64f88fd99bde25062bc89409bdf030c2154aa780c60fea4f8c0c313e22a9c4ba4c1f915a37b254aca95183d37b634c87130e9d2a9e4f880c313ee10b4505c3d3262127de6f680ba93e3173c0618415141a2a9c4f88a0b13ee37bc78984a51fb20dbc4674fd98bba211c4248855100e0dbc133869b16ce0c1c38b86ea9e270dbc5e94def86de2f9a4fbd0cd082a1c2c6f78e07094a30ac215836f13ee42742c087490dda3c4c29085250a2a2ef2789c5dd1e262d747dfc3071f7b222496f4e1b86de2f22703c36f171137be546894306de2f5a546c36f1795282e4f88415151a324463e8c8726021774252958b0b12099c42288490d3622b460891130e2e0dd4505886c951b10542158a8d29aa27e4615c4a50bba1c2cac58589108a211c424886d10aa22b41828807269a446a546c70b082a285463a8c812b1616245468849088e22b498486d693e32dfc4f84b8186de2fea5bfc36f172d27c664989f1194d2a9e50680c3154d2dde1b78b7e954f105452e8aa7168a0da41b78b751286) (q (ReplayFast.packedGroup 6 0x2e9c5d183070e22250c2c492ad0e6e22a4449874f0c962222520c1850f721daa40bd0df0e6d1c36382870d223a4f3484c818d2b511c360d195a5256a405cade8c350e1a30fa21dc81708751c3638695bb15011c3638688451942060c5518a4113ee28d420b958a8e1b2254415917707aa1cdc445870b0e1a28ec64d4ca1a74e08fc6298417194156f60d18c2eab4b56945bb95bb869a56e2a44c15b29115696ad695b1154656cc0c195a525cd56e61c283b2ab4b0dbc5c48b970a525692adbc4a5212556d6011803907ed569638595a4ab671a6c872872b25d556c60d195af86de2e12ad6c36f06d22daaad5c15b05c956a63958399061e28dca0686650b62142c38055a7aaf6434c301535d8e0a17949ae55a5a55e4e9e25293a6ab47353c31c8af8ab43169c9be559daaf61a0c300860307d24354a89559b96ee30a2acbcb7718c137a66f4957895bb2b74630559186de2e52ac7c31506bd55ee37e85eb1bf555e659e957786d630626e2cdeb094a371295acc35256a30baab9ccaf02ed55c68b4911319a555be06a91c6aadb01b48e385b500d94ea60468093019a4ea2aafc08f004e54ca172d55f05ca563c6aa556ba90e0d7a10cc02b043209ec06f555f9a96557c6be5543aa86544aab3c36f29dd557e2928d5aaaaf43043135517814e037a9abc08f006237ea98ec90119c70dac49349e98e161c443868ce28347443c0d144d38a8651120d1c9e907da068c2bf813d0a8647a40e1939301ee420c0c0835126a5068e88789e907da15fc269931d259a068c61a95090afe04f4a8b935689a715fc269550b890630b2a84cc3f2847149c61851978e3e4d2c2d880d5284505368bc8587029927a62bf950b221e15fc4f491972a1128d651a8b3aaa3315349c6c1832a31465e2bf9197259a068c9c69017152a4d5ea9d935713ed5556388870f18094e3637b838b271a4d2aaa9cb392a970dac60a5549967e0dac60d51978afe552425893b72a06065426e84e3238e05042da850122d637ec37e9196aa932e8498e5547aa8e31fc2c38c70aa8f16342c48c64a6af30b46189357186551ee06c85b328f5550e06d8280aa772d2c1b58c26988b313c6228c46aa6b0d7c1da94a3858a03e417e4c45a2f2424c622531da5a2405c0d18c351116328c64f8c7d18a2105cad2488b987a190456647678c8218e464b41a38afe1d9c0d184d38962065498e856a83471d9c1f983eb07da15fc0d1888b0e3e511426984d922d6528aa99c36106c60244a4355198b0a52b26f7c08f01220d8a445c3690afe068c3b383ed027a443ca8b888b16ee545c6f794f987321caca7c8762aa2f0e2c0e183b501f24e4aa8ac4af1a6d544ea43803b2a0b06446fd54f9a9724472a77cbd322f22f12a51d17b038606f49c98191019e00eaa43c315062e00ea8bdc08f22f5420e0e180f702f11d9e2bf950b0ecd32b639b87110e1e32b23b3d10f1742420c80b94a303461d9c2bf9487071652e4a64c36306c2024437c93e8a97306342d85083a02e528c0d18767271a0e2c1b48b77210637baa51c57f29465422a43d48709b952b6693934aa94f0e2c1d94def99521c446f7535789064d5aa51d0170afe068c37b934b095e1d9c09e8ba109ca521e2908b7728ee1c441b48def86de28846f78b73082e2db2a3bc36919514d5e20b8b988ecf15fc382830f07321cac88e835f031a1d9c140935727211d9e1cc830f06be4f341688767271a16c428184dca8d70b14140542383be471a9c6c4af27194fa61c590f306c64f861688760a79b0c3c1cc872b1c9e0d2a9c6c6ff06c24e0e0ef85b0a6af1bfc37b857f07320d7c872834b29fa05b4699534f86be1994380534d826644ec0f9534b87161d8a0d1c1a3032a540c9db91c7221e16d29a3c68f09064d1a994c6830c014c761f68a58a5f71a3ca2e516b8e0a0c542f58700a1c7105c9f74d2f86de2f725bfc3530e81068e0d18b7e974315fc8b54b998b0e053484249e98afe148469941a383460fb497392d126511b862f18699269e4e0a0d1cd2f25ce15fc0d1836906de2f3c5b98bd3069e480c97092ef16b61a0c5dd8bd10e2e2e6c2c6868f0e9e120c456885d0b86148498e41a39a5e4b9c0d1857f0b124b441b4836f14ca1b845c9868f27de105c5d28b6d25c20d3c5cc8b550e2a12ac183874f114e22242f18ba10e424f6a370c57f0d06438c42c885710de423c4f4868f0e9e1d5437083750caa18041338aea93d3480c5fb46e38dc60dd432a854f04ce27a2871c57f0d06438c233847f0b86148426e84e50df61bfc0d990d325f534be97392d11a5e4ca69948e06a68f50dca2e532986de299498593ef082e2e0a985c36f17254c2634d872f21ca4baa96cc13d038534be0d192e725a215fc3418467015a4b64697930186de2f42697c08d0c6a18042f289b91a5d4b66341870b0afe1624980836f25b22244847945d0d1e2e4a980c0ad011a1a0c1b7891b1a5e1802977c67d2405134e37b84d30e714bae1c2834d29f934be2bf86fb0bd617a469784e2a5cf0dbc5c54a7f8c0229fc30452e386de2f6c3208abaa5c312bc29a84dca5b31cdc2909328a5ab430431452d18afe4b3633e930a8347024c0d194bd0b66471e06e81e521e5465e11786048347540c2bf91970d060fb40d15197885a0f441e29508a32b1a0c1f68600a3270da45be4d1584ce) (ReplayFast.packedGroup 6 0xd3c6028753114e218c421937b07aa2e8439d86f917da060c9bf8c2e86330dbc110831915862ae455887152bb957de9d092e2abeb2d2c10f8ade94b755b4af893a90b5e36ac0d195f514b540be9ed86f72bb5296e52d8353150708c48174a5b95060dbc52d4a8395062d3aafac5872a8e0dbc5e34ccfa2d2444c66755f3a2d2444c66855f1aada381c61955ef98ca315c62395ed8a462a3a665d1692226332aaf5c5811a514c069808c7a97db1c0cabd83650e42099c5f6556d9b564ea438181a3032a15d4ace87490dfe4d5c1b283611bf60e2401595eb0d123024ab691d8abd70e240ca90ed26d157a62ed8888abcf31ac62e9593a2664cd25f6d5e50d1e1a64ac9836f17d95796aec91310ea94d269a48654abc70d4439d55e18afe4b82371c5890bba1a3c3aa86e30e9d43a61b4953a984f43a461355df8e2a1c5c66655dda5c612ac9d04c058e2a1c5c60255db827a150c26f55d98bba1952aebd5d7290d4e3e9c78dfa9803065460055d7827602b40e055d5969e4cd459f51c78aea06549ab8c1f238e5752acec1952b3a4b72aeac5692ba7113c0df55d186d243a61b78b7c859f16049ab8dfb06ca0d8401582cf073a43a27eccfd909ed5016705842e847f08fca028652ab9f00e426053a9a75236aaae6c36f17194d1e9a3937e9f17068c7c555cb986e0da467855c98a6a51127c5d10b1f163082ac0c369168136ae6d58f0986d23c226d5cdab182927b620b83d922ee5604416818310aa27b41b255c787920fe29d4d4c9032a4ea2ae2cb451501570e51089f6ab830da454055bf86d62f3aadbcd1306d62eca6e7cdcf1831442e1b5910aab630da451a4aed96e6087c576557b9bf60d9401a957aab4f0f3c209557b807213049c8555385a20a027c6cbab06d6342a622c2d5281129fe3008063045d280625193ce887b4c540df41a3a02e068c21e9553032a55ec2ba8c452ade280453f8f8c94033114500927d032a5676ab785b4aaa70654a649552aa032fec99a8bc4a7df1c3c958512187aa44820d1c1a3087a2804aa993a9a4fa465a97dc5e52a01340e345858515352c7e5d1836b1a051c3642c88a7163d068e0d1870ca5cf12e438052db87aa117a6ddd13910012ec668d836b1775068e21e81a3202e30d46168c33188230ec2c4841727de173c61e8dbb187110f60d1843d2b5a405c5d8819525b62fc637c8a28976310f4ad6932706de2e4497d81a3087a56b480b92e706de2fc45dc8bab0b12105c9f785cf176a36ec5d84bf186de381c20b8bf1172e2e4c33e958b06de212442188ad10b249f45c38523163d4d1e422882b22ed2c7e38a858d163d4c9e1a9943ea5f7405c1b78b829b7719f43908a3b1b7651825f8c41727de2e5a53fc195140215d49778c450b0a50f453f830f17e2569a96dd57b1bf6434c011803907ee18126ddc06325fe45ac1174da5a2f23694adb8dbaa3f7018c892d12507ed3e3660f86ff0ad610a401283c523f62fc43034ca5983e03449f64c1f86ca4c9c1b04bf99092307a5dbc3991f0929fe2c0868314fe0fc49d4959c94031c340ca843d176e2d345fc94c914012fe63868195202e3e3421e8bb71946321c6288483193e2d346538c450d1e16145fc8aa318224b8c45587750d9a0b745704bf9887a30a45dbc1a30e1a065480b8f8d087a15d45db8bf929be5324abc852918121614a9d8a350906170caa48859094620a464ed133099930260ca857518034b6c2b44bf9976e068c3868195202e3e3421e85750e0a31142c28c01154656c42948bf9181232746298c1309061c4440b4c9d8e161de497d4c099546313c67295c097f30654abd8575194a1c2c3bc8c9d223637b4a2e837517f2325a600c74917e355bc0df93ed011a034c879923b2a3647625dbc1a3087a4ad4386819517e253245db88a9112a10f4551908918112fc621e8a94976f1c347c6843d190a320c6228c01191110f680b81a30e1a3e340ca85752b5a2a8ca648c450b0a2fc4697836f176e2fcc5d28bfb17ee2d9c24192e3114e22b440a885d0b86148c5e281bf096e02542b5841508794b8e34787170e9d2fe61b183610d16439437f86f90c5a27342b54bf183461c340ca95ad299231142c28aa3202e3e34971836f2b7e14a45f88bf9268e1c4439b88911132423c42e92fb0b86120c5d3534796aa4d1c5b44bf997e255ec5b28bf90e221cdc448908f222651746f683750d162fb41b1836121ca1be43124bf199ca2fc45d195c18906205aadfcbb50c822ada971c70d1f1a4b8aa64c38b299156f61d190f29f1b15d49664d27885215aa622c1950aea3e342b44c018b0a4bea496c529094a24b46008d270e22060c39b889310864dfc9568c44ab63317c3208ad0ab53060c0de53e986121e8e3d181309a4f349c9f455a585aa0922a8cc15b27994e36104946aa1bf17943024ca18cfa518264dc67d0c111c3664d8c3f1936405c0d1870d186a4ad465090df18654ab62c291098e524d2a86fc4a5185a437c59c8c3b17fe105c388836b182a4abc2a950df988230ec20b93ef187a19f488445538a9a4e342a94ca1993656f2601d0891805326e3869017193656c4973836f172a0dbc5c4852906d20dbc2528b8316a61c44956884517222dac20b95192125326e0d195af25ce0dbc5ca836f17120dbc64d8b9706de250c20b8b9099371294294836f16aa))))) (q (q (q (ReplayFast.packedGroup 6 0x20ac49684cd02520ed4a5882cb014e1cdc06f87111249275e49a90f12ab11dd61b7863b2a761fbc4eb428b86d60dbc11f838b2a5d08fe1128bdd047e2d345bb8921123e53240c690f117ee18f4562423f847e0a1e1b58c4e847f1e6400d8bdd189a1294112872929924d2c93d808f030606342c2854f108a211c43288550eea1a2c1b78c9f128e177411f95d921e2105420b828b050e328c62885fb0d9a18bc2c083d508fe326423086b72a2d313e1128f7e989b0894ad08c4b86de31f25eec22507162f74612cb7716992f76112836b07163dfa5dac6ab27fe1b6491986d6975b2ddc63e4b7d9442327a5b0cb650fde2d8254ec80b0f0d24ce0c1937e921f4abc9bf4799943e37a4a64838b011e06343cc890f21e224be31d8bb48f330dbc31d892f21e2317a1a7c36b1b9d0b3e15987988037006c1a782cf2b66006c4998a9d0a4a128c5be8bad06de2d725d6c9370bba441a5bec01b13f22a76112894597ba0dbc643493380362eb41b78c5880370b3cad994c9032a2a744a28529003624cc5be836f17812df62ee8d1f094a24dc1b78b58926f1c447df49338a5253240ca81830e1e4ac487d84a30e1e17747df836f16b5006e29495b3299206540c1838b2aaa006c6358c650bba129496f884310de22242a783050b0a0d7c3b282670d16195200dc529256231e460385dd094614a41c58933126e4224449882910de222499d84cb060a0c2408583d907ae0f6c1af801b04ce204c32a865908ee106a4a2ca9d059e56cca648195030608940ce894516fa300e1b78bc496fb128c4a4c9490bba425a4a4c36f29de2aa45b3494598de31f44a48945193e3044a9884a30b0e45e42ee871d268e2bb442283d707b6051c415886d27d24cea54ec2cf2b6653240ca8183143e2df454e4bb1869a296a5becc4b1bea17741b78bab16ae12ac8bc8aa99506211254ecc5718aa12ac2c3870f0a4e45e45768845028a22549e68c02943f089456e42cf859e2a524fad46521110b3e4fa83691bd227d454e82cf29f2287caaa82cf0a520dac5a08b35167e42245548bb11126105c09488432b6245e42c095a8859f0da429489f7032a4474aaa85dd06d62cd459f90890946224c44887e110520c1426582cf07b228d254ec9f5044a2ddc54e49f593ea37a46278529044a2df4a7c8c25144217741b78b7116a21c3c25183071112224c6564c258a522cdc6129555183630745548415082e305c2c08be90cfe1bcc5b6818321a60d54565821f1d8d2db62c3814d22424d1a4fac195223a37a4627852916fa3134a97836f16e22dec5a88b6d0e1e128c2ee89f496fb4ce41b7863b16f9313e1128f88989b2fa437982ce98970dbc5d442cf832a0b3a624c41715512fa633f909a976314a439b889310524cec26684a517612f7e89b949e97b70f646a14bd787b234ea576cfd90a9d1a7634e937a90cf340468d8aed07b2128c14ac867293d08960d18225052a2ef65eb836f19010a56112829517b20dbc6414b9d86ea3012561c0cb107a165214ac29524fa2b0a56bc36f1909296e1878e4f29f90a565f482251586465c52d8bdf18960a541a7cbbd06de319a14ac34f0bba12ac2c88ad7151a0a5256bc4ab06de2e745ae84171506497214acb431892316420b83d90a9a0a54422880710ca0a2c9bd4a5b97d22b0c8cb834f044a16046948bdf0bba312c56b836f177a2d7452d8bda95af321431e8ad69897386c6394bdf97be0dbc6444c058e2a12ac2c893770ea52fb601a950494b71c54255859114b52fae2d88eb096eb02b4a584a9596ea2a525f4d56d24fa4df42c2943d0e0612dc0ca8723271e0c3cad085750b5247648eb95bd01a61c0c25b81950e464e3c2ba91d717872e8c2148025016e06fa5d1c575032a107caeb4b9f8056037a561c22516ea089454a4a8d8afe40ba541c3070e3a21b2112cdab24fa089252dc3072bed08966d5834f2752068c11283192bbe55b4587886306a60edc1d982c906ea1d4c45388291086296c1b78be3177e45e48428183082e2e7c2c08d2921da0bf252dcc69191a45e48428183082e312c2c081bd025204f499d8c5a90c72a3463a431997d20dbc64942259b560d3c9d481a32ada16bcaf8831915861624112835307660dd466788a71052210c52d836f17462f045b1871509560c1c44485db17d61c849ed873d176614844314a5b98d6313c52d857f18ba148c431c3d922ed08961a78ac30b120e940ce835307660edc1c4886306de2a0c1108225063640547e7813b24523fb40e49181243e3d947d380fd016d2a0e1a985891505218e1a983b306ea16241a78c050ea6229c421886f10c62f0c59f93c916752f0e10f828b159e105c40348638b120d4c431806d04621cec8188721082e31343198ace97434cdc3a94ac3a1421774561836f178e2e9c5b484ab082e0c1c38e90f521092b0e2ee8c71169e314c20b9085108a211c43288550cb20a2c9bd949f07aa2e846314319abe24ea46d5834f0e06160418c90a10b120d4c1d983b706ea333c453884314b60dbc5e09179030643b493c4a5b98d645e40c191112bcd0c662c08d292ada57c46d5834f0bba296c2c4835307660dd443183192bea1a3caf2828b1671218e1a983b306ea16242ee834f10c60dbc5618bc316ca57cc38a84ab060e4e82561c3530c5e1cec3908b8e90c70d4c1d983750b12) (q (ReplayFast.packedGroup 6 0x446c2e285c3038e0df4079919a914731546248c428e1b20a4386483383064ac2089c6550226149c2948833167e443c59e48338caa044c419910f0a4e5522419c655022614a4abb411393ee044c88784d10caa233c38585892a5e0dac59e87bb89ea0dd41b0876f8306243a27ac70b1145044e268865509ea2d7418f85dd0a92551c52e870b2a922524255819d180a45a40c188a7115237ec444883303fa044c27b876f0f764db25aec54929f113d6268865509ea552c3bc494986ea0d840c1891e8ef315fc59f891f0cb3060c88844f589a2152432a819d119e55e461589ed0c7628d4a9d85810cfe0c2c20a955506d6306c5b68779030641ea268c6550cb213d44a48b4f1c0d131639b889310520f6426284d092932d3ca6a44f58caa13d44908e0729a913d632c86550036233c4a485af09ea2d7434d90e525d61cbc1b7863117992d7687d8b610bba0dbc5a1cbab16b62eec58ac4a3126d13d6aa384f50d364394975872f0c6231da27acc7916c21c2c6038b1526a61de466592e328ba37b41ba8c7b0d1631dc1af90e509ea2fa476e83211d2d13d663c85dd18ae31942518c472bde0f6441393cf0c4e20c420084f4962b315c632836106ea332c99a88a7025220a40de85812bdd252632a88cf032a0d841b28949162a0dbc5af4b15803656741ba84a106de2d0c5e09169162a22a25a1c1951546177449b8a709293065413382251292287e293953118a925261ba85750e16579c39b8893112221bc8478807223610542c285688cb3196450f95c5032a12dc9be857506c237ec2b585a9072a00ac01c8e610851196632c892112922e2232ccb430cb22d745a24b618a4e14a46d84b5d8caa06541b0837506de2d745afc5270a522ea25aec70b06d2553c5b84b4396ba19624a4c36f0cb319644a44ac7a7b222424a4c94915021d2c0ca857506c20dd45638b3d22665752563c19506c20dd42ba836b2a92564c60c4a1f943e1d2c5af8b43158e2d125a1cb5f143e1d2c5a18b4496bf287c3a58b5f15022b1e0ca8ac726f92d7e50f874b15022d0e0ca85752b3a307c378956f0ad230240df844f0e91287e4678b4316be287c5a24b5f96862d76467892116892d0e46789491502287ea8181952b422b1a4a4c8cf0cb3248454046558516443c50f8549044a0a1c32a95b30d362a8c872818325d61cbc5a185890cb225244249566929322b41b78bf31bda2fba32cc589193e31bc64c8bf922f1195650f828b044a2d7432c8183129216246378c0522f20dd4423835f10aa099c32a46598b120d841b2837504ce55c445388a910de19541b78bf316ce2f142ee84ab16e5195664f8c110bba196432a841716be328a5aec287143e0a2c1128b5d03062d840c1894998061524255894896c315fc64f8c6f194e17748bc838b108e0d7c42a813d04ce19640e184172a6a2d7e68b8c5096bb43445a1cb81194d287e1128a1f16862b8c5a7d357032a434c6fd836521ca2d7a5a1c28b044a2484571cc4b17a5287e145910f044a287c0ca8bac924306544904ac78b52307a50fc28b044a2eb4490c3610e0e12c4a81959d0eb64e3a48fc52727dd233e145801b0b9d20565ea84a50dc72d3c49b8b688b9f18fc571836f158d10fe68c836b17710a2e1458225128a089450f801b050e2d0c5fd8b4d17e617745ae86ff0de61be437e830f16ce10fc5e984a516e6211443888a9119e1b8c20b8bf717d22e9221fc22517e617744908bfb032a15d496e856b0b0a55bc20a85cf17de10fc879836305a2099c87286550c5a2fdc5f489cc887f248448f8375070e444c06f88a721da20545d281bf07b2025421f4b5d844a2fcc5fd8b5d17a612942c48b6103064e9c42288471092215445686e117de2dcc9848b6696e70c1c38b886c96c32a8c1b08b6706ea0c1c38b93a122252d761128921032a15d41b0836521a637ec1ba90e516ba2d7e0ca8365042e00e41b083890aea12dc2b5821921da10a25aed1332a012d0e1b78225187d0a1e112828718492b5e2ba819500361bfc187959d25ba15ac8eb85a92b7a036c0698bc2927319fc23448ff89724d7a32ac68f25c644c432a479986b60d2a00dc1a300362ef43cc801b034623fca648183032a24e45ae852915ae2f2c5af871125622d0c9568bbe96bb56cc47f4ad78a522b5c394934b0b0a2d0c388836f18152d0e294890f10c52b5e56b8cd727de333256bc71110c64ac454ac36f18d124e60d1801b12072ebc1b78c5a91ff006c0d1910d0346006c1b5836f18411e6600d828b844a068c11fcbe706de324200dc01b0e525684145823f0f3223fca64838b2696023c0c1818d0b0a54644818bd916862f245ae85dd094a1c4418390f6920718ec56b90f106de24e247fc28b152922568b884848517006cad08729033a1e6411f8529051623fc48194c9269654640478183031a16145b9937f108a225431887370e2218ec5b04b73922643c44ebc63b17a124b631d8b4a9207240c1b485292a321e8a481c631168e18ec3f78b4a91ff14a41c5839906160da43d1cb7b16e62d442ee8775894a24da185c52916822d2448188ff166a12942ee87112112224c414888922ee1334184830b07ae0f6c3d1428b847e0a2c496836b0ee924b61458799047e006cad087292696546493d858506de53240c68183011e14a44eb84a526fe4d1c42283d9112a) (ReplayFast.packedGroup 6 0x30a4089801b17da4d5c2bd87031a5255ec0c68225047e1c041cd831912022d2c143830b0c5e2d1a18cc01b0e064d5c5f681132af6089411f839b0e0215ec6948ce32a76063400d870302264d5c143830b06d618bc611430b803606342f89513015a43e4a58806103450a2e25284ab1b710a1e1e483d3034508fe9a78760844b063437b84c1005a0f241e881a307364f841af41a38af604aca8b84608257124406f411380364d5c2bd81950b3a0d846fd88192a3a07b41cd802b155e43b406f401b8226006c0d18bbc8037068c089801b17c60dbc646401b844a443c0d1830b060a04ac089801b063208fc14388631206162425285de847f068c0958113050e068c089812b00360c2c18c822526fa16142ba91d70e161cdc37f8575032a15ac448908f0ea60dd41b190f3037e036c43642258346089418586f9060a1bfc0958113156608fc59f857f0516218c18c84c50e162c3c39b84ab11262244421886f1112423c2689084847f044c0d1830b0dfe0894559812b0df22cfc18c8b0f047e218c1828903098a128c2efc70b0e6e250c449889110de222484784d18ca2192c9a4430b8616443c0d1830b044a2484095811309a2149c26244d190c6131438784190b0e12ac4878318898b2a545df430b844a0c2c5a7801b0256044c0d18319050e218c2c4870b0f76240a185c11303460c2c095801b047e0c645878863098a1c2c62d8c690946243a262c70b06de1cdc5d78bbf0946030a185c1a3022604ac11f801b032a15d41b0837506321c2c185836f2a9e2efa185cc5b2b2631a2143c529120508fe6ec85271b6908960898f8a8257068c0898225047d044e0958287022627da095c12b050f08940898944825727e4089c1130dfe04ac2bf828705171484962428782260a1c095828b06161344187819d098a339451083a506de2f3c5fa891d12322d8c2c4873711222264847885d28ba446c2e285c306fa0dfc0798471228d1316089828702560a2c26886f91442443c59f430b85160a1c112909685170a1c112830b193d04ae143828b025614a44d9412b82260c3c1458287003633940ce84c511460dbc5e78bf5123a24645d98b63094a162449b87370bbe178444988911052210c8479177099a4e9c88d83db02561b8a451c113050e0a2c00d84c50dfe15d4ace91d70dfe4b742c281950aea15ac1878ce506de2fd448d87371122423c88d837506c606fc436cba32a351b8e0e88a40898b0a1c145830b83462842143c30b221e1b8c14384c50a520dbc32cc63f156d131600d86e30cb20a1c2ee8113061e1bcc182836f0ef229c42ee870b0c7e24dc31d8ab7094a2eac5e884c517d22e6a32cc30b221e15d4089830b26fa16148eb95a1050e1b8c32c85292b5d205687783b68cb30c3c1b78a71032a15d437f856b082a0c1438887370cb22ee449184c517462e9a371c2870c7e2b3232cc893112221bc84788071a2a446a185c28702260c3c37c83050dfe0c2c5598b3f0cb220541b78e07119e1774371870b0c7618fc4518b6516b2345c2558b5510da105c4229084914724dc2558ab88dc72f1c25586e2902b196408982870bba0c3c1b78b5f0c7e2ac455c8b15156d1de640a8bb88cb3044c37f830b15661be459f8659061e0a1c2ee830529aa18fc3bc863b0afe04f40de818311c51de62bf955515a631c232cc1130dfe0c2c5598287061e1bcc1828225143e55542ee86590c76228c2c08be90ef1228eaaa85dd1146239e2528fbc8ef355544738c5f18da060c25281bd0dd604a47d046598bba315c632863b094631ec3758be9105e57ba185c659050e1774089830f06162d141b788cf10650c2e1858659050e552c3bc8b4086170c2c32c82870bba044c1878b4506de2d7c419430b8cb20a1c089830f033a55e4aa5830a8cb3044c56b84d18dfe06542ba856b027a1342143c287221e0a2a143c28b0afe1774089830f060a1bfc112828715662bb45b38bc517a61c74255886d108a1964a774aed844a044c182830f0bba0a2c14386ff15660dbc5764b3fa99252e49a54aed8afe3044637871d18fa2b4e255886d108a19648bc4ab3832a5324ace44d18afe138c0e0844b2a3d044e55984d1022608946974ac98e5a1c0455dc5ef29812ace268811313ef18fc1b78aba92432d3c4904949832a0d82268c4d1022627e232ac3e709c513460898225190d044e32a84d10a52044c31f836f119e443c55b491f8e5a530a467c527170d1346089865509a20dbc31f8ac089a3044c26886550bba18fc48f88cf06de443c55b84a5126e2ac41c287311761247e2ee863f119e0dbc55c84ab126e56ec558490f81861cda467c63f06d20dbc5594833906612ac49b836916a120ce1b48b70822719540898529044a54248878c2e8187224c4488843211e030c2a74113834619540898a1088331c3c41941138226134432a84190afe04f488781bd0306233c31d863f11c71c2c47188e7923e31b2467c57f027a06f40c181c3221e152446783850d360d34ad98a5b21ca551c6388709068212ac0a28aec919f555431f88cf11c7345c5678c4915a5233e467838b2a69233e48f8c70906720cc868476f84ce21bcaec44198226134432a88cf0e16162431f876f08322b223b7caa30ede2b4220cc5890c761c2c31f8ad111ce238c61589ed08321cdc44988911132210c847885d274e))) (q (ReplayFast.packedGroup 6 0x7b600d93a50bbe0e2c1af83b505de0a0401590ee8227570c6f485dd02260c3c3798305040a07b45f4823f087a0da42ee843d146a0f641b58b41166a129438893ce887b10f41b787a2887b30745fe8c17094a0d3e38893d0847f006c2bd86f30e922fa437f876f105507b66f48113061e0c1410281ed047e0da42ee836b16822cd4252871113e908fe08986f3003615ec34e86ff00361dbc43141ed9bd2044c18786f30dfe081400d857b03da1dbc431869c83db24041b793388227570c089886d040a0d3c0f6823f087a56044f688cf06d22cea467c01b03da56042bd848f14ba1c2c419c737098b19fc2528893018620a42c2917700da4b6a21ec36b047f2dac102836f2a5d07b60ca81ed0879089616483a2822721b4102834f2b8608fc2ef811326ae006c2ee88cf120612944f6836b098a24dc419890704491316262801a9207177400d836b1682244c1128b42919f08fc08988cf12031e8c59b48cf8bbe044c9ab8a0313da006c1b784c5946a4c74262434f840a0d3c32c423f8bbe006c9ab857b279a1cac1cc942d063208fc52d44c597d219fc3768319098908962d08729044921b6102863b21d2309a433c4a50946346a423c867037d0a2e39b870f0e2218ec6684205803615ec10286ff060a1bcc37c830f108e21b45f487492b36228c56e87bb119e425c2ee8f13094a238c14593cf04462fec38b8b6691c70f646a248cf98a2327c6088c7d194e0f642ee84a50e2e4f3a3ddc57b032a15ac79893a50af6065496e859f27da205424a87ba91470e2c1da86d10ec121b61028847087d219e2bd874908b24fd2431c30f0dfe006c2bd819525ba15ac2cf80932b7a036c5d1484780361514550482b861e1bfc00d857b032a4b742b5859f012656f406993ec8edf167496e42958dfe08660ca95d30ad508161028219052a27f2332c38b24a10a5600d8205052a0864268866515c627b45d2836f18a11a7634487488ccb081410c8d5489a3166c9be4295840a086400d8295091e10fe6cc83d78c7a2c2214ac01b0af646f2145c69d22ed0866a33801a840b086410283d7087e1dbc268828b1bca36b470f8df709460f642c884cb104e21042a781830dd50a2e00d857b0bba20ac14589ed07b22f4c6eb829518f90a2e6d38da318a20a2c2c887150cca56ec662482b9bfa27b46d747bba57a175a268c01b043208141eb843f0af60654268476f843208141eb843f1b72372c6cf85dd0dd6060c0ca8dc10516105c8498845108e215440382670d36331c5418c608dd7006c2bd84d19bf60d940de81bf00464e1498a8287076d10feacb843f175a13444f68b7c89a32e941b58d04887f065421ec43f183e006c2bd81951bf6008c0de836521ca00e421e85d70852059c0b9856b0dee0d1a21fc01b0af6167c60043d7803615ec901868907ae10fc0c681950ca110fe9ab83611bf60e24015835310290f5e1eb8183032a10fc87d95b72142134468e836b1781134625285910a9e2114415917707b22c7a21fc3d7032a1bac21f84d113da56c467f44d19a120dac5d4443f87ae060c21f84d113da56c467344d189a22e747c244d18b2212ac268854f109222b4a91836b16ad13462688c18887f10fc4f68d0706d62e9a375cf8d2b82219a14ac4a304460a521ebc01b0af6480c6fd8365194a085c8468974840b086400d857b040a566c18683d7091e174c371c5b70c970634ab743d793fa566c6ce864b07ae2f141b78c6e8ccb2a0c18388450dd6153c417818319390f5e38a83d70d1e2fdc1b78ca28c970c3457141ed8cfe006c0ca81ed005637ea0f6c57b032a07b41b0836521da167c9b44205803608142a4864b031a19462db93308c97006c2bd9203037e11642f8c5450bad17865c383db86de30c21ebc59107ae1d3c0c188a70ede0d921ebc7150b2212ac9bb874e840b006c2bd8d29040a0c34980863d15f90c360ca8361070e0e242f84205803615ec69485e10ca20c7c7c28375072a0e5c2f8864b2b7e17741b58911122a2f545dd8bd10d1e1c542518751114e20a4437888909961334aec836907b60f5c0858205061a1daa328c01b0af634a490191c70c960da400d857b1a5229dc325cc8f1a45178600d857b240617847c28395072e3e342f8d357032a37ec8768b9e8bc3471c7c645df873a06341b0423fa26a08fa268ccfd1a2632ac68490930bba2aa2262c48f01be029c950431987361abc3b0423f82da175a10cc01b26ae15ec10c823f29920e2c1da818d06be0b14140802300560c2e9c281c307160d7c1da82c5076646ec143c1730bad08fe11f8219050e0dbc510830b13da2832185c36916dd0a1e1438b49167a27b45c14287850e0dac67a4287aaee27b41b58ce6847f08640898bad02262edc11f836f179e2d6c5d58bbb17361774183871d09464f4211fc113150108962bd92cf0ebd086600d93570af60c6410c822529920e2c1d983b5031a0d7c1628281005604ac2eb80df014e05cca5842258e3e2dda10cc11300362fb49ab821906322ddc1b7822506d22422112c01b0af634a4381935717da044cabd82250e02063411f839b06de464c143830b06d218bc5bc43198226006c5f69357098a0c6410cd4c907160ed40c6835f0ec243941628665050200ac01c8209043204ac260842f014e08fc3a190bc898b1bb438f872717d232643178ca28633) (q (ReplayFast.packedGroup 6 0x27b667c8369187d02ae1a780ab014a02c433e8705051628ec04686010c121bf42f485eb053a0a7c1b2819113d92b564fb817900e600ea484c67d0e0a0a2c00d85e70c0e016c117890921a92b4e06885b695a3056c48d9305159f0b4c1254ac18366060255cc2d70d8127b601d849901b627b255bd47b007505560aa8126956719f4974418f831e159a554c67d0e0a452c5544ab18d4a4bca557ccb3196e14a46604aa98cfa1c141458aa900364c4c02e89f4955b0f1c1aa830f122a0f2419b81789553017405883f70cfa1c1414580a50bd2180c14f8aa189321b7a54ac72f15030c443804a4186d2290253bcae914e30da45664a5d808201f2520cc6322ee31fa129c2531e7e409c8114a35921e1b6a510c4fb0a02431250fc7312b0d28465c58529170927d62f38671230a180a188c31113e9283602e91a29407078c0bf49fd8e62056c4fcd0c30a3527de0a98178921f034c360425384a6243a4fac313007527b636086dc93af275c81d82651ea1275e12d825d1ebd270e16a824a937b1c2ca554911ab2a24424d9c3f704bf17a4301425384be094c7a349b1938626f42c389b692e7269c29189b6928b1cc425d83130e0104e62bf84b5007604e426f494399f624be1b48c40925b2b841b48af2924736746968d569243244c1b492b4923b055c0bc491b8e62447a48ccf63234e3e9248ad3070a8d244e67c8ce90a5233ba488cdb30b2236f2487d037204e3d62484c1b70e91241e3f688a8920715ec90149018232046c38048e78cf6480a467c69d206e09747ac48a38b0249fa444c7252bc521b61b4897290c708ec86e48478a8e05e2415cb210476380a3d1c70505151bae05281be8dc712fc2b3469d84b609947a3464b8faa1efa2e7c7590e0112460c681b701be0b2c155434f8cf610fc1a787050cf6426a21fc705285d10f61c39234869f09e42f3867b0ce22ab4213428b8af61d2211fc0a505e20aaa0f6c4bd085102b608980ad003615ec29085d7091e08620d1c2c505f902b600d857b022614840f680ad0bae123c93e843e815b006c2bd85210ba2192c2eb8491034616dc0ca823f037e1bcc05684592805068e00d857b0ba2192c14593a507160ed4a2281a3132e1be48c6834e83db044c290801b0af6173c0f6843d098907b6acd81130a424fdc0898521003615ec0f685cf891e175a0f6c1ed0b9e24b431d91928b9f173c0f6465186de30f22e7c63b06de54ea0f6c1ed2b350a56222874883db07b408985212776006c14a93310c96194214ac01b0af6480c14a91c683db566c45c811282831cb431241138282006c2bd81130e0e1d242e7868903da211c2eb849527da065488786e28b9f211c145c01b0af61c1c3a485d70ba2114c32584dd0dfe12c4257882b0716173a0a0c113003615ec0a086ff10c64b120a0c69d10c6044c383828b17d21e8c37581410dc51bae43181130516443c3838be90dd51a76431801b02261a7414541418e0e006c5f4857b278212bc39881412b8e1372145c28b10da18ecae8486d9a560a2a431c113108f150400d44c58c762e4a1b5c36f12150a2e089801b0af60a2c262836a8cb306542b5436b82261c1c32c801b17d20dac9e081410af60a2c25784dd2b361c8cae3436b86d60a2c32c81130e0e2fa43d186e290670a448d346e3803615ec37185d08cb31964acd47a3803612c40ca8dfb00721e8a415c5b7265d1bae00d857b027a47a427281c326a6420c9c946598226006c2bd86590dfe576a32cc28b27ee006c2bd92030d120a2c08986eb0cb24b82375c01b022615ec901828b0d121c1c1b586eb265e1eee0ca818d0b6d1e8e2bd8d268ef3034c06883a28dd7006c2bd8c1f2ade211a1b5c11305160dac00d869d8af61c1c3a4869d0dd61bdc96246eb803615ec3b086cf0bad1a7634e835923d11a761ce839b003615ec383874926ae1a742eb945922691a7600d857b1a650dae145801b0af6044c38387490d120dac2e786ff09ba196622985d68b9f006c2bd93570bbe0d7c2e7827b05a21d8437b84dd165e0f9caa145cf8dd60d3a1b5c01b0af6044c38387490d120a2c1b584c58dfe4b121b5c39d0736006c2bd9357069e17443ad8739132d0d3e2bd812b0bad0c3624a937886171774329428b8036044c29f959a843318fc31d8b06840b105c6d141138226081431f8a1106de2b020d1c01b07160ed4a648195031a4e942bd835f058a0a04011802b00720c2c9d2842f07f6068a0f6c01b0af607b437986f911461d22089c5dd0036044c102857b098a1bfc18286f30df20c3c3a4821917d2228c3dd828b061a1de438588e717110c365f4882b06de12942ee85cf094a1774609834f18a50a2e3d186588433006c2bd8113098a1bcc3a4830f060a1bfc2ee82050d120864145830d06d61de44eb870b11cd0dae1b5836f094a177462085cf8e163ef2145c5dd0cca0a2c449863b136222242e78dbf095636da2e7c4a509463752262c5dd0226081411f869d03da56ec2e787790cb22e2453884a513da177400d857b126e2cec24784c52111173e11f87a31056173c31f836f13da2b3c385801b0af6123c41945cf83da173a415c63f06de2b523d1c63f06de2b42375c02b05011a76089823f0bba0814add830d087a275c252892d126e2d4a21ec36f1a550dae1b79558861b24bc1b7863b18bd08fe0ca830d0dd5) (ReplayFast.packedGroup 6 0x2dde17882eb01bd2ade2b78ab696e34a0c3b24b6f8cfa2db65da87ee9683151439e4b2f80c20fda58fc5a50ba52b562a094da87230e4c1c880de956f16742e945c583de1712558cf8f0dad2ab614b8362950316248894a7f814a556a520c0d30d7928d606e86bc945f0234049846693f3023c049856a82bb05744fc49fd8622287a4f4c3310e01274e0a983469367023c04880d501ae48ecaaf492381ee02da48cc5e907d618023ccc9b30c11124637e86f506890dee29d945e84bf1ed43be42058e5e18a20e0c72f096a2a020aac5eb0456180a032d2d100c902ae08d81c080cb055496680650bca19f49888ab1147629fca30822d07ee0f0c97f822b040a02ac382857b005a00cc519835504be0aac55086df04e203fc3bc82490c521be439683610a8e06d40c0425f85ea0a5c44186290c4e1be424894d080cb019410289ec80cb01940aac5812599019603292cc813f199c36b406580ca15ec2ba8a7f050602ac0ce834f04be10ac0aa85470b5e0b947d2907320d241d40258437013e0ef423a8a2f0f0e1cdc4058893083a106c421854b2026073493b87991b49055653f825f06f608b411594510af615d437e85e902aa2d6c55b442d80760644a99437b84be326a0aac6fd0df6064409a815484bf29fc1a780650af60a0c055867d033a0dec2f4825f0a8e0b947d28603168242cc4468f6284bf0f5453f834f00ca08142bd8575050602ac33e825f16820bb4859939510ce2cec4a189e90e6e224484788931052067421695a3163e45dc34586d716860e8c48c83790e9a33646f68cda885b568c8bb8cec84bf19f412f837b87aa0194102857b0aea29fc14180ab0cfa06741fb822d00ae0ab49cd89d3124633ec1bd854710ce27a4216873693a708142bd89210cfa29fc05583f7045a0ab49cd80570aea0f5403282050af60a0c0ce9119112620a41bd854710ce568c8bb8ced163e1a2c59749199f4640f47b0825d234d219e187891a86f73d8c816891904aa411a032c37b0cfa4ba403247998b1216346ac40658f3229fc1a7820506aa0dec2bd80ab0cfa0194116822b10ce151c5a0830f16b6534485981b515a9219e53f822b045a08141aa830f16b619f438292ff02b61cc4187857b0aea1c044fe8ab702e606440934065a84e01923ccca7f040a0d541bd80ab0cfa25943cc92e910cd244639892e690cf0c3c5ad89d300c91e660c88771826a06ea032c30f16b60ab4303827527361bec37a80650076064409a91c080cb0c3c09d806502d21e640dd442d912620a4520437b90ce081453f867d0e0a0d3c216837b125d10b61aa830f0af615d401283c307921cc419885af06c206d4556912301060bd451a437b94fe0d3c43383d5040a0d542bd8575015619f41fb842d045a04ec02b82ad27362dbc20982e50b5e151c88c889310520dec1b48c5922ee31ca1bdd11911322174448908f06d2551c4de911b1876170c83f8f6f210237b4161837b0ee1219e102857b122633ec88c8891211e08142bd89130aea33ec1ea835514fe1c14187834f16da2dc41e4873110ce34444888ded1a252dc653f82050aea0d54055867d07ee08b409d82ad27362dbc43395a296df0c3ca44835b03752db644988290996343468580c38b12030a5b5c97b0a52261a5b4c63919e52d9e674852519d52d962cd932a96c7020c0bc491f895e247a5b0c67d0f452d7e352866c96bb1cb4ac34b5b811e02441b24b3581262cd25acc1e506c12d461888b5096af033406b82f89417282c2144b558e0a48fa371c627028247920c9c1930dc52d4625b93f8969f0504aab4b49a3b215a25a2c2c5059619b253fca7f25992d0e068849896832a8448786d8967b243c55049f58bce180c59b89f49677568c2948d770c722bfa58fd1192b46224c4488829211e45dcac18cb495db03748a14add921e490253fc5750b0215ec00d952115da46142f3867d166d29ae33e8602840b19f4382828b0cfa1c148a582049213012c90642058cfa1c14102874884171bf41058a7e8fcb00d495442058b0215d458f821b015619f43828b3b275e0d3c11682f30456513415583b504ce0dd48a8838506ae0d6c0dd816f025204d40b28173040a0b9449192b5121233044cb8717060e00ec18e85e909721f94380908f0e5a29ac88949098e162abc183831d167a1f92102c0ab0cfa0bcc1558357070a2c7c115822d069e4ebc2c0857504361c141028d9d15421b64067890f007628ec1ea83c90e121cdc62088930fce20a418e830715b90816055867d05e60aac1ab83750aea0d3c2c08b1f085608ac11693af0e0a2d044cb803b0bd24bfc36f86010db21c0423f83c304861c2428b82051c1236a45908deb082e2d0a102cb0912122d0c456820510ba415a12cc25920c508166eb82051bc92d0e8298f6d04b241825a0c67d167f1c2c88c8891167b423c64a87509677006c2f385810aea2c7c33e8aed230a2cde0318600966b0f1401d4b2f8cfa1b5c24c81010db12c7e33e80ab15c64aec00d4b1585861d342e285c3039603cc0f887c30f7e1f143d58b1500d6052c0078790962b3fbc8d58f2e961f041c0a54aed8bce19f433880bb084d2b8e17982ae95bb337c8bb8cc894d7558453585890ea21a646f84a6b9b8a36a47018deb082e29aa56bc64f04d52aa61e8842692131d4c8b48e6f1bad02ae55480ab1211)))) (q (q (ReplayFast.packedGroup 6 0x1cc15a43518bda2eba06dc0db132d0ad6187834681b7261c315943c805b00b4039807102f100b6016894d09f200b44db8129000a261c0398071005200744b989a702864cec417889902fe26dc06c85b501b651d44e8943d26420d4437083a325ba09660ca89be805b04a406c85b5130e01d40398029003a00ac1b58143033a00b42c69443287a270482a8ff1204203ac12c861505820ad43e59063206608bc141829f111a3eaa12cc58d09ea4cd44d2402d805200741b58143033a261c09480d90b6a0014498899d070209641e0873900590f06294870b0e6e224c1e08829142509664c380d90b6a01cc038943d1f9a26d41b4896b04b225641a6817e8703261c06c85b500ee01cc03886e1135650f42528fcd136a41fc26683690e164454413882908e6423c42c8753162a51721b5c36b070224c220cc9cb20910dae20c86e101b216d42778709287a0daa384c4ef06e21c544c3852700ea41540398ff100ee41fc2788ac701b200a409e819b2002073c087914f0f521ed40c244ef8e2a50f44c38075128e24d429384ab20aa2b1c49284ef027a22f2277c98701b200a40ce819b15461d6a20cc98701b216d403b807500e612c4399943d0e121c5427789470a4e41fc82a8ff109e22b1c492812f117a10643adcd35124d13bea1e84b1000a261c2778371025e2362277c71500ee01d4039852720fe41547f884f1158e0dc403a84b100e604bc460830f09de0d2a384c4b10e111cce25880d90b6a261c2c68709878224c2349c6f90dee065495992dc8cbf15d40ca92bc89ef41b43089046800b509c00244ad820e12b427b4005800a2592067c4150cd5001600280ce84b301c47b7807520aa185483a84f520f20eb412c88fc800b24a40028693130e149c37b8521134251cc097c57f2589033e067812f133513e609e84f8825f0014067812f0d261cd420c8733137a01d403b868b0c4d185603a807320aa0c847f8458f8cce10a2277c37509e910661c2829b80ea01ccaa240cf800a1bb437c80d9019e16c414d90d10aae1d2214dc0cf0eb60ed414d867b0cea528214dc6f901b600ac1af828105360ed2192c07700e23da430b8f70819f1c9c0978693000a1c2437686f9130e036401494ad071622cc0c18765019e066c19284ef0afe26844cf8419133913be06d87490cbe1aec193d46f00350c9629487371126210c9bf8982819f52b40978929130e1a4c00287090dee163c96e85710ae6156c4d0873711262264414885d0b86232ca39801d019e02d499d90d9025a232421c84331f5104be49489870d26001419284ef064e1c9c2c38585025e26e439386f725ba0dc4469412f8e121cac2938737112613cc2c381d70b0a04bc4c1858f0ae223c22c7c6ed0dee2efa097c8290a4e4cec096812f0dee256c96e88c0825f0e9437b807700ea162c2c7823b025e413a2c7c4c3116e4b7447a458b82525232193c727064d13be002858b0dc2161427789288b17261c002858d0dc2161449486f70b1513e61b888dc864b16144948987000a1bdc19286e109f216342c5c37125ba237227cc00512520c94370858509df1bdc1e0d2dd28e50e0609e9472864b1a4c0028727064a0c9e4d7863911e50c9639587270e96161449489870d261c24293858f0b0e162c277895d13720c1ca3a832511221fac193838109462f044d14381874a0b0441884f90fc20f0420288050fe60e02277c9870b0e1a4c293858512521c24277873711221fac41884f912ae0c1c1938615126d255e395895b0e561bdc96e8371118113be4c385870e561c9c2c2807700ea01cc25184ef1fca2f0c5e08956978701dc03980751fca1cac4ad823b11e92f0637686f70ae22efe2b287491e6227aa5dec68b13792b1e27a8321158e51d24e5c07306423fb2097c07700e201d47a581731f92401c096812f137703ac0f889b1a2ca01f2370c987136216342c489aa8d2700144c38997287a1c7c315c97f0b1a266a1b5c13d0c5500b64e8858d13690016370872d131e001449486f7005a0dac29b84dc86d715fc80c402d819e1a4c24c836b005a18d44c9402d805a00741fc8685257d1a4e1f686311315001639480d90d264dd42d985850e5a1be44c3807300e200a400e86e1000a272c4d1852909ea0dd40bc89490285001639884e7074a01cc0388029003a05e40a1819d11e214a4a25800491e318e4478485b8a52216a370c723132d001603a807300e23f9c7a7900b01d607240f887c30efe1eac03e800502951a4e391899712521cc44a987090a421cdc44987230e521cb4183898f0d2640643708983132625ec03284a52bd2262a370c50126f91a4e3848521130e1cdc448908f112621bc280836f06e21ca439680db0d861afc37a86f913362314485869326fa1b845d7858913752eee394807700e612dc2d3851e977313cc8244bb78d4e4bca5d9c68105e61b625d8cbaf04f22baa5d7c67b25812eb63bf807c9383139c4d089a50a4627025d5c62113852ea60239492974f11b48d54b5f8cea2d7a451c0b1114519662ba865891ab1a1c46a4ba583ca478a5d1c0e728f92e7e072929696cb15bc5b241938aea064a0aac68502a92e762b8932496831c941a88b4087070b0c1c14b9b80d6518a231c72125f51186231874708c12e060e48b0e96fb46ac863887d002e00149444b7b80aa445a5bcc28b0035) (q (ReplayFast.packedGroup 6 0x6642134c818122024c90b48d18d0a0fcc4684c7d84f252cc63dc2ad01f202d263cc705263531de1ae870098eb169c8f84c698e0a31a2639c745237931c614c915a98cf041c0eb814a98ab1c0c3838c6718a909060ff825504812c4e6e38221162531be22592a298cf54c46334c6d876a0d6c1554c6ba27a2c5a634c29f04613196075807c98b31ffc41b4b118e0a1c1c6e18b1104423162631c1951545317e8d9875a98bb111c07d849a98b71e24a4547f78ffe1fda54cc45525452a2e382870315162a6262bc0e90eb610d494e4c5181de455a627c431239931363a285a30ba104b638187071aaa30fc0968a5498971d140f285d098931c143818707188f35d4aa08d4c8ee70c1c1bc877295171c143838a690a522a2a621c6f316b5309e37686f100e601dc28d415982b22bec3818d65184b1c1431f8d5c82b314846128c27188614a40ac8c2518572b3409689d882b304a437686f11856146c039874522f61c1458082190c6205645814c2b8e8a2bfc2e881c30a2230aa621cc270e062c22613c521184e3094319863f0c7a04a43818997187e26646c78d99025a29540acc7450e061d0c0e18caf030205e40ad815906aa310c87786de98871d0c07d90ef01be30a635686d8984f1c143818d870a42309409487450e0a1c1c29486390c82309c6148511299e070c615ccaf02f130a629087450e0a17446ba4c278a4204a43a287050dde1bb438386f10a36145403981e31aea3604a678d8502b6188c31481c30d5a26e407d85d6984b1c143838c251a9a1c0c383863f1aa930963838af889e301342784be38cea1a9c5f186d6984719f44f98be397c61b62498c93129ee1b62610c35d21d64d3a60fc1172a493076383914a983713fc8f24c1985a6502260bc3d10aba10ba609c9010075302e1c583b09813008c9024c078d0a0aba602c6850c05118e87e84631535300e2be83ed09b927f64fe803a98031ca42d6876296b3077c5ac4bfd8e4e1ac43124bfb896e2aa25fcc5bf03ed2fde03480ed0566032a5fac207253d2fce257873117df056c28d4bed8e0e3c525f1ca9b246643f25eec58928b92f6608381c926992f562b7857b03352f4e1de841d282a0f82491c05112452f4602d9314979f12bc9724bcda78215dc2998bcb80c213725e1c4ab27792986530836496bf19ec13c836306be1bf409195250ce1284e2f68b5e937f2f0c4df8a129793045c08d8566978f15fc2714bc58d4a4a425e1c1ab14252f060d5819f1f052efe8328611207900463088010977b038c03d4b31839603cc3cd4b2b87221d8a594c57d09c92c965928e9b03563912592c1a5033e391a562cac51ee92c8e35e92130d7d2c56860802501052b1e7be8fb503423f02562cfb103423eea509cf97033e3e1a4dfc1a51fed088e4e889bf164e2cc43178b2a843f2c9c57082231589087610e821f192127464e88a13164a18d45914a138c6218ec59449d18c7218fc3208e0e939701548c449bf937e384c31b8e10937f18cc31e8e1893734f5406f49b784ca020219ac04300f9093e16b86bc8423093c1258335042126d601983f8935f00fc04b49ab821e052a4d3c57724c52696087818693471584a0749a189da14aa4cfc3bf08e610124cec03f00f9262e4d881f892e7034424d496b824205824aec02112b923d6031803b07d623d24b2c5fd11e9258633f867926b5257601b83f892b71ff43c7495980aa08d411789578d0a18024a8ca571496162452442cd81e64822107c20f059a09224a6c3cb082508e60808082802300442028013003208e21e0c6770781251e21192a6926b15bc2ce856692630b5412749278ae2537a492c15b02fd08de03191c5046d23f6235848691eb018c11b48f3a5aa091411745ef8bde102c3144753a7421d4a478c57524052376394875f0b4e109a46cc595030e1ed442648d38cf2480a465c5ed0c4923260318b348d1b2c0c582868d160d23060399533023a00ea45ec54b1ff91dce38b8773222522de1b086f306c6024484d86790d0e43ca3b5c3bd009e1daa436c1b303352166034915290630104084819f01d6061c12f807c8fe7075c2758b0e8fd711e4915479f88da13b4915475b88e60efc20147338212071c0c34709886e4932370c5bd039a549a315c11d2a49185622394e3016a009402d94b3085113e6020879e89e30eec26483de89df03fc2e58498883303ec22380b5004a109a1e0c5e70cd90e061a69420864b1a9c36c42b58d4e19b206dc571298900b649483c1000a00b406d897f056a261c19284190a4216344de868b07010c961e08005005a036c4bf82b50a4203642da898702e613bc2c68bbd064913be15a841992c20d34436432580ea01cc038858d137a0c947f4900d1ea210647e5432580ee01cc30b8325203e3fbc7ea841981d6221c02094e68783001401680db12fe14844c394751122423c38780d90b6a01dc0398307133616348b489bd0d160e041e083210c2e3fba1e0c07700ea01cc8288fe90c2613c43f0438180ee01d4476898f0c5a17941b5c63f13150ad6290898728ea224484780d90b6a0ad41b5899a856b148415a898701b216d403a838125d625821c0d4751122423c03b807500e616348b489bd20de41241ba868b0c220d04313895c856b03642da82b512a2261ca3a8891211e21b41b5c0750b1a10648b442b580ea) (ReplayFast.packedGroup 6 0x2c4e0ac8b118e061c1c5898b110a46149c6304b1196261c0c6438b1096271c143818b1316221494700822116412c4e38287030e0e148c2938b12984b0bd4010808319452c5e3818b17184a3772652cca50c1e18447824ca59dbe183476d4ca385e61c14a7a8e2b004200dc38383fb1c6a17e4ae54c9f86d230da64ec021006e0fea64cc70306aa38c2643c525190d30ae8b8848697e310d40d58eb897c730ac57c4aa78e0a1c1c1568b49154d2f869cd939505592f5e22389cc969300e401293b0958f03bc19a91571d952a3e3ef8b9b1507005c2014a45948a097412b8f3e948b408c1318f4692e30d940ee835e8b8b171478e825b1e31171612e82651f350d9e01886750e060d9c3a490ad0b8a25c439c4a29a0063cd24e7c20b0461115e07d84570931272612b825d1e8525c6477853d12df15cc5a185b4921b16cc4b880de8e1b3ca4486825b1e4d171639186f7217e16d45a181df128d0d9e38186750e920d9c39c87230df200c42e2856f0bb72d642db45c586ce1ce439186f90062132e5ac85b486cf19d41b385c724050d9e33a8367248e1b5c352868b0b0a00c429e85b50b5e07948708bed0a4200c433a89c91112176c389874f114e20a42658d4b1ab625bc86c44cb8e261d3c4538829099656646758ce719e22a3c67444cb8e261d3c456885d114e171426545db9a9e1c3469f83d91b01132e389874f1152132c4788a4c8997176c4e784cb11e22912265c4a30995273e4788a46899720a426583d91a7232c45418c2c939336446c48633161526466798369187125be5eb8d7491c34ccc8bb43678cea1b5c7c886df006223bc2a285430a7a16d406881e511c20d9c2b9959907ea53aca1992168e1b35dc6af8d911a9e128c38684ca92db043c8dc493f81fa245e02b808291df151429e85ae91c3108c6d088bba6220fd22ccc4490aaa503a1b3c675240500c633a94450eee1a9c5f18a9b0dae16142e5943c804f23bc470802700621664019801f12de0d9c4d9459981ae03541308def07460d9c1b4893e86cf0a1448b403191de4ebc470867d003e00c42cc8b5a804f238464088ef004e4ebc45d4027804e18e41b342858bca1aac39382850c45245e355899091d312bc49d48e1804e245c31f896d11c20dbc474496d91de24f634093c4922f24f4477896d275e0dbc48b48bb91764e9400d49058d7a535a477c027132a190447748bb920a0dc445d4905920a22fa4e3c09301224842474c02711d224f2482c373120923a631f88e8938b3e6456348bb86de22ea4b6c93d06d225b24dcc6bb0ebd264638280cd147619f436b86d90932114491f4027804e26624b8c0d50126023c5a44027804e00cc8618033004e43044a5c7212201243612e82651f8923e6046802f003e023c0df8142850b00cc355915d2181062e37c86fd0c45009e0c582851112009a47bcf731f5d23ae7c98ff3034a3ee246dd26b0dbd009e46d802706cf23ac1b488e8804f23dca22825d06ce009c06a80cd01ae26e4046808f02e606ec47c88c691ef035406b88db074637ba1b3c0d501ae236c048808f287e0e8c1b3873a91b702440478bf106c90a1606b80d5004e0334048808f11f6243446d88f7274a006c1308365275e26e446f828491b7236c1b8894a921b024464089c50c6618f44e48a13139d062e130818a91f34ecc562819f10f306947ca418b91f2062a2ccc22f0dfa180a0c5c18b10f20244047890d1bde0e2c1b283ad0b321be439d89c8921b21e447b8ca3011a023c39c873b02e606ec78888c691ef252c1b48970850b4f744e7418b90f2062c4c8801f006208bc486808d012223dc4e38f17050a3c724e3c289051a3cf22ccc0d703163204360803104a232643088598932302340488685055523e606b80d5004e0334048808f13720d9446fc6f929d90d9e37c83668317062c43cc0cd003e020a3e6d44502ea50fa351c091011e0e645f0418b83160986048808f2471062e3e6826101ae0354651818b0b3218444e48def14520e8a2ccc0d70122023c2cc86c1193a327a2ccc0d7006209440498f4d011e024446f8f530c1a271c64e86728317035c0188251012602443a5818b0b323d147a688df1ea611cc1df860d057e1a8c43c88030809062e0c585998c2226420c5c0d7006209440478f330b323cb40c581091e4e05947a3418b805e035406b803104a21664796816109ce023c79980931e9a37bc3ae8f510a96074c0c5459981ae00c4128874b0b3223e47a8418b81263d341df8473011e3ccc0c58ca50f6d16660478f33039e024c7a683bf08e613cc2a58599109e3296401840299471be45ad4c9f81ae024c0488fb291bf3d143278f528f9b024404788df0f99327637e8364992b06840f94c9389b20fea47bcf1b1e760a447aa426191ee09844cc48f98eba37ba3e6c0d700622d6c37e830f20b9098604680d7019a007c04880310f9a512411a8f4104c248dc1534261811a3c7c0488f57051a2d5c47082611eb91f3630580d7006209247a5801f192602447ab825711f21f348ac48f981223d5c04694711e3d23de47c88f70c6623ba47bc0d7003e00c464a88f699333dac3078f4a91f323e406b801f006232561258f4b04ae324e11a8f4099231a0c7db4c8f8d02480a329c4ab082e2a0c4388652991b1a1c84d4c8580760664a994c83806e09e418b921706ca))) (q (ReplayFast.packedGroup 6 0x2a9e0ce8431010a06ac5f88b251d6e54941ad83c51d7e3ad4214846f03b2199c3c882c31d81277e3408eeb1dde027e1e2809f08510076340802b04360ab4014870705da0bcc1418b4916da050c00e802500c2277c071917d111a26743bd8aa706b62f8c0d08aef1d6d2f8e5778ea6954f10c4071808500d22f8c77c8ebb154e072c0d084291d52199ca928f0d1e160b0c23e879097c7038c03486d317c62bbe38282630bf22bbc612c36915b12f8e0428ef71e063adc0e582c303421e44753847d23963c024efc7051caa098c2fc8aef06da277a5b6c0430e8a1c0c0ce81bf111a391c075807d0ef61e043d387c506b6394c0e581f31ca216e41aa817302ca0c7c72e8e431622053a5a4c6810056086c156806900520a0c5a48e7b1c821b4c071888d133a3a043bd8e67033a02140d08e6506b639cc0e582c30f224aac23e8e792a4a39fa5a4c745025b070c09643fd80c60ff2563c0e322f92a9e77e84371e0d21de3118c4e82bf01640a1412d8e0a1c1c09694cf0c7e2f8a0a8c05d0e0a1c1c98b403d886608f4327881d101a1072015c2ed05e600ac07580e31d5645bc723402b82a200f4382870705da0bcc141802b1da23bf48b7829700c6396c5a4945322f900ae0a8803d00521c1c141815f10ee00ac75b8e55111a06740d594dd1ce900ae14b8b490e8a1c1438386810506018c1fe843108ca00ac8be8e4680571c140318235040e07f40158707052e2d241fe843100520a0c3618ac729ba45f47268e4b1c820aec020807d0ef61e143ea882504d6121c553864901923914217854910612b1e3a28283033a06fc4468e4b154e207c3bf825d01012a9e361888f1cbe077c1c148778e0e3aac7658e49111a06740d58e69091b01840a1415f82a21c14383829f1d96017498b8151053e3b2c02e8eab00521c1438382ed0d863b3c0af807d008239a40a180b107e9057e235877b0f0a1ffc412888f2a52121c76a8ed3086254342468ecd233e182c308824b1d85054601e82ed05e60a0c36183d5008a057c0a8829f1da201f43bf8785103e21dc11e8ece90ef0a7c03e877b0f663b4414c80290e0e0bb43618809104a223c76a8877154e516c05781432a4a39a48f08e9c90ef15242b088771d392a9e21390cf085600e41dc8ecd1426092c23684050c223b0a43bc1c70e0e01f4418877b0f0239a43d987c500b2050c0ce82cd030e3b4c08781671d09054614182f305da00f40af804507aa00a43a287070d021b0c23481511cb6392414b8b4900fa1e14412888f1cbe08f472c84270a92158472281bf038e20c4a6e8e40847b10cc47e415180520a0c022823d02a23b4211ec0450e0e01f4446877d033a06ac3c494dd24da39ea0afc0451d563aec8b78e4702a30544936403d8dde0bb4179868105061b4c11e803d1d563adc760916f052e391c5a48eaf0cda01140af843110ed057e2148eb9086e193c6a0403d847a1b4c37786ed05da0bcc34086c3154e182c312862300ea0e0c06a8b6d0e8a1c14379803d2182479401c802522da08d476b8ecb1d9e2b1c14c8e4908ce2d641cb84371daa3b243a68d46807b071414184e7184a45bc1038883252a0c7c0af803d00be01f43bd87a7029e3a3c8ab877b0efa1e9c3c4814f190f398c5cf8e42984b139c0e28ecb158e083c18f815f1d0a053c89f9156958f3b5c38286ef0e0e0ab4762866d057e2f5c76783bd0c9e360c6a883d9280d2a9e36987050e060bb4553939504963b5c01c90c31d9a18346124aa78da62a9c563802b003a4a52627c7050e063294612cd8f160618fc6c04ac78da62a9c14b86f312e20e0a553ced71d86183c12e8b02847b1c14383823d07e912363828707004647121c1c70505ea1a048d691af011a4eb211ec681050610c422a8aa7052e45f47244151975a1e2a014c7050e060bd417986c300420414a7a8c2502a2045408b802906aa05cc09a831f047a3b4c7428e9d1d56073c8a780eb0f62431c412878107063b444ce93971c923b2c22a80b4870703ac38287070b822b1c627848c847b00dc01087050e0e0fec612804305e61c0c0148355063e054408b81150e0a53d411e8c8704c60e0a11ec0eb0479321e61287052731245657c852915fd0e0e753915f1d1d08f63828eab27323ada014c029005e46b40a881151d16045c751870529ea3b1c61280350e8a1bc4176823d03ca3bd42b38eb301d62454775833507061dec0ff87a71db2453c18f916c922b00dc0109468870730940a881150e0a53d476381171d463acc0758e8b039e021c0218069020a00dc19a877b0f021e9c3b483832932052c1de81a11dda139c7778e510826433414c8a128707073c86387b90f8a052c92d8186847b3a2c37686f3068a3ba41248ed904aa07fc11e4151984a01e438294f5020a1c0c1798cab038a05440bb8355063e0e0c7348e851d5601040a4840f81d6539a1c1c2ed006a32ac37986f102a2049c0ee86ed05e61c0c612807902ee0d541a5824b0c160c7c0ef81050086245436983830ef64e021c1c1c5081e1e9c42f81491d323a341c18e96922b00d465586f30de2054409381dd0dda0bcc3818c2500f205dc1aa834b03be321c3a287070d02174c48a8bab97561b5a655c029005e46b2653c149218e1e049c04ca38e0654b2643cc2500f200a401782f505da037c0a8817898c303bc245918f00f9) (q (ReplayFast.packedGroup 6 0xd1400882f3003a07fc64c8075040507fe00881ff0d02089c1078caf0559089e008802902ea053c03a86ed0de60d14101c397070507fe02a802a829f00a400e816b04ad00a600882f50052053c0ff809f02f507fe0ff822700ea0bcc1018ca2844f1c0c38395ab155d053e120817e8053004400e80290e8a1c1437687030e0e1bc4179868106aa0ccc196814f1c4a38ec0bc8e3311f22fd4715822717c2091411c85d71c722eac58885c10a3631ac62a42278e0e0a0c14c815f1c5e06cc10082271c4d08e600e86d31c761bbc37682ed05e61a045f08623110a08e43a286f30e061c1c1728b590ba108e63818707189a0e9c489414f85e61c0c1aa80110dde1bb4176868102de0aec73e814f0da6448c73a8027195e2f843118245110a08e44ac8c4d1cd217e4624414f82de0044179870306aa0ccc15d8e63039239f403a86ed0de239ec18d84e70a32053c3d583830f86077c1668e65034232bc72042bb82de1c0c179801106aa0cb41998283065e3a5415d8efb110e0a6414f87a91dce3b4c3eb8269840209a2197c6ef0dda1a040ac84e706361b4c11c8623195e2f8211cd0c1004a08e218dc7450e061c1c2eb82e480571c148e14011803a0a0c0088e2d1db205bc0b48e6b1d0e4a6c6578e4a80230044015824084af05b4718424180e60bcc00e8c990407055c1c1402b8022058c0b48e7100220bcc0b1816b03fe05a4176802b1de507fe03987450ba2078c1c1402b8e8a0a0c5898ec722de0a5c0e18e511dc206ac5cf8a8b0f161f3c8968633040500461418011048200ac0ff81751d164a6c0b881751ce107fe0ba8e50805709040ff801100520bcc14186c3063600ac1978257081e395c748929b1ced103e0798229103e20743d58789190e0d260e484ed029d0cbe383816f00a6050c0ce8e511d163bb477881c90b82432c93b431b8dda1bcc65182bb02de0d1a015c6d303fe00aa120c1ff0022007437686f305e60a0c3618c991c4a38dc71083470392039494d8e2302e638ec276814f0f62202441282291c721b4c9c38e3e845311b4a6341ff802200743a286ed0de61c0c38382f505da0bcc340828300ee07fc1aa834b04823894710929b1c4623e40b98e3b0636175c71c85c11c761bc436b92311c3a08a471e431b9c7601dc37786ed0de21b4c44292330c4a38fc6258e1d1c7a183c27585bd1bb5090637986ed05e61c0c00881ff06aa0d2c37782f502de05d412086d30c4a020c01290c284830a0c15d874503861c0c38385d704ae17041208e431cc606ac0ac8a670a4a2a42120c5c101e61d142eb80770de20bd434082830dae009c1c1923103ba387412042bb9cba3a5494d8e7c84af396c73d929b1d250906120810725362c948ba8e5e848339fc114c4eb162d07fe00e86ed0de60bd41798283068e32647288e8b253639c404fc0530105004600e86ed0de60bcc008809f068e05466578c98813f1bcc376870305e60d541a5801d053e027c03b8299070607746578e251c5e389c12b834880230a7c14c801d0056004412b809f995e38aa008c6d3195e38947178e391c6e072415d80f308da0042015c6ed0dde21da00ec31b01d60544179870306aa027c197832d063e007414c802b008600a414183350ef61df43d3914d0f92103c3e58241018e095430581ff225a08a47448611029e17e477284e723ee3b8a207c7071d0e221c8a78e6b1d3e06cc0af431b82a20bcc3818355013e0cb418f801d053200ac0218eaf1d5a0954896914d0ef601fa04fc2f30e0605441aa831f0056010c04f816d02e60c6c75a8e671d0607540838ca686370c6c0a8809f02da103c74680eb0fb1103e075802b063608040a8809f02e60a0c2078e73057a468419a440f81d600ac179870302a20d5418f804329ce221a18dc2f30e0605441aa809f02da05cc18f801d053200ac0218e891cda3abc2078886813f0bcc381815106aa0c7c00e82990056010c03c80290e0e0c6c47e817902be06cc48e8263013d247600e80790e060bcc0a8802b05320d5418d88fd02f21c1c014815f03660c7c141820113be03ac48e49df9d6a3a0c1138e9a923b007403c870305e60544015829906aa0c6c47e81790e0e00a40af81b3063e010c3ec8e8d1d4a098c8af4227844e453a3ecc02b0402010c1418269175a1f6247ec31f02ca0ccc7338e6d1ce639ac07582bd0f950c6e179870302a20d5403c812902f224740398382844f1ea43eb826882a300ac1318eb301d600ac00e82991dc2080402182f5050601ec3be87850f922094114822702a2277c0ce831b03663a8c0e3836923010c6e18d8e7082a31b0c21885f91dd6054422a8eef11fa3bc24efd2a30bf23baa04fcea11d123abc075915e803b00ac02182f3003a11fc077807d0ef61e9c04f8e510e060d544ef831f1c822a9c0b68e47110e390a553c9df1c821d1472e81590bae2c424efc70306aa0c7c3a2817302ca397472185d71692391a04fc01d01de00ac021807d0efa1e2423f868104360ab4141917d24da10c421a89df05e60a0c446819d003a03bc015804300fa1df43c4926d22fa1dec3d3847f0d02086c156806900521d14381870706aa0c7c553809f028605cc0b280610bae3adc77f8e8f16932c44577c1c9029d027e141801d01de45f421a84310056010c03e877d0f1249b423f868104360ab473a809f1cf1) (ReplayFast.packedGroup 6 0x36c63908c0d284a518416a94fe9b5f15ac6d6c1df0b6936a65d98cd10d1611fca1c4da7861e0d7c9cd94888c471794a1291830c4517c62bd85f09b4b15ec99f83b2825f1504097454f894a44142a781292b51367e8f291da90ff1d4443f86cc9aaf55442b24d358a821742699c23b20950946128908706bd34be4ec8637149d324e2d29134990f15f426e4c2780c2324a49dc5e512750b4e2bd85d684a30b4c1284bef8e3e4f6a5edc4af25fa137403083f90786059428d4bab8cf2426a4b0c6771755256e23684868eab012c1ef895b01311b4664c86fb128d189664386248d9f149ca3a44cf83c616d2234cd9d1afe149c6b3437ba3be4842190d10306a90bee811902906423f7a143c2d703ca34cc0df808f05f6070c1bd8469102a133c89a8286899f1d7469981e50d9e06fa234c4690e860dec69782d703ca1d7469981bf011e133c3688755297a0d6c9174755825631ca368c08f03ca3294569812b0ac2523a267c46906f634bc69982fb038607943ae81bf0da2133c36746d18eba065456944cf8dda1d0c378875d05ae0d6c9178de30a7631cc28d8101225d11a61bd8d2f03ca1d7469981bf05f6070c08b8183011e0dd43458585032a0d642db82430da21d24396896108d21c0447484a109f6175c24a824f0cee133c3aa946729991d563aa927d0c7636723aac63b0eaa229c42194670a9e35c2267c1291b363614a338d5311fe133c413908f108251742a78df891ff2f6c6a9437b9a6606fc3ae81e506f61b3e0ca85b286f701dc0398d330eba07940ca85b70d9e0deca3f86d085f734cc3ae81e5037e065412185b705f61b3c368807300ee0deca3f46d18eba483c9918ab88d9f14ec61342fb85ae07943ae8d33037e065412185b7011e0bec9078ab9226a31cc9914469957647fc02986cf0da2040a17dc75d1a6607940df808f23d606540c881c30b6e0bec187874311fe1d0c09d803b15762a54122850904090bee69782d703ca1d7469981bf032a090c8f585b703860d6c0c8830f011e34d42f686a527f619c45f78421025611a40308b35048a219c0b7810305f60d3c1fd4b7d88da2df26a3c1c903e52fbe3988aa91bc614ec5f74d3585ae07943ae8d33037e065412185b7011e093c145913518e534ce2ba857b048534be3ae81e52462023c0df93a50aea16ca696c6d10e9134ae1c88c012591349e01a80392b6a32441fd4d23985a0f646174d1f9602532c57c40c18a5620dc41d87ff0f86100c06480c103e5316623c85bd09d2100c62c852a9a3b1c9c3b14d1b88ea16f42ca4b1396261b8268cc2cd227647f227cc10909f1345623a93709a2706fc02c81bc9a2346fc55c835e9a1b045c0cd4c8980b2377a63fc0590169314e62985431b39314e6cb8a571912314c20b8c7e991315dc52b8c890ae214846b9853729f6359a685cb0b0c7e3622629c57d06e2314a63fc57106e231fa644c37119113426353927a9a0f19c4a0882ac9a0b167c0a84d018846491267fc5f5193133f602580e503424dbc0c3418f8d02063a672c5af03ca1fba671c67b04f20ab266fcbd50e91272633a952100c6491a131c9c91ea6098c8124cdb8d4e1d8234dcaa30d360e1408e939b06953366392873c82af055c187958499af1a941a84cd18d024afa667c6a901bd33361f794ae943f0ca41228a1f0635332e223842a9993374c2c68de6998f0bcc1d84bc38d021a1c24d443b882e10ec5e14bf580ea2fd2659c53725f932b63d08132995714840974ca78bba24da652c1e50b69328e33d82790ce132662119248990f1bf437a834298d703e402d80b721364582436c11710d9315616586d305fd313e07992529897017459a4c4981a609225fac20706350aee02282ba803b011400e4b4989362d2485b4bf18882126a5f0c46d039213b45f08013151d2f8e165840e97c30724276891c975b11b48f94333866606025d5c5e70c0d2db61d58ae89693126c2bc849e964b073483e4b17859646ea589c7c30efe3192588c5cb0b612b5e3ae8ad2955f10bc21485730acd2a9e3af86f50cd514160e6850495171cbc122862493bf11c41618794937f0afc56b491d9736100a489c4e7218123f63d587c3059a0db40fc48f98da6127a443c57709c521de0f08160898301d419d87010792048425a84c0901311ac3ecc3bd08391f5e16a86ba8f9f0ea40fc47cb8d924b1a3a2c3cb24dd141623790ae881f01c407e80de874f072c15b87908707022415e8794865f1d742e585b4863f0f3c860431b87924d8a021c043057703bc03d426981ea1b2c245425785a2199ca708429085600e42ad946f050109062208a588473158421542278cfe1b62101c561219907fe14f8a0c831f19fc9f64169937e3dda0acc50509fa1c020a8c575031d04b62c0845e805300a47eb84371ef500a621c84331ef1007607791410479004600e80111c52004438182f300520d547594029805201c400886ed0de604b40ba81691cce3af4741832f02b213ac1a58ebf03ca0e0a096c0111d6500a6008816f1d65004600e82f505e6004418f8c99013e0bcc008831f0e060d543a28e71005204b20a7c3bb26a900a61798011063e00740a84011803a0bcc1418011029e07fc64c8e25005205dc711832d2536221c7198e210f520a6414f87d71c5e09a471540298dda1bcc0a782f3003a07fc64c802902e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30c4cd40d9930e24a41b888c52112224c42188290e22161440b80d91776260c25291770a9e15342c0843312ed036606c8ddd0cbe16ca033d089112620a4388897b116a01dc03980670b16381c2668983094212a42538bbb1336263c2c2881710b613d44de847101e60df41bf89df0fbe200c2018fea931f01dc039851f0e5a18e44c7499392520dbc4858371118a307434086411325392e2d8934a9c934b341184e4780ee01cca3c41fba646006a0fac67b0cd902f60fd80bd03e939162a2807300e205fa721c557116539062c187489c7f15bc9914e3d8ae24c3271dca290356171271cc10f1c6938de23684029c6b15240c34e338d0a3072718c6851205384e0e681f29a571bfc431827f06c92d2e33d92f125ed27fe4ff8371169531165848d8f0c66361a0c5c6fd0df21bfc3148c450315335666883d698df1ac42314c498afe1392609c70522d65622549c707120213546e34a8f8bd6081c30143a18742300253ec729063249ec36b86d9073a46ea53acd2b072249ea47bc53b0ba9187630e88f691d729f453a859115251d46942915b0af2476a30ec8eb0356067c7c0461b949a0dc461b43d787ae0864260d4cd1b090f5e6cc83d7299908d60cc85b283830fec1fb868328c100ae0388055040e00ac0418c49019a034c9c581c10c3a1fb41e18311118643020e0c055040e3124444807100aa081c0158c4901060334069938b0ea2186c11a87ed03821cbc26087dd861e4982260c07100aa081c0158c4901060334069938b0ea2186c85980ff046a1fb40e0872f067617fc1178caf07d20c4401d8c13152a22a446181250fba05ec2a390bd280a199c8ea41c187d6070219dc33b02b622a42604751840e0154624808301a61d449c54a6199ee24761b48c3c80272a3c009891c942b15745544a07a02a3e9c0d08ffe940b11c415c86c90d4127f6398851b28be1bfc461470f8e1e33524acc46b086a12148b8809a918724444fe44e1826e138245fc19d2a4922a63808863897e12f401d47ed80aa08d42f2895885cf0ea417347dda2a20d823a8c20729ae08d2392c4710d92122a30ac11b26ba08d22fac11b29b9116ea6e848d0c0d0c1622d92a2814322fc50788c304f2028418286fd0dea179c2f692f712e2384caa692450d4e1d7ca9291ad29ea52ca182c0a1141e09e45d782b50d621c92050ca0f140e09e4a9e85f5140a0de438b8615175e1a2c3a888a90fda02844b883050fba335c50b886313a91f765078279014225c418a83170c2a328c33d88c32a9a31bc50a8a6111921802050ca0f0c2a2ebc3ee85f5194609e445f88c30746037c1af83630de60c5c18a819b084a32142ad80a119c638ac1168d2d142a31bcaa647dd8d661aa4392ce132a9918562fa8a0f04f219ec37e85ed06be25c470983a32a9a0b5c176866f1c56185436d45f5941e09e445f88c3061e1f741af83950bea52cc67180f901bd17d650785f50e4a2aac718954d0c822752718ca0f19ae285c31c89d48beb283c13c87dd117e230c2fa85e70bda384caa691ad1c5638be02d82349c27285c31b89d498df18f44ea4a61a966338c4b080f918dd1c963818ca304f225d4392830f0fba298484592f684bf1ccc12f8e129c5b38b40e381cf1fb938b6a2b8fda84ef19ec2fa82770cd938ae13c91d49c53066425f81269c4f0244a874e25810e45fa711c5890b0e359a710c38b06bd387e84490912b0531266248082982701c40298c129c3b0ed45074c0f981e30da70dc59d27f91f2e23887ca93d30c444f44e19a19226aa709c04101d601ea044c08905661e52708c7470bad383e5ed91b10eb526b613c83c088bf11944d6845e9c131cac2ce87628c5b0c7c3164e078a5244126fecdfd187126d600f89b49c07293c31c89d89c03294c32089d89bfb18e45664df995320aba6fbc037004a050a6facae90c7e33c26f6d0c328bd37a66f487c29bd7433c554851a9bd31eac4d54de7a1ae12326f2c4af2659377e25790ab26590b062c284f4857b0b0415e90349bbb0014a204c758d4e31d26edc11f10ed3356388870b19a937661b48c3a9ba30da46184137826e04fc01d4c95838e32526dccbab1b71314e2bf8c528d370c4c34d4831838e20c2589c04516250cbe0f2832e97c303cc5f0422981e608a238ac7151ba123a638388e897ef02245fb49b781da26da30ac0fb0c2902b62fb80ac822717dc0894bb5976a1fba5edc4731e49202621988088ddf1bbc5ed48f9820223e26ebc46d24551f5e14c94a28c4318843eb44578b92115a5f1c09317c531560808c548cab15f432a4bfd8bda2ff24b2c20d12c9313629d8c4c933b038c4ce4bbd807e2ef25f9c53717e517be39685ee8fd713a43f54733833e1cca15ac675056926ce01989b295c71a045714dd58ae24b4a6e9c677248d2f1633a8bc4979b12bc5e64a9981f62a6248fc707123d2dee0388b7a976b3cdc5da49b3803e26ca40cc5ab1031373e1e183cd09c535ce6ac8d730b1a35a26e5c5612705371e02f9116992b039464a49ab839e26aa635c29f18d537162bc85d6935f0a244d74dc383ba4da2217c561085d37061688667256d36fe37b94e897b71bd437e95a68a6b0f0c1fc42138a6a2f6c10943278aea0c9a6dec681183936e6646801a9b6f1bfc37b934b0abe43426dac9eb0ac9079e343835d03ce521a6d9c5892875) (ReplayFast.packedGroup 6 0x293a5f5c29b171f0e2c9614a498e3636f45244b3998720dbc5c74aa3908a424a0fdcdbd0e0e15fc0fd48a18c72360230dc61b11420db430d4a2b8d4e1b5a504c7290b4e1d8a30dc61b00520a6c6de8daa92a72e541b78c3e92170dbc5c3461b921628aa14dc02912a62fbc30d829b125627be31d899394a6261e1b88c3c92ff1aec3b0461b8536186a093c127199a00ea151c18d16ed0a6e014857f0e0e0a6c64680ad01710a6e4a980290afe1c1c3a482a30d124b6414d94308547254c014857f0e0e1d2496c82a3286125a615990348bbf0c3c1cc85df12922faa4a9c02909a6254a45cd423186922d693390c28c5b30fc3188c3880631bec37f862c805300c499380288d370dc4511430b86e2276205cd5cd186d00a6018838b1bde0f5c0148c011c8d00a601883d706160e2c01480b925860ed4118869b16b2077c37c8cdb29911a6e06880dd071637bc9a591d30eca52b4459806d0dda23e469681970502160c0118d270166118205cc38b1bde391a014c03107ae0e2c3f7830b0d3637bc96183b505ee0bbc4cb85a5082225048e98765295a22cc03680b905024a0c9a980230fa200a44168c4480530fd46ae8d3d299e00a44c3469b80ee1cac55193f30d3616940cd47d78da61d92185c38b1bde0c2ca1882f705e629d400d8cdb104e474c37c8dcb21a10c2e1c58def0af60ecc1da82ef06164af40c68996867736dc6da4327864e0dc41b98b38864f28241b789ee863343ac0cd8317269d0a6e3eb80f91c420bf437c829a86174cbc16985a5133501de2ce8076806322d445c8319067633c44bf8c152ad21c0c6dc832719ce33b4185803119e922e64bf833b063233c467c89690c6233cc5da86750d021f7e00d8a0e86771f7c3818319067636e4485433b8fbe25fc45c890b2b42327c1b48f0913260cea45cc90b0fbe1c0c18c897f11720c9e4788675064d22e64bf83190fbe327c78488b906d20cee6168c33061630ea002c005067534ae0028d2a952700145494e27800a389a4fec00513f922a600288a890c700144314a7d800a29f2461c0051185138600284e0982700146094dc7800a371a09bc005026d27a600289e89b8700146e14da5800a36920f3c00503cd0dee002837a9a4f00146934a1f800a287a55dc00515752b260028ac89c8f00148784ccf800a333a53ac00514e93916002915498970014625431b800a0c6a464c00511912c5e0028b16952b001454a4c85800a3212703c00525ad2436002890c9bbb0014ac44b2b800a2caa5b7c00516dd308e0028c2291eb001447a4dbf800a55aa5bbc00516ed0e4600283909a4b0014964442d800a10b248fc005123d2cd60028b3496a300145a8443d800a10f209cc005027104ae002812a861b00141864311800a0c4240ac0051029340e002948699bf0014a994c93800a3fe2648c00519212eee0028d24975700148d74b6b800a4da25b3c00526f12bae00291ac954f001489a49df800a48c24e0c005246526f600291ca933700148dd4997800a43ba06fc00501bd00ee002803a896b001425a499384f22102495ca5506e230fa45cc6a7175e09e437e86f5248a0d946e5875e8fbf25fc1b48f0912561f7c3408bb4863322e467883190a8a479c574863319e5261e7e88fd309e63eb245cc97f0632242c38189871172263a4c3c703296e442a18cc97f063233c4494896919f2261c5b38631131e33cc3a18bb486330c644854987800a261a18cc97f274a0c624c7c57b296e4c8c0894319800a0da478487df0d0252dc00887270d564ffc18c8c930db5261e2d0925122ba14ec1ce92c9130712542ea497f92fe33dc678863d15d125fe48e8c9f0c7a29c24bdd1b5160925de1c08bae92a713044f6863b14c1251e2ce92ec92532284515490b86d254e2056d0b7175602b2476cc3906e2293a0f6c59d126a07b42b442b58d4e474c3af86f70dea159c1ad82b491c71a9c2ce832507a2474c37b82b506b624d2469c687240523162c088d2916b33a41b48c2e9083491406c82b48a9b02ac2a686d6905b18fc3188b02904f001433a86a70dae02ac3bb8aa70cd648cc37a8cda8a9b0014395940d24661d7a185c41707b21294a22852122ee20b4413885510820c2c681854c90b700d4ae746738bda1ac433947df987e30e43188c368d9f00144a3819925da108c33a835b06f619bc91884930146523a331c27915d6328a12cc2590cb1162e2c5835b128d162e33c8423193219bc2f6920e8a9f4bb437d84a98ae6108c64c835b0ad1129e6aa88e31b0d0f462b7859d0df61bd42b2866306490e0600291de86ff0dc4523436b8d620d42192c59d0ebd0b066e5866a85370e6c35a876081b317cc21340c38ae647b2055c675064901de9a586ed0dee0e2c68e8765116652b40cc81970ade159466f89eb0cfe095a03ac59d0ba101ce13a8581016201cc1e383d124fd01ce002842d00760d6c05540718d624ff2016c67f21710016a14800506a650a40028e4524fa50f42c2802d07163ac2033c3bb07bd00164768997000a24a41b8836f118a242c2bd8c7906d500164c9807300e2261c00284e71382151c367897b1126128c41484cd025205e2002c97f132650a403b807500e62dac0028953069a0a6c1c08dbf260e0dd4160899a800b261c4bd8b6b285201dc039908900ce001406c8e470a3e128425b89832212)) (q (ReplayFast.packedGroup 6 0x2af41b78ad8923f395461243b382e60eca19ec3e92651070e5bb83b482af016c02f81c2800b055c4458005071e0cf248dc125223924462f2942507864b520abc005071e055a374c0fb0555055e013800502ae2dbc3748dfc920b00ec70389108ecf1d9c48f415d89760572374c36916d10e7e1cf86af28191af61f58a668c47169c940461586de28621c6c36f13fd0c764318564848b2d1c1b9801b142d00c61b78371003627ea002ce810282055c7408031000a0c74122433386de2ad2122c5410666179401386771ba62464730824514cd0cce2a0838d0d0a17942bb83331cc217fc8b384e4871b2464482431d82ae1c1401384af0a662f340a0932d0bca0fac54a40319d0200c40a041538e6e224c41487e70dd20c72018ce81111600c41a6833c806300c40ab81530d0a449c33b87471d02222c002833d076e0e3417e8101237a24120a9ce8102a60d3431141538062055c2f2860100c61cbc35e815502a60fdc1e1942500563a04445800502ae1c1430a833d2afe0eca30ac28b1bcd054e013806302ae0fa4188872f0076054c4e9802b02ee018c30a46bd8bca1804031872f224e082c48d403180620d347408623867a222a018c1570bca3014a7580051d021c14445862300620cf61b486bc80630e341db83b305fa290407e872f124a05dc90d833d0061188ea30868321be53ac3978623165d249629d8924923f2b6c31a8ade800b3a04002814091e7037406882fc868f2a7c1b88c9686530dc44f1415981a612720a0c73529a62c1c31c8d8c800b055c2f2802702b21a140aa8601000a246453340058e6a05042a3815902ae1794602822d0d0a18040aa872f0e0a009c1a383e9078650940159261000a0ca40bf43478e6a05042a381570bca0564602822d02aa1cbc382802725aa00ec015890113ed05060ad815902ae1794602822d0d0a18040aa872f1d021c1401388f313fa102c01d8311143e2bd41a3832d049e0502479c1570bca056460286850c020c3c64543338bca1cbc01390df07e60fac5804159923e055c74088f30cee056419946bd95d2190467b4333a24e24120acce8111e6055c2f2867702b205041278a8a82b3247c47981570bca3a0433b82470d7a535c0ab802b0e0a0c3c0ac833294cf17941f98e6a82fb151c0be491f82ae437c47986770e5e3a0448f89050786535ca1282470d79247e0ab90df11e619dc3978e81123e188e1e18622920b179439792d52182091c482491f82ae437c2f28705004e251453381c10622247a533c15711e619dc7408a67049e1af41238a8b861e5222533c15721be018402b85e50e0a056ca6b830f02b205e2479c15728c2179430080630e5e1c144798a67045e449c7454a67804e449c031831107ee2d4450f8a67179d23ce0ab94610bca1804031872f07d223cc0ab94610fca009c0ab87050bca1804a30806307d20c4450f8e8100762a2c127949d13e9246e1178a8f12364b52199d167066605e256ac13715a939f62cf85d289c700841f984e31cf93a2e54792d489c7246438280270c021bec37a84e29bf337e43044e89869a5132743c70524792bd638285e71289299e0f285b293cf279c1b68af49387092c4e18f22868f054c1a3802b120205f246bc8d714cd3a1633e8ab082bb1cc40ae4e838cfa514491386029d0356ec39a82c702ad27861b889e09cff19341554e4195321b725b4cb6915d12cfe33e87051c810eb61ba83ad167d0d1637e83449cfb009c304860307e6381a73dc6fd1cf50d1637a83449cf7082c3014cc7a24642cc98c4345868e331c1a24e798bd604da6f6c5e91bd90b1e032957484230b1c1084e738926037a729c3711869331e5478ace991717943978705004e25140ac8bf52849287e0ad872f25f2287c1a54b01a5aa09147354af199a21144966454d804e19d4353854c93e3009c4f8415782ae0e1252dcaf106d22b6a4f8c68111432bac36f462d8e6a18b2416c63f0c7227c46454385905a228458041579bb2394c1a6872f070a055c6638e7314b539de0bd817f00a6429a73ac027132e30a406f4e73804e19d435289970db139c631f8db49cdf03442d94e6d81a216d2735c707096a2a52734c6a50bda2ebc5074e67872a0e5c06f4bbb97962eea732c9c10dad398e3a385c90dad398639792d5040a12cc1e1932c9cbf037c5ea92ca9c5f0aa471782aa9cbb397431f8d5d0a4a353272ecafb0a4a2be272dc57b2ae939663a385cd0dad395e33f952a9cab18fc64f4e539ca22b3431f8c3697972f2c26f49158e6a311c31f89149ca30da46fa4e4f8e16162440b4e4d8e8e1b62271cdc709c518960f280de80eb15bc03a438d871a091c1d7872f05920b2c31249d38626274a6ecc73507ad0e3e1c794009b6f0da45ff4ac989722b22328c651172536d655a837313b134ae2418d3e936710f46df486f9122423c449886f032a15d44d995230b0a4b74706951d04ce10544038d131a5637624a1c029128536961b78bfe9b0319fc8d44d278a66379267cc48f1b8930b66b985890b22356a058c0b10b0206fa371c20f0dc52fbe9d28da5265d2fae35980de8c3727641b88acc85831a9c33a8d0919b6474c37c86f505820d8214dc2f721fd00a630d829b00522fac5f781fb064d2fbe1c58def0e0e15dc723838b0b4a1d9469683b497d72fac30d462d97de0dc43164bef8c62) (q (ReplayFast.packedGroup 6 0x37406882fe96fb108492445678b6a159a105c20b1be6161c6f04b71841638125b4c67d0c0d0f3e1e7851a96cf102c0c54b2d8bae040491f849a84ab09547884adf95be2cb25abc5ed15912d4671d870c95932d74564803a95b313743a386069427376458446e395b22bfa30ecd991a8a120c6be43918d4a2f143718a12868f19f42f58606861b0e441a342558c3a09541864ad98b1a2c2a43fc68f10fd2b1656c8ac48c1b1834307861120e11836820860d20952d1e35f866c870319b4337809307012cee8b6936507692c3603083fa910703948a2428da0463e7414690348763220c89483b08d1349ac095868896030a5c9c64af5985a35cc7118d7e95b3536456c4af181d607e256fcb0d082e2c720f6c56f03d92b66acf8d9a95ab41c4308904a958b362c6cb4abb9c0e0c449fd4aa78732382254fc72b06492a5e9af8abb15292a2e2a3904694db024404682ac94cf32bc7a34a638b0231e252bc537095e321a528c685087d292e2bd8c78881f2bb45ab840f2ab929262b892cc943f16b406f470981c61c2250dc56f1cf91c962f28dec853719fc14d40ad8b0202b21c2c385188903d607a8724943314cc6ef49af81c626ba4a8c0f312a124de079893693ff03ac5be49fd867a3242437c6f910dd00b6247802c91ef168c47b4285850a2dba4b6c0291b110cf62f4833c8cab0ce46ed44b38966195246cc35b184100f6235803c84271c8c10947cb85721f2a0e8c1d112d91c26025870883a7074c46c49f78862347a4fac1cd1a350e9e07883a693c3073462749d79bde32124e2c67b18f92546236922c926f07345fc476b81161daa460cdef1181247e33b89f491af28445ca488b9bde36fa294c8d70a52149c531486f8dfe21bc49a48798e020f2426a8b2e8eeb0e741cd8b668ecf0e4493d4303853e0c0a374c41525e90d1e5b883b486531d9c19486350c822782194c3470c720ca236aca9706e229b2271c181022a05fa26bc19708d215a437f8b5888d3065c2b543ad95d60a5c4b8418b8de6062a1c6d4510df6147a186cac5178221e47fa4245873a3002105ccc90b1255f20a9c4a52779050618b8e28825f017c01d4113822605040898dfd025e044c0a9857f048904be0898141061a044c10583ad1bfa568c0898735071a0194966857508d22cec31c8113025e2c1457e85e30ee911a61b48b8f19e5054e0898152887739fc154420b8226082a1d6c57b259a0e360898384861b044c0a08113064e006c2bd8245a59a0e12018c0310489082e6fe815386e2380a097c00515ca18e465d411382a604bc089857f0e0e1cd4a37931b07ad04beaba802702a6044c097868502aa179448c88d1096a2b5430087370e0e340c4748701061a1c9c105430d91160dc4700420b87aa1c1c1798cd128de2a8423f80fb09ae136c636820b06e222e44e2420b8e3629245288a4312a210ec52342078dd22a82097c00502a6044c014873507ae1a044d387072aea1c6c1798bb319a2513468b946f15421ab45a180ff01f6082ca7f92c30b660aac1ab830d025e081c45c846906e230b44eb89d8840f1cd41eb8029075a295c1b88c40825f1c1c39684af24ce1452089c3270e6a044c1eb8153004e04e449b812e8227044c39a802716de019419341139b5604e40a985770e0e009c3a481130a420c9c48f86d505a504e600d8326825f17942bb80270a820e34097891928c2138c37b8139040e4b52437c59d10dd24de2f2872d095e14cc5e68de507d6304a1c6c541027a0e34624486f86b21d8a18cc1df06311cde2f291948e230a7c720470f81f6193232dc13719650c3629083ad18a5082e6688ae301f6345c24c4153841624dc38785e504160c3444586850c020f54602821b0e0a001432d864115ca0dc44ec81530a520a2c57f41538e22054c39b8129112650d4414917715f9196e2f286850c020f54602821b0e0a32fc1b88a5310de0a2c32d486f8e2242240a98893025220a4a1a886e926f354c3208af8922b0de4585486fa2ee35ba1c6ce11141a4a32186c20b061a0dbc445430da1b62e4a163c9ff071a0dcc50d420b84161c3c39a802716de0b1a105c20b0e1e328451d80630e6a009c5b780650cfa00140aa82f3176633444378cc70d5a2a641558af107ee435c6f392c30bde21dc1c4835702f20c342a34627a54a189a3edce531495082e3878ca11476018c39a802716de01942f2867d0e0a1d243f291850416449c869835f1d060e243ed486f910630a4124470f80521cd41eb89151cba001448a81130d021c3c6c48d5d19722864678837909ea16142c88d6b06da26a4526470f8c7e2be46858915022624dc002863f15ca1a0438787371122423caba89f71c3e548c437868b185a52dc00886d893ef33ac6988cf50946329a49bc1131432342a089c1130171247e00d83b505a60e1c1c48aa6822718fc0898db4922b00a468589f70e6a247c1eb89370d02245461b8371149a52dc6268c73092a39d47284937800a1cd41eb86810c7e24544fe8acd07ea347c1b889d9296e31346398eeb092a39d4190491f93ee1cd41eb89371432247c6fa4a198d02513417983ad076924de39a83d70e16001431f8acd15ca2be458291190bba22441b88937211e27642528afd09a24df457f85851b52548c6fa49fd8e6a0f5c2908cf9122927de4e9863f0171274e1998acc924b) (ReplayFast.packedGroup 6 0x1c1435e87dc8bc3178457d86850d5a358c2f28d170c0205543208d650e42569448846ad9a2e1aac3568a3b1a360554618824912221c84032837e9a37345c3528b870cfa1c145bc8373148d345e65583db06a22e1a67ec685181a4a949f54cab9ba233ac0898e171ac919ce1b88a548ab309e42ac41eb8cfa07ac3398426952308b4115803a8ce733f454844918dea1bf43398490952319f465586031956345a294c529152132ae33e81eb1955345e33e81eb28a2018c66f4cfd8ab64b325a8ca2916a21c342e28047242a2e7a671c0eb0101337666e826504ba40e266ecf5b04b63d2266dcb0904aa295234ccd8f1b3a1a646ca4cab8bce10a258ecdf119ba08ec58e4827884e209a5e8cbd10af64b340ab823297a32f442c08e4897a32f44104801b03f632ac6e982309957435c1fa88c9104e01925e8c703046219f45f48b79183a374c4e4912493f70e2c15189c492e34bdc37e8ca291ab1bcc1b245cf8e0a153c2f389ad04f223545a3888b1a060b5c97b897113f6422c2e7450f8a1e142486242a597a20a948564893887242c45d640cf91262244421908f019d039e0738088990b11ac219889698d714449a94a838f4e1ffc279847915065262221c04500fa31440759008852b110c14a4c699c1610a2626d04d04ba3d9a609cc13033637ea60cc0d309312b764f98add26312f76820847920912f2e2d786b9158a2bd483b4ba18b621d7a567d39b159e0d7a5bacafb0b0e2bf21b6c58906d927f60aa803b045a27f2468c6850bd608ac30344b58df6234425a4acb890634f255fcaed0b6d1c4e3898ba089bf018c01d431189622e745e583eb0622137a377c6ef23ee1802539c6010c06018c4614a3992da16246b549ef9ce624e21f4c3e907e20c424e3c52315f526ce8f292a508cd0e16395838487b334fc1ec8d4e91431a1c1d0839f1ce622822f6d4f529b90ab60478091011a4ed4156442181ba1b021c8c6a7189a336c3af81e51ce50e161cc94fc8433086408987350bee0e142f6839087cf19e470a83e7015d08fe2c0823e87cf19e41f38421025913169a1836f098905be33c85812aa205ba11fc9c714e628e2081c1130e6a17dc4f7810317661a941c24103822627bc33d8103004e028439a85f7105a088c01c85ed04f22b6c11f89b30aea065468949ef93de040e08980a10bee040c6ec4a73832204d40de42a3854638aa51cd4bb26ce09fc01d49c782762dd20b7c4230cb1040e33c90e7138e28e41c383891ce629cc05382f7020620540b794b094e7271c21e4a398b024c8c3798361031a19e487389c71c8d00e601c9562815f02bc21649ef8bee18b6118882c814327bc05081131cd218b24fdc27917f102be13f888a8143044c01380a10bee39c46ec82f304f238ac5a39359015e26ca4f1c38b1389275613880de8c77202c8f740cf97ba033c9f2454f8846328c33186fb0a9d18c613c92b926b210f2050c5f701410db62c68a72814318c41b4863102260e941b680a08c6318ec1b8863f159618fc318811317ca1cd49a18abf04611c3e59a8ca28c77044c5f286310c7618fc4ea836f13c61c3c7348a388e1f1c3c3528bb304611c3e4fd82f319a21c3c7154be5905a55d2177c2ef0225057601b815c979f1c1ca8a4b7d8e0e2f3a5a3c5f316f929fe0478e5e824f12cc09349d1819a070a367c6851bf10d162f283448b1732ac172450581e6141201ec3bd007901ce04880728a9f1b3c2c5854e83cf023c0f349bd838e33f23a1cc6918d519ce108834a87670b4c1d9928c8cdb1cd4002811305de088c4e887270d6217b410787610ce619b43a18c1885df209c05586a70cea0bbc17b86d71c8a0e4c3b091d30df226f486849c584f22d7c459482d905a044c4fc8c8b0e6a20b40898027296609e44e282f305e2009411185ed06a22b6c5f5843d032e0d8a4fcc67b2966338c53f808d087a0a8a373c279138a329c4fc8021004a38f456d86fd0dce4bda56dc42719452afe5d986a515b50a8e13c82a306c52af633d8279175e25c45f58b46924b1a2c5d8482d800a322c4168735022617b464244c5898a2af43208be4905b322c41689250c622afa685c2d70769341e04780930ad12afe55f836f15b50c7659a831c95b331cc713495981d22562067c68b019d137e38287011cf2137a55dc53715b11386257853709c10fce1f983eb15752b662578bf302b6430c39283eb15b133e6480845a9173443c45c4cc996ee50c23d1c6770f45331e35383c085830e2c16047d7932e2c7c2d287d6996709e46834ca7938a01746714c9783be037a648c72d1bb9322ea758112990b0e441eb4c7d82563712339c071142a19ca63dcc81060531ce06885b098db422c4ee851898a7372c4f549d197fa2742627c5c702f10c0e35a80de80b7016c1814c4d8cea4e7a548ca9114de148c53c4c459ba6044a616c12b217930a673986de984b12dc69b40d98cda03643374a2f8b5605424fcc9c500b2338a1fdc03307f628ba254c4a9138d0dee01d842506f5251e29d93aa89531bec4fc41a98b3a0f444a384a90351308633c9094982703741408970980336546a284171ae12fe61af89710745111693585cb088a15925e7c57d23d915ae501955c897b06542ba84bd084a15aa5b8c0d30d7d0bfe16582fe8417082c5b84bcd98f60aa25e2c67921712abe557856c9727)))) (q (q (ReplayFast.packedGroup 6 0x26747a341e9820240dc15c80ff1e8e01a407d8f9d007e021480280e118ca1dec0f4904908fa07343c841e981c2040407f80fb1f3a401426f903f1e8e00fc63281e90efa1e2481b80d30a163ff40d08709135e025c27c9043206a0a0c7e392b700be19a433086010465142e3be87890ef6137c81f8101206e0ae407f8f4700d203ec7ce803f010a4014070850b074e1e4481e81c91fc6026c21b90430c5606744d785128137026c144851386b640d2285c0d101a6033423d84772082410c6f182030ac204ac7378bfd263d07a63c1876d0efa1e243bf903705723d1c034825320462ea45d191d105223f1c21b819d03420b8c8218ffd03d2045ca05952508fa412226fc101206e0ae407f8f4700d203ec7ce803f010a40140708ed909be410423d885918ca1dec3be87830ffe0e9c3c887890eda40f40e681c7039241247fe8fe3041a408c8e8829103d2094c171420d81fe060408e80cd041a139c289850b08060ee46e3420d823a03fc06880cd29ca195419f831b079208348628a930abe216a42cc4df208211ec0809037057203fc7a380fb1f3a00fc04280e11302261c1328858930f40140e681cb038e0724824903d1ffa3f8c2e59353073239b24c0d005130207340e490490a063f8a4c0c4df208211ec0809037057203fc7a380fb1f3a00fc04280e110b203fc7a3810104ca40da465d48b1f8d137e0809037057203fc7a380fb1f3a00fc042900501c2033476c83c3254a103427388cb2a1a141c27e90491fc611f40e68859294a094c08290c509bd232e95283c3081a42a4080903705721a2c07f8f4701f63e7401f8085200a3b644c092711fc6261c23b9043119609024c3c1c909ce0f0c07080cd10b2529412981050a1e137a4c0c0ff1e8e401482384e7020240dc15c806901f63e7404280e101a241242de847d039a4804561819d034215246368ffc92ff2a3cad2497390361efc07685c103f20b84a94491d9ce6523a48dc195169505be0b7801a922b1afc63d86ba9217072c3c846e984ce1ba2483c38b05e633445d9843d157203ec715490584e20aaa0f3d2b904f22ec45af8b470df20d8c9ac8b2b0a3a079a47fc67b04f22ec43318b5f13d62dc428e843a86f706641bd429b94ea1a9c14d48e191c22a0245cc0eb2401214e48a8ae49053416c62047dd89d21f72403c11315551c562c694370e291f763f588050ff214ba39bc561084d06960d280470212021c037847b0572032c3c987b90f12061c04c85490862109a356c78d06de2e7a352c3bd086e345454e80988ca32e9414346178d8a121a255ce0726511026915840920d6185c81f421f8a96074a10ec21d043d055e0ab822e843b12ac10e8f0f1699164647983b489572c9c10e8be6882f28fc68743dba91e30b473743b180662d9c564437f8e6a22e495a42a384b236646ec8113130e294c1518c3c865b1c1448242a3869e4c2a12cc32d1b360a8c6bd825906fe36144c38a53076201cc8b488a710520f6c6a195ed1aa62a3453043db930e294c1bf8d850e0602b21d8d27d14c10a8e4c9837f1b0a1c0c0568a610af630f4a248cbf0546239c98543978af61c0c169932f165a25cc2db83b5087a065407d81be85470dfc6c28d930bba30f41968d9b0e2e0c1c328946706fe3614196899500e60a8c290853f1aa623fc50042a38af61c0c169932f165a25cc2db83b5087a06543754259987a4c2c1968d9b072e32fc1bc8cf7187a0dd44ca837114a609641b183b11b26239c0db82a287630cb46cd8397197e30f41b88a5306ea09641b181951ade060c381837f1b0a02b46a183070e2e177420b83b100e60f6c2528d530afe084a1edcb7315450ec6255859124bd0966381837f1b0a0cb46cd8397197e0de467b8c3d06e2294c0568d4306ea2c1c11083070e2e099c13c8d9304b22a346a942598bba527c43088530fc2201c252841504b235ba1cbd44914c10dfe1bf8397123a56e467b4397872e0b64530837f076d0e5e61e930b06fe32fc53093d71b1a0cb435283b1160e0e5c11d83db0a3a40da1edd27d197e0dfc67e83db20951a963428cbf06fe0cb4a308d8d072e178435c905f29ee34cc58345e18d0a179c1a7827912c232cc64c8ca687b708ec6c643238e2e0c8c4839112872f1a2c4d68ac486ff0d4c53042d58bca1c8496a94ff05aa4304606432d987a0da49938cf6848f4faca868db080e730c41b48ceb065a091c6ae838b06fe0dbc5c3839700e6302c1ed83531ac90f6e1bf8d630c822bea039cd6306d233ac19680731abe0bac4bf86350e3e35921cbc34f13890dfe485832d06d22e3c675432d86fe0da4675832d048e3574032890b06a65132196c90b065a0dfc1238d5d1c62091c6ae837f14a235646b38d630e0a356c6468d3921c60d3c6b0432d9ac601cc6af86351ac9091e0398d5f0c662bea039c0731aba091c6b1863d15f5091e68b86a5195501ce2f0872f0bca1c1468b80730d62091c196830f063e18a48729098865b17842f289810d0a30140aa8601045a1ab2123c0730bc21cbc2f2870513020cf439b932907d20fc496a8a950382246c5fa40739862178439785e50e0a26041ed8b870d0a30140aa8601045a244412387dd1a720cf439b83e913fa35244548a9512020494a0d92f706ca0cb41cb9405053a01cc6168a4715ea16bc6e447dd8bc2260421886ad8e5e) (q (ReplayFast.packedGroup 6 0x3d1c00a90452092026c021903e813711bc02284330d3a5062021d0430116401407c903700de00548228043206a0acc365850480870174821900501f240dc07b8015208a034c04d8043053a4adc48f823280873d1c12980432045026e0e6806f002a411423780e10ef61e043c28b250f8a209404d848a825f40140e680f9206e01bc00a904508de0384097877b0f0a1dfc3ff882501120aec24280f5206a0ee4218858f209504be07c9037002a4114237812f04d10cbe0048c648577005482280f9206e03d4825846f01c212142188da109161b0c80281cd01ee3d1c0688ed9080621ec27384f30c163f8ca708b71206a1d2c5fb883d0b2e152455484270e0200dc3958160825f401407b8f47002a4114070881f10061cf407c903701ee3d1c00a90451db20adc15c82b3207a412c81a8667025e10a41dc8e0b10f61d643058d10825f03e481b82b3206a0ae482580f71e8e00540979044818f0054822904908de1e6c19790430796031c7ce80f701f23d1c81b82b905661a848259035103e163c3bf812f8152112c6e0903f04a60aea063d049002a411423780c70f161e3c3bf88250d4240dc07e8512818f41243cd832f20860f2c06680c71e8e03f481b900505720acc82590350b1e199c21890cd1746522c2b990231f8e2f24104812e818f0cbc82180c7002a411423780e1133a1dec3c2884b104a12142188439219e138c81f47c983423ff2197c015208a11bc3e4881f103a1dfc4068789065e40dc07c80fd0a263e72197c015208a3b6415b82b9056640f4825903510223e7421a8ba320460824409903f00c60cbc4659004902752fc2a583aa865f03341e1832f0075204607b89b71e8d1f2600a904501c2121421a8f9d01f209a481b479b802a4114824846f001a3e7407b80f9206e09a47a39005002a4114070873d80d2207c40d877f13c2000c03e46a1802a09a4822400d802a4114824846f01c202140068fe300d6075c3c8879b10361fd42428431087210d481f9043219e138e2a48595083b139c952400da00a021400a9045209211bc06984e309ce1a8440589e100d200040068f4701fa40dc8f29043086a256420e828305220a243249023256e40d2350c015208a038440d8485086a19a68f2904289c741240e68085002a411423780e10cd21e44561881b0a921214218843509c519a600a897d130a141c2ea46619f8e142e149904289c7433c82144ab835645245c042658f2608360e481e982d63f8a073d48b02e23f1a04dc2db03f1005608080fb01fe40dc7ce8f47002a09945de40158efa1e243bd87ff0faa07a482580ff1e8e03ec7ce803f200a040481b80e11db2005407380c7019207340e581c70392412481e8ffd1fc60a1c1ad862b206a026c8219361086e408c81f820d24e24102073c7810f8a1df43c4877b0f6603fc7a3900501f63e74080903701c2039c7e381ab03e226bc1d49035207a0d6c16fd1e11ff90a4e0ce81a11ffa045ca5440e7820203fc4678101206e03ec7ce80ff1e8e07a4825877d0f12039c16f8293002a1dfc034900501c2138c2559035011226bc5ee819d034213f6a928ffc895710c40f4904b0cce10ac1209511173a40fc4fb868514150b7e5638ba305060a248118dc120690a4e00a81e9209603fc08080cd1db20f2c8f2931f081a4e8c30c88cf12022c240bf82930a1a12545098dc71915039e82182df208207a48258ed901ce00dc197c119023622d216fc015208e1dec3ff81e9209603fc7a3806901f63e740429005020240dc06884730eb6267c1d384e709d2182c81e9049241e1d7424a85b481cf410c00a87810f8a1df43c480ff1e8e401407d8f9d020240dc068826501ce16e424a8c952a4e2bc41518ffd033a0b7c0cd928f24ea4a9481f40e7a08e07a482580ff01ce0a4e823900502fe2bfc28885bd2091039e20880730c3e1cf457f8527161100560f4904b01fe401407d8f9d020240dc0668ed905ba0a4c7e380e7002a410c19790490b96543427f903f218249a47368437119e009401484ab15ed0056080903701f63e7480280ff1e8e07a482582dd05263f1c07381671fc61df43e487890ef61e9c01f80cd1db20f2c8f2931f081a139c27e9267119e052c08c80151b8e408c8e8829124b10cbe80281e920960b740708101206e03ec7ce80ff1e8e1e043e2877b00d22c9415b82b3207a40d419781f103420eae1ad8ffc865f040481b83ab20090a4e3be878905262e7a16ec1cd03960724824903d1fc6140c19740e7a0821e043e2877b0f4e07a482580ff1e8e01a480280fb1f3a040481b80e101ce11cc5ee90430b960b7427385031fc626ac0a58ffd020a52f4a92875d033a137e8db903c85bb172c1978dcb207a3ff41d4925481cf1dec3ff877f010a0e9c073903d206a0b74273832f209211f6541847782ce3f8a16ec40324561d6c1dc903f208611042c741e981fe3d1c07d8f9d007e038403e81e9208211ec23e9049020240dc15c80ff1e8e01a407d8f9d010a4014070877b0a161e440e38ffc83d307a4823847d2092172c26f903f020240dc15c80ff1e8e01a407d8f9d007e401406884ff26a2430458891e51cda182c1dc854920861d2c23b8437113e106c7fe88111026142c435878f177a1a8416e928e88fb40140e680fb1f3a03fc7a3847d020240dc26f903f00d2502c3bf92928a27) (ReplayFast.packedGroup 6 0x39e7a38015208a1704009877b0f021e9c3e2887d1356549c08288bf1ff9004e7a3899d19c63e7407c88ce8007139c0048015208a000c073904709fe140c8208fe300263d1c5d390c703ed004e820800901c203f481b90050392004c15983572069039e073852100121be437f80cd00ae0ce428d83c31a050ce680280f71f3a015c2738009002a411406685112082058c7e381ab008e315c82183c51a05039e00184e7001200548228f47200a17041d58fe30672047c2889273208201845d387c50ff214ac2618487038e039a243d1f905990eae00a9045200a170407081c911fa0a4e273800903ef26ac073c3591ff9000e802903d09ce03840e580e71e8e03f481b83af056e000c82384ff0a0641040098fe28007039c7a380fd206e0ea415b81cb00063e7400a90450b8202144b1888281cf072c0018f9d010a002400a904501c201a401f828f208e1704632877b0f021e443e282bd192a0d747fe4003802a411407080f701f23d1c81b90050752072c1479047114a07dc00180e6851f13fc282904083ef17044c540e780d2072c1d389728013002404ec09d1f39010e235904280130024802401d9db21d22004c0091e8e00fc00e90470086005482285c118ca1df43c087850f121f144128c951ffa039c81f81f7086210d42ae41f7802a411407080d1291602642428fc708d6142a073c0091e8e0074823803f18ca1e14412877d0f12005482285c10086034421c8909190a522c33040cb85263f1a004c01d208e010c00a904501c2034407b8f9d200a1704004903f0872032c0ce81ab03423f1c7fe82931a1a410c2a4846b0c7652fa065c0f71f3a00548228009207e10e400e9047200a170407089090f1a1e3c3e28825090a032416640098012410407e9037008600548228ed90786430c860850924ce1b2c36e82a2801303dc7ce8085200a03f481b801d208e010c00a904501c2039c81f8009086210d482183c5281e1cdc2a48ffd0342071c0658733030e3f1c087828e819711b403785c10f7a1ee43d9882501961efc11482db03ed002600a904508da401407b8f9d003a411c0218951103e2074401880d0f12522c7e382350012100c174c4ed051f058c7f1423581ee3e74802948b1f8e03840688099075606740d2c1a10a92049e6868ffc81cf401407b8f9d002a411421c8951103e200c3fd879f09e23f8c0b18fc6803b010c00a904501c20074820806f08da0ba47ce858f01fa40dc8028127207e10e402580e7207a1b2c4ad881f103a200c40687891bae2eb41d584e70c1a152456b40e7a00a03f481b8085074e1e1c07341278b1e401407e903705d23e740428015208a0074820846d00de010c0708057024e10c421a9043078a503c39b83f70a923ff426c81c71f8e1ccc0d287b92096032c1478968824f163c07e903705d23e7400a9045003a410423680e1024e408c5d1878f104a1b2c24341278b1e03f481b82e91f3a00748208043002a411406880cd1db2049c11a80290bfe1b2c36f82a2846b401400a904508da038473685b9090a20743c480e6824f015c280850309f628841e48b7b0e0217f4014921d07f2309c2998235024d163e021801d20820ba480281899f3a3d1c01f8015208a11b407082bb0a0a1e2c3db87c3101e207c0d7903f0312121464a8431086a157e7fe855d9346410a0c4c015208a16e46398549075610d482185611ffa06840e3818887570384068948b01322f6c33041af835e493a174c0f701f23d1c81b89b7002a4114021801d208203dc7a390050a0a03e481b846d01c21dec3c1878510be1db441283ab091616e446782e9207a32943a5875d20961834502450589ce140c4ff8fe2875703e481b801506871b2c822414786ea0ea41d383af12cd027607b900501f240dc00a904501a2033446786cb054620545b6401d80860054822950d09fe40fc04e8f9d01ee03e47a388cf206e4a4c3658783003a2144821894d0c16191432380c7800a086204eced90086543481f84ff002a41140708439013a40dc07e90051e8e1a5c097904b018e2534ad390430eae08f4361851c825f11c430b40c7a07e00548228439012a010c07080d11db2499c30f80c72086118423584850b7239b4639943f0d621d742a4855f02260d0c7fe8da312d633144de81471fc5031e2ae8a15182e2f14639409d808600548228ed909fe0b643658411063e0a8c30f86dc8087005482290490086026e2df900480874124063904100863e74802808500de0054822846f01c2073404d85050f2a0aec7a380fd0d9640da04dc09b002a4114237812f1e8e03f481b82b7056640f481a86a1103a20343c4809d20860efc21a8d150755027600a904501c2034c333828f1746408c95b828306b61f2404e428f886210e42c783c5207d04be04d8015208a11bc070803f05761e2c40f8485086210d421c9043207e0f142c79035051e06bc04b409b802a411423780e12096026c81b80fd1e8e04bc289d043086a1a5c242412fa096026c81b80fd1e8e40140378015208a04bc289888f0d2f0aec40f4513813640dc80281cd01fa3d1c00a904508de038434a8697112640fc15d881f109e12142cb843109c71524a0742bb8efe2672097cf47200a021400a904513c21dec4ce409b810a01bc00a904505721b2428290048087031c8209049025e410c07c903701ee))) (q (ReplayFast.packedGroup 6 0x3d1c0228c510efa1f8c03383df20820ef433440cd89b240fc00990450986036c820817123ca3d1c821804518a210cc1de80cc81b7136481f8013208a130c00083bb027a05c463f8f471f3a01146288439019b511c3be40138002004c24c40cb9b5e16ba024c0010931004e00980cb2082012476c8c870dee1bfc257831e8197004c823843109864014065903f190e2e741dd84af18b241242d881c503ca077c0f183411ffa3f8c08784ed02961ea43d887e3107e0f7410c852c8197401400990470986115422083ed1f3a410c1df80cb02c63d1c00a802918b2139c26790488197110482183ed200a004c823843109863f8c27683bf005231643ad8e0f209220142a485b3218e077c04ec9ab1ff901262299264802b317c4ce40138862136481f81711e8e130c80280eb008a01f43bd877d0f4e1f8c03383df20820ee400b90c109ce141c43e8fe2801b0a0c1448291206a2f44811400981d230ac04c400388721d52000c09d0002412480281cd002a41142df846f01c2002424288210f8a07cc0068fc7200a000c068819d0342049a004c015208a10e4004903e801b00548228001209240142df846f01c2011c0d580cb207e002444a80988013000c00a9045086210d4003d40f2085000e2a48003000e3ff40048f9d03424012004c0010012152400380db1ffa000c0ce9005033e3f1c08c815e800f00548228001209211bc0048359207a0d740ec9035000e3e7407b80f91e8e40dc8028bf70b7e0ea43e28af0800f00241ac903d06ba40d4000904903b20054822846f01c2001c81b80fd1e8e01a415d8382800f00241ac903d000241240ec8015208a038480285bf001a1f3a001d00500063e7400a904500024124237800901c216fc0e68049207a004c7f180cb207e001c000904909ce13cc9529040819710e444a89088093000482481cd002a41142df80031f3a03840f9800d800241240e68015208a16fc042846f01c21efc3e3884b104a165c44784850e961d343618435209629048218667057a00343c8806f2081000e00a904500024124237800901c203dc07c8f47206e401403485bf0006004c81e83a9126e051c3df4013839a195427380078b2a1fd43e381f2800700548228001209240142df80f701c23f8c6a387c30efe004a000c009002a41140708003200a047c000903f00923d1c22180450ef61df43c087b30f121f140038ffd019624244dd81f31f3a16e407c8c73206e15241d48187207a043c06640cb81960272003c001207e00540248f4708861dec4058007001241140688123033654940ea40cb800240fc00a80491e8e110c3bd880b000e4014004904501a206840658ffd2086048c0cd80898a9252fa024c0070002401400480d101ee3e7402481a103563ff47e381230336014c0a1817117390126000903f002a411407b8f9d087203f481b80090006401408f89090f0e1e3c3d98825113a412c024865506b22b5c7f18e391ff9012607e8049000f0674000903f002a41140038f47249e0272003c19d000240fc0048003200a047c00a904501c203f407b90371f3a10e4484878d0f1e1f14412889d2096194426f40018012000c802811f002a411407080891e8e03f407b8057206e3e740428001208e5434820806f08da001c0fb81711f8e06ec02380e7012e1e1c0a38791207a0ae4143904a83ef40140448f4700ae03dc7ce8001208e001ca8680fd00121bf437c80490c5227646978a4f0c720a8c3068a5506ce504a024d037200a40f41d791a4800f06740d081ab1ffa3f1c26c87d0800302247a380f71f3a03f481b80090006401408f8015208a038406885c1009206840658ffd2086039c235895906ba000400382cf206901260448f4701ee3e740048003200a047c00a9045059a1f1c41281f700920f0c1e29041208610d44a841f7802a411480280090006047c16687c10f1217040448f4701ee3e7407e903701c249dc04c81f7086a0f14821411f8396072481e80cd8caa3f8a024c0f71f3a002437c86ff019a3b64024804720463f1c08c8b7a811301e408f808902fd032e0d580ca831320c47fe4089a00a047c7f181c900f201a40048015208a0384a86904108da062407c903705261dfc0449035042a08d4045808720863ff40918c4a846b002403c90052a1a41040c480f9206e01a408f8fe303920054822846d01c20a4c3bf8089206a08d41ab903c852701e4009423580f24014a869041031203e481b8015208a11b403483a70ef6004a08fc0090006034408f830f02c107de00480cd0522408c0318d0283ab152419c40e780121bf437c86ff1db20a240fb40038012005482284e7000640fc0738f4718a21dec3c087850ffe1e9c3e288251bae410427f8511208e3f8c14989ab207a3ff40ea8123046a401219cd4bf208508d62e09527190a0674a92904281cf000c81f84e7002a411407080fd01ee039c81b8f9d200a4104042843909fe14448238fe30b8201ac0e484ab0f963f1c8258053046a1e2c3c687ab10761f144d5852b1a8e3ff4261819d0fa108d600486f9002a411476c890924da06740d0828305123ff446c903481cf000c81f80f71f3a012c00a90450872139c6eb8801101a1e2411a400389ce00548228003019211b423590412086543428890471fc6039c1e18009019a015c68140e781ce40120fbcc772069) (q (ReplayFast.packedGroup 6 0x476c81db200a08d48208257086210e421b9045208639140b18f4716262674824877b0f0242b42b087ff0f8a10ac0f9827d0cba0324458840909ce48a212bc04b03ee03f211ad005011e08647f1804b033a00342dc8001046a10c404c878d0f8a07cc0e681cb209240f47338c6a846b4014047804b033a00342dc8001046a02643c3878d10161f140f980c9039a072c824903d1bc6370c4ef904327be1f6211ac439086e096482242198432139c2769041001a012c0ce85b904ae026411a878c84af10dc3344219801a14845f7804b033a095c402878d0432242404c9041208a10c421b8259a0862734867800d00023b6471f849a84af067400685b9046b1f146a3900484330eec02585b91db21e7c20384030eb6411430580c908f6410c82590051a8e49dc3e187c105061eac3c48c551356026481b8ffd08620a2412b903483ef2674071924a83ab059c82341b9822a057a03fcf4700fe26744678a4522c23e720dac4351f3906be3ff87a70806005c0a5418f81e600fc4ce877d0f021e243e2809926e63254218855e828f01e40bf40899b96077c82180890b61004e7a380010efe004a088c2b101bd03b670c8dd6819b00042188439013f31fc7ce4013933a02047ce88cf148a46443a1400da00a03b4000809f02e23d1c07580cd207e011400680131bee14f40b38fe3039204448609041077601f4039877b0efa13cc3d9880b0fc6412424c843107c217dc01485b511de077c2a48ffd134a2f6c0d09043088e3e72088c09f002603b40b38fe30392003429e800102e23d1c066903f008a01a42908129208a3144039877b0efa1e9c3f1811100b23f0c63f815f0fa210c40828ffd0292021c38e814720861134469414790160ef440494bf07c20f7c3b485dd094a441418493ca822340fc82281af1f3903b604f81711e8e0034066903f033a03b48228111249e3e72088c19d000206cc0dc8ffd028e021c0e382a302e203cc0008f4700d2011462889bb0ef61e041d287c503e612043c882b105b60c0481b40ed801a027c00081711e8e03ac08880ed0372127c0a3c18f240503b6066903f013e05c47a38045033a03b2088c0cd207e027c0b88f47008a06740d980ed9f3a03b404c878b01ef1dfc8ab40ed800210c421b8b4318323914821400d813e033481f80131db2151c273817102ce40147a38fe301d6011407686c300fa03dc3bd87850f4e20944d581111ffa41140a3819d036a06cc91f8f9d206e00344464147814224aa07bc04501d6139c000807d0ef61df43c287a70fc6209443e801707c210c407b8111851e223c82440ed819a40fc04f801302e23d1c022900501d6059c7f1854709ce1484094807d0ef61df43d387e315de21f400b811107ae17dca2783e30862133424b882f208a2264844861c813f027c07683d7208e004c04f8921019a40fc82380ed0026027c62392b51db2040c58484a704422fa42f6902281db411c009809f256a004c066809f028e40fc8238f47008a0da41b7837111ae22343428f9d0c120a7c8c39037206a03b4159807d0f061db446782e2813f000485a81d52746027c50185b483ab41249d18735208e033481f90050b7a1f748f3841120810336066904103aa07dc8238219209213a4039421983ee004c0ea904705ca0334820807305d233642b541f7843207dc2298451003907de10c801303aa40140b38fe302e23d1c2a380cd208241144ff84f3209207dc5868029078e0f144778dad254d07de82281f70a8d08660b88f470026075480281671fc6151c066904107ea012482289ff09e641240fbc1f704b250fc36586c5206e412c165851d0e422c8a0fbc67d06ce50fc9eb8ab083ab0334820800109ce07540b88f4703ee059c8028fe313fe03da0fbc4e7019a41047a381f7208a07660ec8f4683ef075427380cd208240144ff847683ab139c0669041208e039c7a381d508620764822900508da254440f88030efe0cbc20141d988aa11047ce80152085075606690410026000459783c5208600543ad8f9d100a4a8c0d987c5200a06747fe81c7059a03de24c904481cf0184000808281c32b1435c904a819b01840098ed9233a03342468119215217945ae89010e420b9454540cd802601848ce83c307ee1a0c76c909a8027004c09e87da8027039c82080e10786136c26a8013208a051c7a380ef019a411c07b8fe31db216ec82490c32182103427381d51ffa26ac8638781133a0cd47ce9023011a143c32d41d580c2023c08b8c9281c3051c7a38013208a033482380e72082130c81f80e1030f31443c288250f021fe42958c8509ce19a20a3c001013d03f60b18f4681ef03348238013208a039c8208147209216ec09e816301fa3d1c07b91e4828f49c45ce87f081fb410c8248dd51ad2277445e40f7819a411c009904501ce410426184e70a2241242dd852b107630d480287c3039a0da457840e7819a411c009904501ee039c25780cd208e004c82284011fc6145c28d85850e621ca480285c117c230d46bf8cb706fa0c1c19140f781c2039c27380cd208e004c82284c30a56058c3fc8ba71e8d039e06690470026411403984e909da41247f181e3245240142e0898901ce16d42b880290e560c42073c3850b5d03862e0900481b711848ed915a819b036c21885370199036e009904509b240fc261853702e2) (ReplayFast.packedGroup 6 0xb600990470802032400685b9005a3f8c27680730a2e166c2d18d0d200a02747fe402d802a00340038095005a15e481f816300c23d1c821846701c611cc3418679251600a430580e0802b004c8238007207e03240008c7f1f3a00fc821843700963f8c0b18f470e12267400a877b09d2202c8248bdb200a078c0d2404b807e410c2398001019231fc7ce8007207e10dc02583bb0026411c00685b909da48ac40088050fc61fe41f080a10a5d00fe00080c918fe3e742008013208e00342dc80611fc613b401f8bdd200a027460f8ffc813b37a464a40618026411c003903f0192058c7a3899d0ef61ffc3f590490c56096201fc0c90026411c003903f001a16e4276922b100a431c3fc89ab0a5e3ff45f2811729b9001e006803f0af215bc04e904100c2001a04ec03f09b6032407e848c80c30324000803f060a3e74006856f0026411c2dc8473077e01847a381631fc613b480284030392039410c88051736068486387c51ffa0d24a368d0d06ee02060ee903c80c311cc0648001007e0c147ce8013208e00344ce80150f0a13a4412904901021724822403f8026411c064800d0b72000401f904100de02748228a991f3a0214030904308e6039c7a3899d01c600543bd878109ce13a427687c520923f8c0f190050ad632547fe808f01be399c158890b2079039e01f904100c2410c23980c9013a411454c8f9d0026411c00685b902c63f8c80284ed01ca086403981a124ea145c2d1812680c3004c04e904522463d1c0648a991f3a00fc8208061208e26743bd87810f4e1f143fc80e70986050c08a81171fc63ff427689aa81cf004c82380c9001a16e44d0852b1fc613a408a80e720910276009847f0bae0032040c00d0b7203bc0b381b5090900fe0099047019200342dc83c301fa00fc7a3848d02c6130c7f18913010217542958073106e23dc2cd87a71a1a0272040c03f1e8e0f0c0b180fd019212340068ed92182020450c8453215900fe07e80130192003401f9045254a4f4c24684d50102123c60183d6810301840008292807f02047ce803f01fa0f0c00685b9133a1e14412814b086210d48218093219e27340b88c6103661b1482541b388fe16e40008269206e0b2c50d80de82e3000423784712092412c2cd859f17d6104a0a5c99d0f0a20943c087c501c6032400685b9090a11bc23590492086039ea9282571ff902060648a99208a039c7a380ef02ce207c3bf83350102408c8b088ce81fb0f0c0008105022a045c7f18ffd039e03f47ce891302961ec4412828f02cf032454c9045000231fc00685b901de010a07ec3c300b304547f181171ffa073c082800d0b72244c0a587ab0f86095a009c0c9001a3b64009805901fa40fc03084d9078612348ce8b2f023215e434189b3218617945ae40fd82ce00340b88f4700b23e7401f80e30b7203f482285cd0b96401482481cd0366410c23a83bd086e07647fe81d515e207fc07b880e83ff0e9482180c91db2106c2a48d0d03ba40f41d49037247e2e4a0eac0e303a907660d086a481fb004c0b88f4701fa11bc23590491836410a0b3c167208606ce009800d0a7647920b3c167208a0a0c00681711e8e01647ce803f0b7225620b3c001001a3b645e1926a80b3000400680c91db23f0c63f868700b249ac8224059801a00040648c7f0af23f0c009847f00b214cc26c8d9e80b311fc0068001019231fc2bc8fc3002605c47a38059207e476c07e846f021f306c8244059821e016400983c3038242a2087c00d0002032463f85791f863b648fa4013801a05c47a385b92082043c822846d01de03f481f84d902ce10c42428013103d059e07e903f01de032400685b900024a8c5978f9d078a144a087d041001a03240b885cb2092043c81f84d902ce3f8c27981d91bcd043e00690050b9641240b88f4701d64104022807d08fa1dea07ec0c9001a16e40668c51231e225a064c00d0b7206740648f9d036640147fe81c701fa40fc087904501e607cc3e1877f18a23d1c0ff8171208d07fe006810f0af614842eb410f81fa40fc0648f9d200a06cc7fe81c7001a06742dc810f1e8e03ac0ea81f2821f03247ce81b31ffa01640ce800d00023b640b8904702c63f8c08780b7296e126a087c10f0b723b642238459208642b4824854b09d611d40e940fd81923e7480281b31ffa071c02c819d001a000407e8455057607fc148d1231e8d07fe2dc80eb03e61f0c3e2877f03fe0cd481141ff941a115476c81ff053a0a9481b903517ba2fda07ec00101fa0a3e48b8f4681fb03247ce900503663ff40e3800d0b72067482280f303e61f0c3bf80011db20cd481191910515010e218844b00861212064c00d033a16e4064903f01fa3d1c802828f208a063e071899d031e1e0482487c51c250a3e1478ffd200a03f47a380c9207e00342bd80011db20b3c82384d924d6114c14883f4859f023c071819d0b7200044ce877d0f021e243e281f30dc2072c824903d1b86270481a89af206d0aee2bd82938a6a0a46966849a851f0254006857b2b1908660e48d4709da06bc3df40fd8192039c81f40c98192039480240c9801a032482380fd1fc605c40ce85b91e8e40146a381d581ee1f0a07ec1d5019308647f180c901fa09667fe800d0b7226743c087c504af32548024235a19e1452064c2191fc60f540ce800d0b72))))) (q (q (q (ReplayFast.packedGroup 6 0x11b40a1413181d2001c7e3804709fe141c8248fe30236041c3d487892272242404c8133207e10c42618057240d026e361904501d2001c7e38047026241048f29043086a11ac04c87870f1e202c41284890296543404d414b8b7247948219045207e52fc2a481470137026c8244147a6a233942d841318d8641140038fc7008e11b4098903f028710e40044131824e04be0008916824f1b0c82280e9000e3f1c0238f47249e40fc4ce81f70ef61e1421884350f66209482180db23ca4104236848b0b72049c8248dcb281e3ff42a487332009049e44790048237001c7e384e70a0e319c7f140fd9e8e408c81b82531065036e1e284e7000e3f1c06d8c1b0a0e41247f181d7161e1ea486387890f0226747a38057200a14dca4d948a81b7036c82280e78882014c80240db81ce3d1c29b80da81cf410427380e71fc6140c076d049200a001c7e381ab0b7e063a073c9ff2009036e9898f9d078a410423684e7000e3f1c02b83f70862036c8239005291645c44a840e1800e05ea06dc0071f8e05ac8028fe3291607240d78786810b52c44ee4049800e3f1c0d5804708fe3f8c08381c90102139c04287a10266130c0248431291652043c385b90a46202c8238547029a2f6c82093d7082101267f180810392001c7e380cd207e10dca4085b9009103362738fe3000e4a940bd904109de2ee2042c0071f8e06ac07280010f161f0ca458d4708620332040c0071f8e041c0d5804717021ea486391390d5a04c202cc431000e3f1c20a8441088e032481f8f9d0f161e343c4808501ca1eac3e280811ffa01640b591e51fc6139c5c04081800e3f1c290847f021232544de8b99135607a202cc0071f8e01640ef85611622139c2818b811fc50166820806f000e3f1c000904917ba07340258793161e0ac47f181db1c89014e82080011db2014c0408f4709de126c24c904900b23e7402880b7296e4a12040c0532082001c7e3800101d6036c3bd87810ffe1f14040819d03563e7405a84191532538c0128561207e10a48248bdd07762a0c2018fe309ce076c9a98e4504f222c2040c00101c240fc073849d029e412c36982dd013a40dc72280610101039e2dc85cb03e6073482440e180020f1439b8499209216e470940db81d6001c52e8fc680a7001c7e380531e8e010407589b100a63d1c07580071f8e3ff40e3819f000207cc066c5b90931014e7fe8007000212642e680531f3a01440de80b480cf001c7e3819f0212411c03391fd1e8e01fc81f40c9800e3f1c21884470143522c7ce409f800e3f1c3db91e0813b0b2c16b903700c240f203fc3c500ae525a033c0071f8e071c166904501d613e481f90a30a9220c2030c0f1236d01662dc9005010a11e403780071f8e00040e680e5035648040f982b10f8639143d581db1fc613cc5874053800e3f1c2dc9005192a1f043da91e0809f1fac6dd91fc809713a427981e9208d011698c90b314d50036952800c807f10c421a83f700ba3e7200ac0071f8e078c0ef8fe3200a3ff40cf8d46801b16e482280071f8e40fc0068015038a00fc7a38c5101de1e043e2804508de41240ef90051ffa067c0f94045a08a3d1c6288785104a16e40099043112e10c450d90ce807f071481f85b9208a001c7e391e52086022c2358433200a05ac07994811fc63e740358751033a15ec6a39201163e1f043e3880d104a202424486490d221b0c51a904a802b003481f85b9208a401400a8f47002619a200ad1e503d240fc8229043086611ac04580f30b72001c7e3800100d60724a408f9d011a1d440ce81112401004e628918f190900360038fc7207e41140009047001a3f8c08390050baa072468c81ab033e3e747fe81df250e175a006c2d30baa401481f9047000e3f1c2648181001a1d044ed8a6f0c7e044c6e98a68801b078c0038fc7000206ac0cf8f9d1ffa014405a92870c56036a003c0152082001c009800d1db2012c03080451fc604540b1803f1e8d012e00a90410026411c00685b90f021fe402590c109ce14bc0038013019201147f1800d002a41048608d270a220454a6e8be50af21742025c0152082001c00980c9001a0f349968df6808b00548208007207e03240258037022e3ff40278f47008a01fc3bd87a7122626aa027c04b022e3ff40098007006e00d400a9041207e411c0648ed9200a014c82280cd01e6016493484132096182c3f686c5025e408c40f804f0bf21eac3fd886907ca26ac292864280b3012c029800d0026401482280f3022e3ff40e790470b72139c47e89aa80a7000400680130096046c0648119006e00840178035028a00548208ed921824294206805927a62d5c93385191f3a2f5c0898d9527be168c7e18c7f04e231f2025c145002a410400380130192003476c804b1e8e014c0a180618aee349c26e86f70dfe0c7a025c013028d00fe064899d02be3e72016c04518c900560038013208e032400685b9002a130c2bb84dd023600b47f184ed134220dc3ff87a715061d6c4d5904909fa410a016c00d002a001c0098b9d098640fc06485b9000227748028ffd02c63d1c02280eb00fa1df43c087e30f8a019c64a8431013d0056064802d1f3a00540dc8fe2802b004c82384ed00e6004c82384ed028a005400080c9005a3e747e186870802001c81f800d1db2145c2cd85a310da42b47fe80ed2089) (q (ReplayFast.packedGroup 6 0xffa00cc0671f3a000476c93930b320ffc52c400f80ce3e740498001001e41240ef80df00320674a928035004200dc09180b5016610bc95c844f04e2277c16493e71c5d00660429045208e019c7ce800f20921584a08903f000e3f1c264804d03be000404980df012a3f8c08391fd0f3a1e943ea87ff0ffa1e7c82090cf040610c41ef80190c920ac413e826f20690256007904900ce3e743158ac100ce3e7400790490c5640142b0811d282240fc0ef80010126037c0429045208e014404a8431089e0274217827d015e277c1c0409d800e3f1c264804d07720f2c1ef90410ff6207c4a8409580ce3e740289047010a41140079049200a17042b0811d282240fc0038fc70992077c04980011246109c6f1842b077241044bb80c10606139c2db400f810a41140338f9d208e10540038fc70b7602540719005039a02f407981f30f861eac3f98fe303b60474007903f0896024c00080df013a10a2007c0f30b7607340f987c30f421efc04980071f8e00048fe800b001e04444f040e3810a41140338f9d033a105404a9285089a456c343801c812b3d1c077807a810b019c7ce80011db2111c04a855b010a067405a94e3004a0ffc2144085812a158c76c800100ce3e740429049088e411c0718151250a2a648028f47162640fa071c0950ab6001c987800100ce3e7422390471f8e391407180b529c62a643268025207e2f9421484c911ce29ba071c0951db200040338f9d010a41242239047012610540c99005039a02f4214809d1e8e03ac03d409d8c920ac4028892300760a0c13981fd04ee40d4135864b013902f62de80071f8e0ee41e283cb207e410426484e90181025676c800100ce3e740429049088e411c0038fc72822433c213903f20820ee480284c918b1021622380930ac2077c39b8ccb004a17cc05b867b175e42b418185b280cf411c0038fc700020254023900501ca06ac05e80032092019c7fe856103be428c722903f099202147f1810717b21b942dc8431297a372c3948dea810b15843158085085609f494694bd10820562033d005000e3f1c0d58003208e04240e3809f0f4247f4033903f0f82428c3da8e34817b105407180071f8e011c82380011db203940e681ab0b7a488400181f3086201fc3e1903f10061fac05e904081c73d1c071807a817b0f2c86780bd093503b686783cb18ba02f624c9455145901ee8239043000e3f1c7a3804100f641142dd807d0ef61ffc05e903f09921fac0c39040817b411c03d90450b763d1c23780071f8e010403e8785104a1214218877b0f4e1fcc7f187810ff23184361809300d20004a078549261e026c06f82b11c4a3ff408e83f52b6a04c44649041191613a4297409b800e3f1c0ed8189200901ee000807b09323b6414a407b800e3f1c7a3804100f610c42238f9d036207da03dc5b9208e001c7e38f470082026c03d877b0f021ffc3d387f90fe63f8c05e903f09921fac29585312082139c8678549000a4d4c7fe825f200902f600383c52146090498780bd28aa22ec2f383f4817b00045f8409b9e8e001c00080bd21464c3c04d8bf0817b16e482380071f8e010481f84c900fa1dec3c087ff0ff21fac295904109ce479204dc3c528aa22ec1fa85fd1489005e62f807c8013000c14880270006001c7e380470002038c0fb899d111a10c43bd877d0f020a0c3ff87b322721f140049037002e3ff4a4284c312ca08dc04d8b170da60bfc0e283a503e2401204dc5ff000e3f1c084800101da2c04162866b1c8a07140c24017a06e0a0c0318027000e3f1c04d80bd209603b429a904126aa0ee400b949107f903b682585fd0782090482180ed20820f0c5a790a881db0efc9aa40bd80021b4c17f9389074a16e405e9004813740dc1418063000e3f1c1198b01041217fc2fe9257000e3f1c0828107166a3f8c33581db162d002614180630285000e0938f470006001c7e3800902123ff4822804703ee10c421a9043078a1cdc0764009800600240038fc7008e026c1e281271e8e07dc4ce888d08621df489c81330986489c07e41438512461481a40fd8506025400080fd03460a32098c431054603a41fa91e50906018c2738c8b0a5d049e097800281d30f14a4a90ce8137000c0038fc7008e4114821843503ee04bc7a3409980d6001c7e380470002026444f81d10562189481e4089800640140b58fe3039241140038fc72a1a04c482491e50b7e410c21a94808007411481f89090f0e202c9278f470872001c7e38047012a026c8238003098603a48208131001a4794039904308c252fc69d8a430b0e06ec044904881d324243c587fb100610e40a183bb175a18bc1f0400392121e2c3d080e9008e000c00b8132813724243c587a101d213248fe80170005002682280e9000e3f1c023809b208e002481f84c91212000c3c58017195900263619045000e3f1c0238127208610d42358008824f049c1e1809b208e1b0c82280071f8e011c0a590490b7611bc0048c6108623d1c86780572929052e093809b000e1d140bd41278136411c3619045000e3f1c023904108da002421a9043078a401423680071f8e011c0048435208610c407485c1045220843e281f3192a07347fe87372091026e361904501d2001c7e38047024e026c27381312082050c81f80db200a05ac8218fe3086a2e0494c80988287) (ReplayFast.packedGroup 6 0x2c00c84370dc900f600790430116002481e81cb058600747a380071f8e32bc7ce80e5086e00b662d8792803b01a4075912b0059002600680070302001c7e3800d208e002481f84c92092003c8218001003a412c5d289df1f3a023c21b86e502123ff200ec0071f8e002481f804d20920794000801d16d640d4006800f20860afc01e89c1011e02347fe81bb02d23e744578437113d00f681b9035001e410c327868b000e3f1c823903f09921b1c1518e4d09ca4f1c6a84009803a0a4407580071f8e010482481e5000200745b58c650efa1e2401e8f9d0356025c004828c807b1dec3ea81e500022dac81a800f011a28344ef862505064f7c158826c803b00348239049001e410c0038fc70002411400180f30b823e7404689df209600747a3804100263194630903f0ef61e14364805d0faa209481b8043016e4e1402d8283206a408c10089be803b00348239045000241240018f9d011a277c82580f30b820074820800f20860efc36293551006207c114401d800202344ef904b03ca003c821801d01be2dac15882c9206a40dc07a86c9104600f4435903f0d3e0f0c9114053a4e205ea00ec00f00022e940f28b6b27bd00666578f9c801b41240038fc70002014c02c8f47008203ac03e877d0f1200342e5849908621154050400d800e3f1c82480591e8e0104075807d0ef61ecc006904100063e7400e8fe30392006403f401da092014c0018f9d00ba023400e8073001a4104007904308e60efc0038fc700b23d1c02080eb00fa1dec3ff84050e3201bc290808b00023b640f1807f038e047c0e58ffd207a04749a989df067e412c1e48613007607f43b4810b021a20d4256407f811a003c821847300de022c00081110f21016609780528007001c7e381ab0005014e02980e501d6299c7ce4053801e410c006904108e60efc00e903f00fe014c3e087a90efa001c7e3804d00de022c000807d1e8e08343c982b102d63f8c083814900b2023406f862503be40f47fe837722c50166000801d00b2001c7e3903f009a003c821800d208211cc1df807f00a61df403e8f4702d63f8c24c849f0cfe10c47ce8467035601242c088c7013101660079043001a410423983bf003a40fc03f8053103a1df402c840500de022c822844301e610cc11e8f4704ca1b0c30580071f8e0134007904305621a5482586bb0d7e192401485f717a501fe81f800f208600348208473000e3f1c2dc85cb208a03cc2198013090a3d1c40e88210f121f14a458f9d0ea206740b58d471fc5016600e800f2086003482083bf08e62004401881f00a616e42e5904501e610cc24240538fc620340038fc7009a003c821800100b2411424c843100a6106a02cc7e3101a10cca5f805387c215242fb80290b5d00760069041001e410c0038fc709ce140c3ad80871fc500660ef82de801b0004003801909fe543486083cd003a221c006401da6a24f5c00e84ff21820f340128001000e0064a8685471c7a2f1c3f885b1016a05dc0ef8f9d02d2022200ec4ff2182000400380192a1a003c76c84610966003400e85730fe255ca00ec461218200948ed8db90165006627f85cb0932127c8609351028e15cc6e793d70a8d003e007801900fe043a00cc01d1f3a40140038fc70356000c00c903f009a003c029843100b207dc7a3407fa00a073400e8f9d000e3f1c0d5800301ca003c00091e509ce141c08d8fe30f5212ac3c485b90192126203dc06b00d23f8c033c16b1e8d007600e807f208a401400c903f001e001c7e3807b00ce139c27f850320823f8c236922b010f43245c0406780ce01ec00780071db202547a392851246021c2e381bd07fe08e2043c0951e8e248c1419285033a014403f904508da01bc03d900501e6001c7e38dcb1ffa06f40438109038e15d42d8842b03ca40f43d690350cce4e14825903705861b24173409580fe411400c903f00f640140038fc718a21dec3d980950b72372c16f409580fe411400c903f18a21e043e2846d00de01ec80280f30126001c7e38001002a037c15880951ffa158439b85b7085600941e98303175e02da04ac087038e067c45c407ba00a01fc82280f3000e3f1c82481cd0b7e47243df807b00ce006481f87c30efe31447a388032092012c6eb4085a50a52dc491407fa00a003c0008ed901da014a03dc4e7003240fc00787ff0f4e375c82084ff02364122033d1e5208100660038fc700323e74033800303564012033c00f00323e7406d91e501cd006602e8001089602d4a0885750002112c9c983c5010a10a2007c00700ce3e7403d805100fe003c81f844b01d1003e04a807f00ce3e7403d8051003241240078ffd208e001c7e38001016a111c2258b29208a40fc2dd84c9013e14ac29884e70e6a003404e8528813f001c7e38109107244e48fe809d833e401203fc0671f3a01ec02880192092411c0038fc700024104274807f016a10c4223844b208a40fc6eb87f709e101fe00c9049208e41042748bdd00f6001c7e3800f1ffa04240338f9d033a013c81f844b00fe41142dd84e303a501ee00c9049082a3d1c03d80eb2009006600c80671f3a0076227844d003900660038fc7001e3ff40338f9d0032009402884271e8e152441890048033006481f80671f3a000405a8095833a40140038fc7208e003c7fe810923fa1e8404f40859db2))) (q (ReplayFast.packedGroup 6 0x4402482af055202a41388e271ce61b6a024c0450cfe15cc3a486f10cb24b3449e854f09ae34a40248271053a2472024c0110de624f433f82ab06be02a421e8806808b012433f85730ac2012c3a486f300222d641b0836516d602a42498044800b0014000404b8092107c2b080930cfe00d4010831713ae2d641b28b6b15d602a41578573259a53d2024c5731a0e153c03685730cfe355a022c67f05560abc49c82751191002e0df8d1301f6002a021c5e7194608ac1168c83084a00ea020c271070e0d8a01fc57323b900f625280ce805b08ec000401d9262233a00cd1230089005e5fd8234802b4faca308db100c6481a009caeb2631003e2ba891a801b1314acd4005800a363a004c59d064a0b5c3b1400786be0e240cd40058c1e2b52000c0012009000e3ae8ab88003000400281cd0012411400180f30b7e3e74009903f000e10c4951819d03e61f0c00b8009208a000c7ce8013207e000400384312546017405b800f20860f0c01f8e3307f1001e00480031f3a001c0348a66800f001400490450b7e03cc007904308ea073404580071f8e00340d69200801b00240018f9d002640fc02e808d1db200347f18015002e006482582b9003a40da00bd041001e410c1df877f1006002482280f3000e3f1c71b801714ba3d1a00cc3c32152430439686190a1a340c38040158012000c7ce8013207e01740468005208a16fc07981cd0b0a003c82180071f8e00043e1881f03e607e485d819d033e0b6c05983051ffa40dc14c829f023a277418e941d0ac900361588009000a41142df80f3039a000400a903700321b0c00687ab0f861f4c0fc400d800e3f1c0838013207e0034002401d8012000c7ce8013207e017476c82bf206a11749c24019800e3f1c0838013207e002400290450b7e03cc007904308ea006200ac0071f8e041c009903f000a002482285bf01e6003c8218475002a0066244881f0f56003200ac0090685004e00480031f3a001482285bf001e410c0098a66801711645e193148013002c004903f001e410c0028475039a022c00a8f9d003a00647a3806901ee1e5200cc015003100760758a66802b00540058009207e003c821800508ea073404580071f8e039421b807b005900560079043001240fc00280071f8e411c26480151ffa00742a480e103b604744ee8c49000a411c2de85851a962f542e8401da08e001c7e3800f20860014004903f002a3ff40458475039a002c00e8f47077a000476c80e1008227d4426880d0079010676c84e709d24d4c82090c108220f34519403d883610c421b8499093602147ce40158212067c2a591fd29061cca005c0010016139c00a8f47002e2c5482040178096001200ac00900f2002c27382b1000e40fc0028001002e4104860803301be00540bb4017800e3f1c02680bf00fa1dec158800f208611d4000840125162a0c3058fe3007a40dc00a860d0da61afc48a8028802b003c82181db117a026a005c0bf000e3f1c004903f009a003c82180151fc6002c7a380410086005c82040438a0e01ca020c0070301002e00a8fe3000e3f1c02081091ffa076c0054041802a3f8c01e90372166408c06280bf001240fc00281cd001e410c0038fc70002010481a82bd057e080481e904b0ed6489447c87c5011e02342dc8bc103e5010600a8fe3007a40dc1588009207e00140038fc70122010482582c3207a078444290410086013c0b590468087001c7e3819d035631c47ce4041801e410c0028475000e3f1c58b88f903b616e47fe819f043d00f600082b705660ae481e9035209602449124015800e3f1c5c080151e8e020400c4015a18e1e0405f800922ae40fa005c08f00020442004c009208e00547fe808f0016076c033800f208600140038fc7000201a402080eb00fa1dec0888b24801700140038fc71fc600f47a3804101d601f43bd87a71506002a01ec0151ffa0024823800f208601247ce8a9908aa06dc06680730a6e14ec1fa92cd092d00560049047000a003c82180071f8e04242a588310e663d1c3db87ab02d63f8c006d49900172e0420e90408013002400281cd000e3f1c2de8291008231948b295268013001c7e3819d03562a647ce4005a09200340079043001211cc8209047000e3f1c029903f099203840f185112432430439f8037282e355400281608013002c8258009207a072c00690472092003c821808b000e3f1c00080511e8e01040758c6500861df43c082b7057a1e243e290371c4e00f400a81df1f3a17047fe8299208a067c27c8a0d207d0146005904b001240f40069049000e000402d806100a20af402c8e2680c30034824806f208201ac7f18511208e001c7e39271218240fca0b84c912f1016e824800d000e03cc07280f1208a3e7481b808d162e01660f1817a80a3002c8258009207a072c0079043011600043c987910f121efc01e8f9d00a2020a01ec1cb000e3f1c0d58003173e01840f88283206e0e9462a400b801240f40e5800f2086022c0038fc70586002c81f803d1f3a011c07280030522010e034912b18c900f6005903f001240f4161800d208e412400380011db2014c820806f007a41145068455178642b424c403d8396003c821808b000203cc2e08b31240220940ce80432545002e004903d0586072c0069047001e410c04580071f8e132400e8f47007a) (q (ReplayFast.packedGroup 6 0x584ab240838dea0f44042407d86aa05dc07f934517e24ca411140678b3a2a6c0068765153e01dc19286f7126a07748ae93530ade159455b839b1c8a03fcab2400d8106021c0338ab7035232242b7859d00ee0ad41e8886f00ea4efc40c8b171c56003437886f7096221e42a285f500f9003604183d110de0034381871f0e0100362b78087010616742b2865d00ce2adc0d48c89277e206458b8e2b00ee0ad41e880751792150422d800c810f15bc2ce807701060ad41e88a9b064a1d9437b893506b60f040fa800c81072adc03a859d0ade020c4a080850dee1bb4222408580121aec192408380ce15bc2ce8bc9010a020c0f6408580ea16742b786f70aca02060408428810716743b18009064a077453f86ba810315046fb40678d2615bc2ce8bc900120c940338565126a341453f89b90cba0a2c90187050445019e0ca86f1064a00242ce856f0ad2019c4dc865d051501f64b0800c80cf1674471894103d9016e2b7859d0a8a174202ac68f0e29012e25892fe80931c1433e8a2d000d008e1d686d8800f016c0898705000e19f437a86030046150474386012b6a01fc11794b70092151455540079d0e19f40118541000e180403f95b50092008c2a08e870cfa001c025854525fe1c14380830f06a9012e33e80070c023a1c011854100fe0fdc1e190d72b6a180c97f853b0a8a0154025870500ce1d8c380806529ba05dc117830f00b61c140b0818b28de108472c40678cfa001c3008e870046150430192ff0a763a1c86b80550e0a2d84a6e81770caa1c02003c0230a823a1c33e85eb000e1e64033857b18f208ba033c5eb0046001caba80498a823a1c33e87990e0a45cc46d40078bd61bf402d867d0042001c304822d16c2304a003c67d0e0a0a2c01185450bca3a1c0318c8b00ba17a42a08b2f004217ac37e805500b619f40338ae30092001c0414067804615142f28e8700c6322c02e85e90a822cbc2f580550cfa019c042817680cf3a1c0318c8b00ba17a40118541165e00842f2867d25fe151402a804b0e0a05b403e85d30dbe0d54108849114aa019c0ee8bd480fb008c33e88e4804719f403e807f0dea1ce433e807d00fe012c01285e50ba2008c2bb857b0baa015474380811916326c54c8b2f02f202164ee80839386336a040c67d00fa01fc02586fd0ba20084011857b00b608b4609407f966e180a03ece870cfa012c2e885770af6260c02a87050f3201f4300807f0cfa01f43008e87009617442bb90d7130615eca3387391682379c37c8b6313ba21dc1b0407f87ee56d41178de702f2060403f8355066e0cac1e4407d80aa012c2e8857b0aee3a1c33e8799130617ac2f2805b0baa01f40bc822f2aea01fe9d78bb3244a4b0a03ec87329ba00bcaba8bb325860c3455c405580963a1c33e870500aa180c64d86fd0dea015c93085771a69015633e90b300aa1b7c24a808280df2a9453c8a1d150e297c3298a268097012c04080270cfa01bc2db8aeb0db21b7c03cc4951a4901be025805b0cfa077c0f285a500de01f45588aad194101be382867d215a1b7a025c081004e19f4025806f00f22ed48f38abf0b961b7a03cc04b0cfa016c040806f00fe2afc2db84210db101be02580872b35012e03c808100de2b4c013805b0cfa16dc4ef81df08423284025836280df1c1433e8285004e01bc0428748810f4b342bd8a0f0cfa4b342e486df1cc6322c02d804b004e0bdc4cb89df03be0d8a042c05b0cfa17241da80030db502062d0805b004e02040428e850cfa1c1485640858e5a28ec2f28ca11d0e19f48fd93c112322a4a040c5a30cfa2bac04084950dbd02062d18aeb16c23a1c33e870501be10ec3a482d10b921b6a03fc705288a171c3a440798cfa01e203ec5c916a901ee6ff86d680f31c14731874880df16944cb406b8cfa1b62034c0d70d81016e3828c2100b5019e12a8b0880c3449c8c294f080b7016c2f38c810cfa1c14a7586010db21b7c24a806105164b342bb83b51bce1e5c91285cd02f1018633e85e70c024b342bd856f281e328c507405b8bce1c1402d94511c7e503a02dd4eb0cfa179c3388297123d014e1c483b4809f034c06880a313dd01165738af306f22cca008c0110ae63924022404d8e0a24ea025c209009101162b992cd0ae619fc022804f0096107c036842f1199012e025867f0ae60132025c5730cfe4bc402280530926012c02cc43d06bd012e022804f0cfe00440258a0e80a719fc2b98465008a0044027804b2332117a028c7490de60d7a027c67f0ae6108c25486d119fe3404924866f06f6065c37d86a9199e39cc2b280a307b5013600f93b707f5012e0ca88d516f10116022842300961584036404b8cfe00440228423009209ec10b8215006a4394048857300da01340258e57091e2d942cf8d81237e389c5f1899701f224e49528629040a1c841d1816102260d5410e8a4505f62b9a026c67f0b5639cc36b875d06c1012e0088045084619fc20f806d0092012c36f8ab1042e0854011857316b22eac2da80f911d2070449c404b80220114211867f00da012413d821501222d647394049850251aca9b40458cfe15cc3a4867f0ae61bc42348045291e124c5d58e270db10116378857308d201142498bab1c4e089a022c6f10cb24a9c008835b0ae619fc22f80f91c39004633f8573008a135c9668749127a) (ReplayFast.packedGroup 6 0x1bb41da8def016a1d9469685750e3e0bbc20b40b58b56265a040cd8f163a02042c38cd3005a2c62059c61120dd029606e8389031a014c0de81bf116e40741b1409b871627ec13c88b3176202941b181df0605026648c8ada81271904003408d8cee044a035c55500d9015e024809900c9013688e8557146d00ee833901107524162017c5af11de4eea00bc03b0cf6005c60e89e2802f00ec5be803b0cf6307429b87070e5212bc01d86e7218a005c2b889271776188a00bc03b005e09e433d8729138a03641ce91eb18da005c4b8403bab92044c8878aab22120e2c2d68def199100de47d802d12bd00be0178037061e00ec5f9840b0e6212bc38390c5248653d418d84e080772fcc383941f218500be01d802f0a6e443c0ad830f0e6212bc383930309ba04fc3a38a6d179a02349c88136807700bc5f9853702b600dc604895d136a0f0c09b803b00ae05e2017c53702b612bc3438a5724160fbc536830f0e6212bc26c851b0786430c2578707005e2a5a01bc30f27f6056c29b8724806b2bcc4f281ef164100be01b802f006a04dc86b8c9d00d601340b98092809b12ec1898035009901ae010802f006a01aa049c037004207040ae404d809a2b42035c70507d217f446140138026169c51b401381261a8c035867d0166026c009810101f602d405b8063224e1f941f983f6816b1c14603822b0bfa0c3c53940138d460e8400986a3012601ac05a80b3016f2dbc55d801b167d02d61d0870500c617f498c894515d60fcc89240b398ea503c5db406b99360e7c3518b6f016619f41d0839900d62bac4e7948880d71a8c1cf8b6f016601ac98c40b384964e2c1a3406b816e52240ad86a3016602d4663872b16de01ac001838c80d71a8c04d810100d502de37e9450816b026c07d810116de19f41cf939b1ba628c43958c0711a208b4187839929fa0cb41a5816d02b902ce3518b6f21522acc86140938d460e7c1d08e730126228498c89970fbd02be1b48cf2815b1ca459587670d6a287a050c4e711d6163405040a38e5644741cc9099146e077c56c87608143161c544409f85da1abc36c409d86d230d201cc33d0071026e1d0839f01bd0266160801a80873204021405996b6016204bc7770535025608c94dc812719d4515408d89720f3a03bcd070639016e06889d080171794382868502aa01fc6488ac9061e0ec2003c0930c360234003805b0af6240c2f893310f76002a02dc0071616024c0398acd0c3602343818aff0dc6025c02d9169115a21741b4836f15d22ad41a98a8d191a513457c8af70546271ca83405b800e02341ba88532b322ba2003c0930c3602340038ae51682177a003c095160a0234381861b01322bdc5668029012601cc03b8b030bc6026c02d800715fa1a34329409b80522b3404680771606025458285e3012601cc38e83070e06186c04c8af715fe006c7198a5115f22bf44bd8b750946497a04ac61b012a00a204cc0ad202e021a04bc08d289229da049c08d14e249f4574408f869e021a046cacd011a024c0438b09011e20b40898c450bce018c04b89d906e62ad41158c830e1d025e5848093010e044c04acacd069e0cca049c1031611023e5848a7713a62b34081808714c60c2a046c36915d1005616a833d224e1a1448c801480ef2b341b48e1715d1019e33e80771476019c1f5801481172cf47264089810e0224661808d054625541b88a23011604f409a813b1c0e32c43828da516a61a141a7828b25fe4c4465e8cb70cb2023a045c2a306e2288c65887051b4a2d4c342834f051632f4a1a808a811f438c65a408da02e1a6a045ccb521c632da044c0870cfa02246d2836906e22d4c6548a23183a405c00a807c8113019434d40878172327c67880871b0e0d4c0444087810e327c678898d02260bcc340827901160c54717408b99ae241c95c4089a89a021e26080871972327ca248cf0810f02242c28dd91b0e30dc1b88a4d010e4cc46ba4087810e25b2044cc371b9a37646c38029011235d4045853f265e0b4c2bd87030e92002c0ca818d0b6e084c22995e08117022c1ba8c9f19e23764acc8d86811735340448d750af6327c6788dd91b0e1c0c61b896d131a00a488988a70fce210c045812916360dbc10d8b8d13f232346c18d3d02a635ac2688545072d022ea1a81bd126635aa044c5b9193e33c46ec8d870e060a8c6dc8acb011602245468d4c811725b438b8c37054650ec2e1836f06ea215c5c6908f25c61d3c4928d828113148c93e8072810f1634039858526fa28e2042c2971a41008e6888b5b0045020e2f38c8119460d3c46485cf190502064158ce080fb4ebc48392c280f3079c47f407799420cf416a40758e422444302407185da2412021c0430bc1019e16a9460801b0bcc1038cd08013167400480710226003402d807715550036a1a80090b3a15bc5e48067001a3754a8e848d29ba437a033c56f0b3a2f240048e1b0d6e01c468e807527fe4efc2a08ab7001a15a42b281dd06b61bc406f8b1701f60654a6e82a70d1100360048ab70b3a01c4393800d0de21bfc14a8c68801b002470d86b70b3a01c468e8075277e24d40ee812b0ede0202004c05b0ade20640338ab7277e01e455b856f128e003403b859d0106002437b872b0aca24d49a9807c80134efc55b856f128e003403b859d0012037c07f8aa7144a)))) (q (q (ReplayFast.packedGroup 6 0x180c4ab802b0032244437c87210e5e0d54000811316b60eb449688cf04b6448c8078d7c8033005c01589570d0a180c009800d00920a0c3778037022600ec02389190072012c97780850032022c1af836305da1be49a9873b0e7205cc8b780490226012c036805f14b61b540ce951d009a082c79c80e904ba3c84797942b1e55017e02481130096018caba404b86aa151c17284f71b1d011e342807f0c060214445403b801a00dc342801700fe255c301801300921de455c803b008e0e8c11280710f5e1b72023c0d50047340c011403b8ef2012401c849913e500de00b89570d0a004c0248705061e00dc01d8919078e0f244ba921b066201942a38df702f500ee18782610d0a01fc4ab86030e0a2a4401d83650322049408e811713d201a417a890f0e220aaa01dc685010a180a01bc30f0d0a005c3018013010a0d7a015c155005609341878ace80571a1403f895702aa00ac9b2820f06be222c1e1818a80571a14301802b12ae0554024870504c20c3c397935d0d7a0c6c480812502420d848a893d702f9009e5128076803b01cc2c68d9c802f179400986fd1a222d6c02486850e0a51bc55886d915d60eb430484511685004e0aa800d00921a14382809f002651bc0898047003a1bec2ec86fd0dea17a42f28b5b04a2012c34580270ec60e743ba8aeb21864c6406080fb055e0aac548835b002e00dc6de84d300de0d545038081000100de02487710b05005e00b851f0b0604540dd402796b61c14a378685013e05540248b5904862bac2d893190182005c22b8583055e08b4216401d808e003400981130d0a027c024895700be0c84122943f0cae00dc01386ab048637bc57580190182007401d4027804e29f201bc013001a0c84a1f8729048a1a1404f8155049201fc4ab87050ec64ffc6c7803701c62bac6ee9319079203ec1ab82aa80bf011c089804900d60e742d8800d0226011c035839d0d0a01fc4ab86030e0a51bc04f815500924ffc02f875f01b24a0c22893c301be03ec15583570e0212d493040d98226011c035839d13e1017e854805e80d7255c3428603013e003402487ef00d61d8c8fb805e80d737bc342807f0c0601246398c9719be0d8c01c82971541011e382946f00d603ac06c804681d71c14a3786fd0dea03ac1b085570ec503ae34286f50dfa2d6c02585e50bd21bec528839d00062bac557931903322a44367404b8db21d84732875e808f004c342809f02aa09244ab80470d56189a023c9570d0a180c03f8013013e0554382946f0ae629441248bed00d600341418807288a1c7ca1f87cd02da012c6f383f70e0200cc611800701d603b42b68e2d0b56000c575836314523374386829d178217145cf8047243e1e1c1d487b31ff64db47f040ed86b20d7472140eb81d61b5411d8bfe81d71b5411d947681b328246128359113501f6608823b15c101a63cb817680772bcc56f803a807f3204034400d9d1251341a9800d17660b446688b8f275e1a143828749007e11447398a3b1ba6108201fc6850e0a00345d982f319a22e3c03286cf053a1d244bf8049007e4ebc141807d0b06126451d84c31232136c07f8a91020a2d44003404381122ffa006c68505e60aac024870519a2473c006403f8d0a1c1401f8049001a51341a692c317661a14528871b00920d4c0758ca115c6010c65786fb096e12fc303887701b103ae5c792c306b62ecc382803f0e364ebc0248685045a08ac43180430bca4c441ab800b099615b2021cb8f25860d6c382803f008615b43338ab88087010c00140e78d0a179c13c9311242d018e00380e700c645bc33e8097009a24c4024819d0bee23c45fc958f0df208bc41487390506022488188ef04762bd4074cf9f111a3d42073c67d129d0136003867d1262012488192cd0aea16bc57a8c4c80270134024801281cb012400287df264e0014089895281c7037c69286d905921d8203dc07b0db102ee9b58aa0812f42cc49f860880bf1c9c38f8d8f0e561ca41aa94f30c1a00043ab80810165013e1c5888a800b01241608005176e02ec02783ed1492209a027c005176e02ec66385e719022da48c2805f0aa2109c2be8ccd04fa013c37b82f90721001664086a71846331c2f380e316d22f4404b800481c72edc05d86a7198e179c6408705000a1ca446e83f104fe3772055d18529d5001602480ab05820012055cc810d4e308c0248546800b153464086a718460d546638b6f210e2edc4a680050a9a179c39a867d06aa02ac5a2840e812f2edc05d86a7198e179c33e80490e0a1ca4684801311ba1d7c04b835506ae2f3c69b80db213d038661a950b0b85036e3828cf881b3123442340cf8442001a066c98f0035028ea858c3c809b0124966804d0145032692182ac818b19f439d944d0dea29aca28807f224e00441fb40c384822ac2060c67f185102fe1c58a4b017d01e61c58def00f2044a04dc8810d9a0b64a1840798716026c1b58078817f1e8c1da857b1602563c0ab406180fe018205ec72d284902e615180b58c7a021a018c19b0e4e37bc05a8031017201e401880b50e4e37bc1da82eb05e21aec06f85ab0ec902e66f786f7076a28bc5bb40b780621be495c8112806302d401886f912920b1a018c0b7016a02e400487270c6a00c205cc7270dda030c41682310cee50bc19440b78e3e1a4c20b40b5a586) (q (ReplayFast.packedGroup 6 0x464f68c3f00221a045ac8999001a1c6c01485b5094e0fd42b78a2d1dd6008421e84950bae0dc432f8a5480430d7c02d89d4802712846ce85850546008c25b80130042298c339402387ae1a1437f86f1099628b42ed40138546021c00984b70a121bfc4cc80250046009c3599591096e12ec37f86fb0c622af495c8b590ab202a41434027849e406c1af40258df628f2011c4a10b0a36741518021142a1bec61f836f19462e52010cd711802462c6ca401f818e021a00cc4bd1a0622a2009c62f1b1d002e1518637000d00160098005001a01e2002c0130032405c002870500160e2c9a58761063243443418e7a8033004c6458019003e006c2f386770016018200fc01319160064002838b0ec24d2c6f7870500160c6486894c921aa0c5c33b87490b0623d46e94019800a0e2c3b0934b00261c141c7800b017e19942d2831921a2532486a86ff062e19dc43989cb02c2313c3a4400580261be400280491916007c1c590d1003216440108030803f004c64580bf000900668c28e20800b004c08980050e521be48688c53123d004e00980190cda16040524019803e0064009801b0032004c00580230b0247b433c909d21ce1bb462194a7004a034c05394b102e605941c58e4b00a208fca18851b0cce1ac44cd90a90259009605683031741008e316801f8716004c06481c28033004c9d2801f199215ec9d280d107260ed458f87d700321bb45a4401f8716004c3168025004615ec9d28761076a1f5c37c801f01a60b1402c401f876a4e94095801f05f900962bd93a507260ed43eb88f28047008c9d2812b27ea1d7406f801f814e0eca009c01f0716004a011c2cb1a15007e0818c0e80332ddc17885a51655005e2d581972959002e0058103002e0024316816f181d005e1c58def016e4d2c2d581c280272714089400b811a002c2f3807f0026005c90b8425009d005e2f3807f0155002e005801398f2322c009838b06be03b41b14013852e50c2005c08d0e0a0e2c3a494c90aae22cc3b281a72aa50006444801301ca0004024867d06ce005c01780190dee1bd439087230c022b744b7800a8033005c000836700260394024867d0e761ce412383210b6a0374210807a802f0d4c000836700260394024867d0e764f5c37b86f50e4642fc30080c50ae2002a000c023004a512488193532682004c1a9873b0dea29ac3f2867d0c0201fc00b83f72bd6123400c874301ca03140338413126201240008169003e02cc30a8a16804b008c9a0801306a61cec37a8a6b0fca19f4300807f002e0fdcaf5848d0032025c0bb40239112004c02487df0032004c4e4867d15da039411294eb1cf646141af401f814223ac1b68a7a8033004c072867d0db2222488180671cf63444009867d0db21b7c07288892206019c00c8049242e179c6e990a3084607ac00f8b7f0ef202ea00fc543262100668df8667123d005e012912712320cf43cc4013802e1a14382946f0026000c2be85710131004e382946f0026005e2f380028027255c00180e70892328a005c0c30195000e00980170006002c00c86fd0055006602484ca80171c14024800d02aa006400586fd0bca2b3a005c1550d0a180c005939b049622c4a7940198122007c01980d704c2006406a85b48007012400980170006008c01685af00221a14013402d91be132a013c0491cda1264558402380921a1426586f90dfa255c48886ee8007005c009800d0d0a440c0018023195e025c016802727860aac1aa8511001646fc73b86dc804f02f400980172206008c0068685195e025c01682af02260d543cb8d8f121e1832011d1030d0a13fc0ba80bd0226363c306803f0842243c06f8caf00e1000e881801700260034011802709fe140c29b80bd00ca00d40b98355061e5224001803704c6044c34c40378e0a0554342830f04c229cc2f48395002e004c0248a91028239bc3124035948a233c0bb822d012a1f44a6840278046440c0098155001a1a140168355148a233c0bf8181045a0bb4013891900ca37da016c1550d0a1c1401a4023801a004c88180170b0a05543428705004600b41aa803584c20c3c539815b0e4900b6433817f02262b9c0a28ae115e61dcc5994023a206005c2c28013001a012434285210a0213fc2818537017a019401680db02e60d140898ae715e62ccc1bc8022805b005c28181770a42005c27f80bd0026440c03280170b0a003402483551b4e0dd401184f513cd008e6c78b21166600d4389401782aa1c143428023061e005c1308a730bca17a437d90c3260d008e00b815500464d941268def0015008e0068113002e004c0aa86850046328460286090df61bd42f4802d05da025c86185930a3e52d4881816d1b1e29140228bbe805b0aa415790c304e2017428f8027a96a2302011c113002e004c0248685005a4f0c005802701a601c401185e90072255c04592a324060192011d3c3045a004c3428022804f005c0098113005a4f0c0058685010a005c9e1800b045a004c0aa800d00921a143828bf900321bfc37c86fd123200e44ab92070116147c9018027296a01944ee8362805b08b40aa800d0e0a17dc176829717f21bfc37c86fd12ae00dc00c83c30a3e14540b6939d1b1e000403e892d005a022200ccbf90dfa1be400c8ddc806f00342f7800b0033222c06a83a2802f00340248685002e) (ReplayFast.packedGroup 5 0x1a1c0038c3b0442350424b8d7909060d4c81582a1076d0026003800500120034043867714c90036002800d172219d431e82a2801b0dbc004c005187619d433b80b8800b1d1c00180070012001459c8c8f0d0a02e2002c747000618cc31b8005010d002600386492b76000c5bf874700120a8c31e808718f21a0c2f281390a7214fc00a8075167656d486f4009800619245bf85210e8e1c0c0008c8f010e03340018747191e0c9a002d2ef0545000e0048013000619d433b8dd88007000c0098005069e007c0044005801200143858003002636ac08180871902179c02b87a3054600341b78b8b002e2e242c480192232205c27a803d08fe120c1ba8b8507ce2e0a00cc003002636ac0048103010e1e8c5c585271422443c0394017800636ac0048103087e021a006c0031b56002408180870e0a50bc00280031b56004c0048103010e015c3d1837f2232226442e8891211e179c61a82a3190256ec784800d18662a042c48e4f007a0dd4070847f07ce30ba002c003002600146d5834f12850016001801300120014620836f0206023c5cb4003801255d419381032b76021c00180930545004e08980088023028c61a400d808600146544009987e54fc61f8673001a0f5c61f80091b2a0d3cac84009802235f400682a30c92006c53186851a8a187400b80091ae2300400990e327c6210c6ce8d8f07161c9c3b0868b0135002600886490036003415180090aea0cec706951d0dd2367200bc0110c92006c6be800d054621d442a88491156004c0048c630aea0cec9be8cc11b3a00749714013802235f46a28649001a0a8c6b88c0121c6367460e8553094a3552008c007187e0034151836f172a292c05a400d801a56ec4f6400d987e254c340800d1aaa3074339400d801a00a46ce80111ae2004c6be8589000e254ca9f82f319820c1c38b8087094a18cc6c78cd71b2a17743a983750769004e0068087000e0884a9f8cc1060e254c34080291b3a1c5c0088d71134e35543198d8f19ae36540098d45091e3352009c5dd094a2f7a006c003001a015c193400dab36000e0068155000617840418dd2802330fcac88c3f13da1a0400489a90ce5002661f80090b36169c2d48673032a15d402086eb1219002600886f300121a0400682f3145a00a402985b4801301cc008830f19821c7418a86fd0df21bcc37f89990b0a0a8c0048d7d125606542ba858b00821bac06f80b11a26005c30e80191b3a01546ca4009854630fc004856f18f20ffc6ce80871b2a1a3c2ee93f1082a0dc432c8a548023004415180130ade31e404380218c7a001a009c01116b230fc49581950aea434497b80130acd))) (q (ReplayFast.packedGroup 4 0x2e007884510e2003467684a50016562c9d387e106ea10540c1886106c6198c067826719ea17ec9dc83d51146339a008c7172b5a003c4328b73019e131c58d400f8bb2177467a800f06a2328c676868b082a2a12000c0070986305400a8cfb00121794ad6800300020a8c0028a63069e004c97f93110cb1002e2c4800a800f001c00a892e800f027400383691b6e1c5c1bc83a5001200140018dab2aea0044043863d0546479c47881fb2bd614846198c2f1a462382008c0030002298c1a782a3002230ec170887e801300244c88017010e002465d801500320024476800324fa00246bb8d9100061c0c002942f1ada353c5bf8521003656641ba95eb07b2238200cd3410005005e0048cbb002a000c0008019002e006e0048d910e2e23b4001835316fe148415180091aee36440028703285e56646b68bcb06ea36cc4628d2a8033000c93e80178012264200ac009002a264400b894b0005005e001802900021c7c002801727d636c42318c6f0c42244200bc009187202bc00ad3270005004e67a8ced19de438c673400d800a23c4001400b894a1d4a004c00700160024001400b8c66021a004c001001500163a38009010e001463c8daa801300146d580030e8e323c01082a2800b000c5bf854500061d1c0048c8f05461a1404380050cf6) (q (ReplayFast.packedGroup 1 0x600188890006002470b80071252001c0008ce90afe00160029203000500060038c15195233bc00a8cfb0012000404395ad060e1c5c00587e90021) (ReplayFast.packedGroup 0 0x100064cf40008e5b0009)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39287 : (runProg 6 (evenMask 217) (s39287,get4 s39287 0) p39287).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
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
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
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
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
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
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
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
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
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
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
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
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h36 h52 h64 h76 h80 h84 h90 h93 h100 h103 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s39287 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3644,Z7392,(R u1 Z3 1)⟩,⟨(R u1 Z817 1),Z4935,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1765,(R Z5316 u90 90),Z1765,Z1765⟩,⟨(R Z2607 u116 116),Z5841,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R (R Z166 u12 12) u36 36),Z3827,Z7837,(R (R Z166 u12 12) u36 36)⟩,⟨Z1072,Z5031,Z1072,Z1072⟩,⟨Z2038,(R Z5397 u90 90),Z2038,Z2038⟩,⟨(R u126 Z2813 126),Z6166,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4190 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1233 u84 84),(R (R (R Z5132 u36 36) u84 84) u100 100),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2221,Z5600,Z2221,Z2221⟩,⟨(R (R u121 Z2964 121) u125 125),Z6618,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R (R Z4480 u36 36) u100 100),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R Z1577 u29 29),Z5246,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R u126 Z2394 126),(R (R Z5693 u36 36) u100 100),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3355,Z6918,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3692,(R Z7483 u80 80),(R u65 Z21 65)⟩,⟨Z879,Z4953,Z879,Z879⟩,⟨Z1903,(R Z5346 u90 90),Z1903,Z1903⟩,⟨Z2658,Z5954,Z2658,Z2658⟩⟩,⟨⟨Z285,Z3875,Z285,Z285⟩,⟨Z1115,Z5050,Z1115,Z1115⟩,⟨Z2083,(R Z5414 u90 90),Z2083,Z2083⟩,⟨Z2850,Z6246,Z2850,Z2850⟩⟩,⟨⟨(R u65 Z428 65),Z4248,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1358,(R Z5176 u84 84),Z1358,Z1358⟩,⟨Z2242,Z5628,Z2242,Z2242⟩,⟨(R u121 Z3046 121),Z6728,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z654,Z4562,Z654,Z654⟩,⟨Z1598,Z5263,Z1598,Z1598⟩,⟨Z2433,Z5722,Z2433,Z2433⟩,⟨Z3415,Z6983,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3733,(R Z7590 u28 28),(R u1 Z37 1)⟩,⟨Z941,Z4990,Z941,Z941⟩,⟨Z1951,(R (R (R Z5362 u36 36) u90 90) u100 100),Z1951,Z1951⟩,⟨(R u52 Z2684 52),Z6030,(R u52 Z2684 52),(R u52 Z2684 52)⟩⟩,⟨⟨(R u7 Z306 7),Z4062,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1146 7),(R Z5069 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2131,(R (R Z5452 u36 36) u100 100),Z2131,Z2131⟩,⟨(R Z2877 u103 103),(R Z6346 u80 80),(R Z2877 u103 103),(R Z2877 u103 103)⟩⟩,⟨⟨Z484,(R Z4298 u90 90),Z484,Z484⟩,⟨Z1388,(R Z5200 u90 90),Z1388,Z1388⟩,⟨(R u76 Z2281 76),(R (R Z5659 u36 36) u100 100),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6799,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R Z703 u94 94),Z4666,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u1 Z1675 1),Z5281,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2472,Z5766,Z2472,Z2472⟩,⟨Z3470,(R Z7078 u80 80),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3775,Z7719,(R u65 Z70 65)⟩,⟨(R u52 Z983 52),Z5011,(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z1972,(R Z5380 u90 90),Z1972,Z1972⟩,⟨Z2755,Z6098,Z2755,Z2755⟩⟩,⟨⟨Z334,(R Z4124 u84 84),Z334,Z334⟩,⟨Z1200,(R (R Z5086 u84 84) u90 90),Z1200,Z1200⟩,⟨Z2186,Z5492,Z2186,Z2186⟩,⟨(R u57 Z2939 57),(R Z6454 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z545,Z4366,Z545,Z545⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5217,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2336,(R (R Z5676 u36 36) u100 100),Z2336,Z2336⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z6839 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4916 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1735 u36 36),Z5298,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u57 Z2516 57),Z5810,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3559,Z7216,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3651,(R Z7418 u80 80),(R u1 Z7 1)⟩,⟨(R u65 Z843 65),(R (R (R Z4940 u36 36) u90 90) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1790 u36 36),(R Z5320 u90 90),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R Z2612 u116 116),Z5848,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3835,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1079,Z5035,Z1079,Z1079⟩,⟨Z2054,(R Z5402 u90 90),Z2054,Z2054⟩,⟨Z2821,Z6186,Z2821,Z2821⟩⟩,⟨⟨(R u1 Z392 1),Z4202,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1250 57),(R (R (R Z5136 u36 36) u84 84) u100 100),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2226,Z5608,Z2226,Z2226⟩,⟨Z3018,Z6674,Z3018,Z3018⟩⟩,⟨⟨(R Z623 u29 29),(R (R Z4488 u36 36) u100 100),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R u93 Z1582 93),(R (R Z5250 u36 36) u100 100),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2404,(R (R Z5697 u36 36) u100 100),Z2404,Z2404⟩,⟨Z3373,Z6925,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3708,(R Z7522 u28 28),(R u65 Z25 65)⟩,⟨Z887,Z4965,Z887,Z887⟩,⟨(R Z1920 u103 103),(R Z5350 u90 90),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2663 u116 116),(R Z5970 u80 80),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z289,Z3883,Z289,Z289⟩,⟨(R Z1124 u94 94),Z5054,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2093 57),(R (R Z5431 u36 36) u100 100),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2855,Z6274,Z2855,Z2855⟩⟩,⟨⟨Z440,(R (R (R Z4266 u36 36) u90 90) u100 100),Z440,Z440⟩,⟨Z1369,(R Z5184 u84 84),Z1369,Z1369⟩,⟨Z2254,Z5639,Z2254,Z2254⟩,⟨(R u121 Z3056 121),Z6737,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u30 Z660 30),Z4587,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1614,Z5268,Z1614,Z1614⟩,⟨Z2440,Z5736,Z2440,Z2440⟩,⟨Z3424,Z7024,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3739,(R Z7594 u28 28),(R u1 Z41 1)⟩,⟨(R Z964 u84 84),(R (R Z4994 u36 36) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1955,(R Z5366 u90 90),Z1955,Z1955⟩,⟨Z2719,Z6046,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z315 7),Z4078,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1163 71),(R (R Z5073 u84 84) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2151,Z5472,Z2151,Z2151⟩,⟨Z2888,Z6366,Z2888,Z2888⟩⟩,⟨⟨(R Z514 u12 12),(R Z4307 u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1392,(R Z5204 u90 90),Z1392,Z1392⟩,⟨Z2295,(R (R Z5663 u36 36) u100 100),Z2295,Z2295⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z6809,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z710 7),Z4704,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1695 65),Z5285,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2482,Z5783,Z2482,Z2482⟩,⟨Z3489,Z7100,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3795,(R Z7744 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1044 u29 29),Z5015,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1976,(R Z5384 u90 90),Z1976,Z1976⟩,⟨Z2764,Z6114,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4128 u84 84) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1207,(R (R (R Z5115 u36 36) u84 84) u100 100),Z1207,Z1207⟩,⟨Z2194,(R (R Z5588 u36 36) u100 100),Z2194,Z2194⟩,⟨(R u57 Z2947 57),(R Z6534 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z4424 u36 36) u100 100),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5221,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R Z2345 u125 125),(R (R Z5680 u36 36) u100 100),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3317,Z6866,Z3317,Z3317⟩⟩,⟨⟨Z761,(R Z4921 u90 90),Z761,Z761⟩,⟨Z1744,Z5302,Z1744,Z1744⟩,⟨(R u121 Z2541 121),Z5820,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3566,Z7224,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3668,(R (R Z7447 u28 28) u80 80),(R u1 Z13 1)⟩,⟨(R u65 Z851 65),(R Z4944 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1816 u100 100) u103 103),(R Z5325 u90 90),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R u52 Z2623 52),Z5855,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3858,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1088,Z5040,Z1088,Z1088⟩,⟨Z2071,(R Z5406 u90 90),Z2071,Z2071⟩,⟨Z2829,Z6206,Z2829,Z2829⟩⟩,⟨⟨(R u1 Z402 1),Z4221,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1276 121),(R Z5150 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2233,Z5612,Z2233,Z2233⟩,⟨(R u57 Z3022 57),Z6713,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u93 Z631 93),(R (R Z4496 u36 36) u100 100),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1588,(R (R Z5254 u36 36) u100 100),Z1588,Z1588⟩,⟨Z2413,(R (R Z5701 u36 36) u100 100),Z2413,Z2413⟩,⟨Z3382,Z6931,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3716,Z7554,(R u65 Z29 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z4982,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1924,(R (R (R Z5354 u36 36) u90 90) u100 100),Z1924,Z1924⟩,⟨(R u52 Z2668 52),(R Z5990 u28 28),(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨Z293,Z3899,Z293,Z293⟩,⟨Z1129,(R Z5058 u84 84),Z1129,Z1129⟩,⟨(R u121 Z2115 121),(R (R Z5443 u36 36) u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2862,(R Z6306 u80 80),Z2862,Z2862⟩⟩,⟨⟨(R Z461 u12 12),(R Z4278 u90 90),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1374,(R Z5190 u84 84),Z1374,Z1374⟩,⟨(R (R Z2268 u12 12) u36 36),Z5643,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨(R u121 Z3060 121),(R Z6764 u80 80),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u30 Z669 30),Z4610,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5272,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2449 u103 103),Z5753,(R Z2449 u103 103),(R Z2449 u103 103)⟩,⟨Z3430,Z7055,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3754,Z7615,(R u65 Z62 65)⟩,⟨Z969,(R (R Z4998 u36 36) u100 100),Z969,Z969⟩,⟨Z1961,(R Z5371 u90 90),Z1961,Z1961⟩,⟨Z2738,(R Z6062 u28 28),Z2738,Z2738⟩⟩,⟨⟨(R u71 Z320 71),Z4098,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1171 71),(R (R Z5078 u84 84) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5478,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z2908,Z6382,Z2908,Z2908⟩⟩,⟨⟨(R u76 Z520 76),Z4318,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u76 Z1430 76),Z5209,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z5668 u36 36) u100 100),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6815,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z719 7),Z4730,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1703 65),Z5289,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2503 u80 80) u128 128),Z5790,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3503,Z7145,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3805,(R Z7753 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u93 Z1051 93),Z5020,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u7 Z1987 7),(R Z5389 u90 90),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2770 u125 125),(R Z6130 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4150 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1222,(R Z5122 u84 84),Z1222,Z1222⟩,⟨Z2204,(R (R Z5592 u36 36) u100 100),Z2204,Z2204⟩,⟨(R u121 Z2952 121),(R Z6550 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z587 76),Z4464,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5238,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u126 Z2380 126),(R (R Z5685 u36 36) u100 100),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3328,Z6882,Z3328,Z3328⟩⟩,⟨⟨(R Z779 u12 12),Z4926,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1757,Z5307,Z1757,Z1757⟩,⟨(R u121 Z2548 121),Z5830,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3606,Z7287,Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3677,(R Z7463 u80 80),(R u1 Z17 1)⟩,⟨Z859,(R Z4948 u90 90),Z859,Z859⟩,⟨Z1885,(R Z5342 u90 90),Z1885,Z1885⟩,⟨Z2651,Z5866,Z2651,Z2651⟩⟩,⟨⟨Z269,Z3863,Z269,Z269⟩,⟨Z1105,Z5045,Z1105,Z1105⟩,⟨(R (R Z2078 u100 100) u103 103),(R Z5410 u90 90),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨Z2836,Z6230,Z2836,Z2836⟩⟩,⟨⟨(R u65 Z421 65),Z4237,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u30 Z1293 30),(R Z5163 u84 84),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2238,Z5616,Z2238,Z2238⟩,⟨(R u57 Z3032 57),Z6718,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u93 Z644 93),(R (R Z4508 u36 36) u100 100),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u93 Z1592 93),Z5259,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2427,(R (R Z5705 u36 36) u100 100),Z2427,Z2427⟩,⟨Z3388,(R Z6942 u80 80),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3726,Z7579,(R u65 Z33 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z4986,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1937,(R (R (R Z5358 u36 36) u90 90) u100 100),Z1937,Z1937⟩,⟨(R u52 Z2675 52),Z6010,(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨Z297,Z4054,Z297,Z297⟩,⟨(R u7 Z1139 7),(R Z5064 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2123 121),(R (R Z5448 u36 36) u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2872 u103 103),(R Z6326 u80 80),(R Z2872 u103 103),(R Z2872 u103 103)⟩⟩,⟨⟨Z473,(R Z4286 u90 90),Z473,Z473⟩,⟨Z1379,(R (R (R Z5196 u36 36) u90 90) u100 100),Z1379,Z1379⟩,⟨Z2274,(R (R Z5654 u36 36) u100 100),Z2274,Z2274⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6790 u80 80),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z696,Z4630,Z696,Z696⟩,⟨Z1659,Z5276,Z1659,Z1659⟩,⟨Z2454,Z5759,Z2454,Z2454⟩,⟨Z3446,(R Z7068 u80 80),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3759,(R Z7691 u28 28),(R u65 Z66 65)⟩,⟨Z976,Z5003,Z976,Z976⟩,⟨Z1966,(R Z5375 u90 90),Z1966,Z1966⟩,⟨(R (R Z2744 u54 54) u61 61),Z6078,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z327 71),Z4114,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1182,(R (R Z5082 u84 84) u90 90),Z1182,Z1182⟩,⟨Z2177,Z5483,Z2177,Z2177⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z6410 u28 28),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z526 76),Z4334,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u93 Z1485 93),Z5213,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2326,(R (R Z5672 u36 36) u100 100),Z2326,Z2326⟩,⟨Z3255,(R Z6829 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4909 u36 36) u84 84) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1729,Z5294,Z1729,Z1729⟩,⟨Z2507,Z5796,Z2507,Z2507⟩,⟨Z3521,Z7164,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z141,Z3821,Z7791,Z141⟩,⟨(R u93 Z1058 93),Z5027,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u7 Z1995 7),(R Z5393 u90 90),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2806 126),Z6146,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4172 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1229 u84 84),(R (R (R Z5128 u36 36) u84 84) u100 100),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2213,(R (R Z5596 u36 36) u100 100),Z2213,Z2213⟩,⟨(R u121 Z2957 121),Z6582,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R (R Z4473 u36 36) u100 100),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1560,Z5242,Z1560,Z1560⟩,⟨(R u126 Z2388 126),(R (R Z5689 u36 36) u100 100),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3341,Z6895,Z3341,Z3341⟩⟩,⟨⟨(R Z783 u12 12),Z4931,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1761 u100 100),Z5311,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u52 Z2576 52),Z5835,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3633,(R Z7303 u80 80),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3645,(R Z7412 u80 80),(R u1 Z4 1)⟩,⟨(R u1 Z823 1),Z4936,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1787 u36 36),(R Z5317 u90 90),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2608 u116 116),Z5845,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3829,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1076,Z5032,Z1076,Z1076⟩,⟨Z2044,(R Z5399 u90 90),Z2044,Z2044⟩,⟨(R u126 Z2815 126),(R Z6174 u80 80),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4191 u90 90),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R Z1234 u84 84),(R (R (R Z5133 u36 36) u84 84) u100 100),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2222,Z5604,Z2222,Z2222⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6626,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z599,(R (R Z4482 u36 36) u100 100),Z599,Z599⟩,⟨Z1578,(R (R Z5247 u36 36) u100 100),Z1578,Z1578⟩,⟨Z2396,(R (R Z5694 u36 36) u100 100),Z2396,Z2396⟩,⟨Z3357,Z6919,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3694,(R Z7491 u28 28),(R u65 Z22 65)⟩,⟨Z882,(R (R Z4954 u36 36) u100 100),Z882,Z882⟩,⟨Z1905,(R Z5347 u90 90),Z1905,Z1905⟩,⟨(R Z2660 u116 116),Z5958,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z286,Z3880,Z286,Z286⟩,⟨Z1118,Z5051,Z1118,Z1118⟩,⟨(R u57 Z2086 57),(R Z5415 u90 90),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2851,(R Z6254 u28 28),Z2851,Z2851⟩⟩,⟨⟨(R u65 Z430 65),Z4250,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1363 u28 28),(R Z5178 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2243,Z5629,Z2243,Z2243⟩,⟨(R u121 Z3047 121),Z6732,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u30 Z655 30),Z4570,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1604,Z5264,Z1604,Z1604⟩,⟨Z2434,Z5723,Z2434,Z2434⟩,⟨Z3417,(R Z6992 u28 28),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3735,(R Z7591 u28 28),(R u1 Z38 1)⟩,⟨Z943,(R (R Z4991 u36 36) u100 100),Z943,Z943⟩,⟨Z1952,(R Z5363 u90 90),Z1952,Z1952⟩,⟨(R u52 (R Z2687 u36 36) 52),Z6034,(R u52 (R Z2687 u36 36) 52),(R u52 (R Z2687 u36 36) 52)⟩⟩,⟨⟨(R u7 Z310 7),Z4070,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1149 7),(R Z5070 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2136,(R (R Z5453 u36 36) u100 100),Z2136,Z2136⟩,⟨Z2878,Z6350,Z2878,Z2878⟩⟩,⟨⟨(R Z491 u90 90),(R Z4301 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1389,(R Z5201 u90 90),Z1389,Z1389⟩,⟨(R u76 Z2284 76),(R (R Z5660 u36 36) u100 100),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u126 Z3204 126),Z6805,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z4670,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u65 Z1689 65),Z5282,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2475 u46 46) u64 64),Z5768,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3471,(R Z7079 u80 80),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3776,Z7727,(R u65 Z71 65)⟩,⟨(R u52 Z986 52),Z5012,(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z1973,(R Z5381 u90 90),Z1973,Z1973⟩,⟨Z2757,Z6102,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4125 u84 84) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1203,(R (R Z5087 u84 84) u90 90),Z1203,Z1203⟩,⟨Z2187,Z5502,Z2187,Z2187⟩,⟨(R u57 Z2940 57),Z6462,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4421 u36 36) u100 100),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5218,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2339,(R (R Z5677 u36 36) u100 100),Z2339,Z2339⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z6844 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4918 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1736 u36 36),Z5299,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u57 Z2518 57),Z5811,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3560,(R Z7217 u28 28),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3661,(R Z7419 u80 80),(R u1 Z9 1)⟩,⟨(R u65 Z845 65),(R Z4941 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1805,(R Z5321 u90 90),Z1805,Z1805⟩,⟨Z2613,Z5850,Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3837,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u30 Z1081 30),Z5036,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R Z2055 u36 36),(R Z5403 u90 90),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2825,(R Z6194 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4206 u36 36) u100 100),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u57 Z1251 57),(R (R (R Z5137 u36 36) u84 84) u100 100),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2228,Z5609,Z2228,Z2228⟩,⟨(R u57 Z3019 57),Z6678,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z4490 u36 36) u100 100),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u93 Z1583 93),(R (R Z5251 u36 36) u100 100),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2406,(R (R Z5698 u36 36) u100 100),Z2406,Z2406⟩,⟨Z3375,Z6927,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3710,(R Z7526 u28 28),(R u65 Z26 65)⟩,⟨Z897,(R (R Z4979 u36 36) u100 100),Z897,Z897⟩,⟨(R Z1921 u103 103),(R Z5351 u90 90),(R Z1921 u103 103),(R Z1921 u103 103)⟩,⟨(R Z2664 u116 116),Z5974,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z290,Z3884,Z290,Z290⟩,⟨(R Z1126 u94 94),Z5055,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2095 57),Z5433,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2856,(R Z6294 u80 80),Z2856,Z2856⟩⟩,⟨⟨Z450,(R (R (R Z4268 u36 36) u90 90) u100 100),Z450,Z450⟩,⟨Z1370,(R Z5185 u84 84),Z1370,Z1370⟩,⟨(R (R Z2264 u12 12) u36 36),Z5640,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u121 Z3057 121),Z6745,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z663,Z4590,Z663,Z663⟩,⟨(R u30 Z1620 30),Z5269,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2443,Z5746,Z2443,Z2443⟩,⟨Z3425,Z7031,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3750,(R Z7596 u28 28),(R u1 Z42 1)⟩,⟨(R Z966 u84 84),(R (R Z4995 u36 36) u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1957,(R Z5367 u90 90),Z1957,Z1957⟩,⟨Z2731,Z6050,Z2731,Z2731⟩⟩,⟨⟨(R u7 Z317 7),Z4082,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1165 71),(R (R Z5075 u84 84) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5473,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u52 Z2897 52),Z6370,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4308 u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1393,(R Z5205 u90 90),Z1393,Z1393⟩,⟨Z2310,(R (R Z5665 u36 36) u100 100),Z2310,Z2310⟩,⟨Z3211,Z6811,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z713 7),Z4706,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1698 65),Z5286,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2485,Z5784,Z2485,Z2485⟩,⟨Z3498,Z7104,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3799,(R Z7747 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1046,Z5017,Z1046,Z1046⟩,⟨(R u7 Z1981 7),(R Z5386 u90 90),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2766 u125 125),Z6118,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4140 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1210,(R Z5117 u84 84),Z1210,Z1210⟩,⟨Z2196,(R (R Z5589 u36 36) u100 100),Z2196,Z2196⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6538 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u76 Z581 76),Z4434,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5235 u36 36) u100 100),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R Z2346 u125 125),(R (R Z5681 u36 36) u100 100),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3323,Z6868,Z3323,Z3323⟩⟩,⟨⟨Z762,Z4922,Z762,Z762⟩,⟨Z1746,Z5303,Z1746,Z1746⟩,⟨(R u121 Z2542 121),Z5821,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3572,(R Z7250 u28 28),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3670,(R (R Z7449 u28 28) u80 80),(R u1 Z14 1)⟩,⟨(R u65 Z853 65),(R Z4945 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1817 u103 103),(R Z5326 u90 90),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2625,Z5860,Z2625,Z2625⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3859,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u30 Z1090 30),Z5041,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2072,(R Z5407 u90 90),Z2072,Z2072⟩,⟨Z2830,Z6214,Z2830,Z2830⟩⟩,⟨⟨(R u1 Z404 1),Z4222,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u121 Z1277 121),(R Z5155 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2234,Z5613,Z2234,Z2234⟩,⟨(R u57 Z3029 57),Z6715,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z632,(R (R Z4502 u36 36) u100 100),Z632,Z632⟩,⟨Z1589,(R (R Z5255 u36 36) u100 100),Z1589,Z1589⟩,⟨Z2415,(R (R Z5702 u36 36) u100 100),Z2415,Z2415⟩,⟨Z3384,(R Z6932 u80 80),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3719,Z7561,(R u65 Z30 65)⟩,⟨(R Z913 u84 84),Z4983,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1925,(R (R (R Z5355 u36 36) u90 90) u100 100),Z1925,Z1925⟩,⟨(R u52 Z2670 52),Z5994,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨Z294,(R Z3911 u90 90),Z294,Z294⟩,⟨(R u7 Z1132 7),(R Z5060 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2117 121),(R (R Z5444 u36 36) u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2864,(R (R Z6310 u28 28) u80 80),Z2864,Z2864⟩⟩,⟨⟨(R Z462 u12 12),(R Z4281 u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1375,(R Z5192 u84 84),Z1375,Z1375⟩,⟨Z2269,Z5648,Z2269,Z2269⟩,⟨Z3069,Z6766,Z3069,Z3069⟩⟩,⟨⟨Z683,Z4612,Z683,Z683⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z5273,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R Z2451 u103 103),Z5754,(R Z2451 u103 103),(R Z2451 u103 103)⟩,⟨Z3441,(R Z7058 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,Z7619,(R u65 Z63 65)⟩,⟨Z971,(R (R Z4999 u36 36) u100 100),Z971,Z971⟩,⟨Z1962,(R Z5372 u90 90),Z1962,Z1962⟩,⟨(R (R Z2740 u54 54) u61 61),Z6066,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z321 71),Z4102,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1172 71),(R (R Z5079 u84 84) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2164,Z5479,Z2164,Z2164⟩,⟨Z2914,Z6386,Z2914,Z2914⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4322 u36 36) u100 100),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u76 Z1439 76),(R (R Z5210 u36 36) u100 100),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z5669 u36 36) u100 100),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6817,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4904 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1704 65),Z5290,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2504 u80 80) u128 128),Z5791,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3505,Z7149,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3806,(R Z7755 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1053,Z5021,Z1053,Z1053⟩,⟨(R u7 Z1990 7),(R Z5390 u90 90),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2771 u125 125),Z6134,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4154 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1223,(R Z5125 u84 84),Z1223,Z1223⟩,⟨Z2207,(R (R Z5593 u36 36) u100 100),Z2207,Z2207⟩,⟨(R u121 Z2953 121),(R Z6554 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z588 76),Z4466,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5239,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u126 Z2382 126),(R (R Z5686 u36 36) u100 100),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3333,Z6887,Z3333,Z3333⟩⟩,⟨⟨(R Z780 u12 12),Z4927,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1758,Z5308,Z1758,Z1758⟩,⟨(R u121 Z2550 121),Z5831,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3610,(R Z7293 u80 80),Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3689,(R Z7464 u80 80),(R u1 Z18 1)⟩,⟨Z864,(R Z4949 u90 90),Z864,Z864⟩,⟨Z1893,(R Z5343 u90 90),Z1893,Z1893⟩,⟨Z2652,Z5869,Z2652,Z2652⟩⟩,⟨⟨Z270,Z3864,Z270,Z270⟩,⟨Z1106,Z5046,Z1106,Z1106⟩,⟨(R (R Z2079 u100 100) u103 103),(R Z5411 u90 90),(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨Z2839,(R Z6234 u80 80),Z2839,Z2839⟩⟩,⟨⟨(R u65 Z422 65),Z4238,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u30 Z1305 30),(R Z5168 u84 84),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2239,Z5617,Z2239,Z2239⟩,⟨(R u57 Z3033 57),Z6719,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z647,(R (R Z4510 u36 36) u100 100),Z647,Z647⟩,⟨(R u93 Z1594 93),Z5260,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2428,(R (R Z5706 u36 36) u100 100),Z2428,Z2428⟩,⟨Z3390,Z6960,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3727,Z7585,(R u65 Z34 65)⟩,⟨Z926,Z4987,Z926,Z926⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R (R Z5359 u36 36) u90 90) u100 100),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u52 Z2677 52),Z6014,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u7 Z302 7),Z4056,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1141 7),(R Z5066 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2125 121),(R (R Z5449 u36 36) u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2874 u103 103),(R Z6330 u80 80),(R Z2874 u103 103),(R Z2874 u103 103)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4290 u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1381,(R Z5197 u90 90),Z1381,Z1381⟩,⟨(R u76 Z2275 76),(R (R Z5656 u36 36) u100 100),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6794,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4634,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u1 Z1663 1),Z5277,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2459,Z5760,Z2459,Z2459⟩,⟨Z3447,(R Z7069 u80 80),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3760,(R Z7692 u28 28),(R u65 Z67 65)⟩,⟨(R u52 Z977 52),Z5007,(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z1968,(R Z5376 u90 90),Z1968,Z1968⟩,⟨(R Z2745 u61 61),Z6082,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z328 71),Z4116,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1191,(R (R Z5083 u84 84) u90 90),Z1191,Z1191⟩,⟨Z2180,Z5484,Z2180,Z2180⟩,⟨(R Z2928 u128 128),Z6422,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u76 Z529 76),Z4338,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u93 Z1487 93),Z5214,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2330,(R (R Z5673 u36 36) u100 100),Z2330,Z2330⟩,⟨Z3256,Z6830,Z3256,Z3256⟩⟩,⟨⟨(R u71 Z742 71),(R Z4911 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1732,Z5295,Z1732,Z1732⟩,⟨(R u57 Z2509 57),Z5797,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3524,Z7175,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3823,Z7809,(R Z162 u12 12)⟩,⟨(R u93 Z1060 93),Z5028,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u7 Z1996 7),(R Z5394 u90 90),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2807 126),Z6150,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4184 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1230 u84 84),(R (R (R Z5129 u36 36) u84 84) u100 100),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2216,(R (R Z5597 u36 36) u100 100),Z2216,Z2216⟩,⟨(R u121 Z2961 121),Z6586,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R (R Z4474 u36 36) u100 100),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1563,Z5243,Z1563,Z1563⟩,⟨(R u126 Z2390 126),(R (R Z5690 u36 36) u100 100),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3351,Z6896,Z3351,Z3351⟩⟩,⟨⟨(R Z784 u12 12),Z4932,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R Z1762 u100 100),Z5312,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2585 u54 54) u58 58),Z5836,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3635,Z7321,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3647,(R (R Z7413 u28 28) u80 80),(R u1 Z5 1)⟩,⟨(R u1 Z828 1),(R Z4937 u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1788 u36 36),(R Z5318 u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2610 u116 116),Z5846,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3830,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,Z5033,Z1077,Z1077⟩,⟨(R Z2052 u36 36),(R Z5400 u90 90),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u126 Z2816 126),Z6178,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z387,(R Z4192 u90 90),Z387,Z387⟩,⟨Z1235,(R (R (R Z5134 u36 36) u84 84) u100 100),Z1235,Z1235⟩,⟨Z2223,Z5606,Z2223,Z2223⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6650,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z620 u29 29),(R (R Z4485 u36 36) u100 100),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u93 Z1580 93),(R (R Z5248 u36 36) u100 100),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2401,(R (R Z5695 u36 36) u100 100),Z2401,Z2401⟩,⟨Z3359,Z6921,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3696,Z7500,(R u65 Z23 65)⟩,⟨Z884,Z4955,Z884,Z884⟩,⟨Z1914,(R Z5348 u90 90),Z1914,Z1914⟩,⟨(R Z2661 u116 116),Z5962,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z287,Z3881,Z287,Z287⟩,⟨Z1121,Z5052,Z1121,Z1121⟩,⟨(R u57 Z2089 57),(R Z5416 u90 90),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2852,Z6258,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z431 65),(R Z4254 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1364 u28 28),(R Z5180 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2245,Z5630,Z2245,Z2245⟩,⟨(R u121 Z3048 121),(R Z6733 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z657,Z4582,Z657,Z657⟩,⟨Z1606,Z5266,Z1606,Z1606⟩,⟨Z2437,Z5724,Z2437,Z2437⟩,⟨Z3420,(R Z6997 u28 28),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3737,(R Z7592 u28 28),(R u1 Z39 1)⟩,⟨Z958,(R (R Z4992 u36 36) u100 100),Z958,Z958⟩,⟨Z1953,(R Z5364 u90 90),Z1953,Z1953⟩,⟨(R u52 (R Z2689 u36 36) 52),Z6038,(R u52 (R Z2689 u36 36) 52),(R u52 (R Z2689 u36 36) 52)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4074 u36 36) u100 100),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1158 71),(R Z5071 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2140,Z5462,Z2140,Z2140⟩,⟨(R u52 Z2884 52),Z6354,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨Z493,(R Z4305 u90 90),Z493,Z493⟩,⟨Z1390,(R Z5202 u90 90),Z1390,Z1390⟩,⟨(R u76 Z2287 76),(R (R Z5661 u36 36) u100 100),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 Z3205 126),Z6806,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z705,Z4688,Z705,Z705⟩,⟨(R u65 Z1692 65),Z5283,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2477 u46 46) u64 64),Z5772,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3472,Z7096,Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z87,Z3778,(R Z7734 u28 28),Z87⟩,⟨(R u52 Z989 52),Z5013,(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z1974,(R Z5382 u90 90),Z1974,Z1974⟩,⟨Z2758,Z6106,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4126 u84 84) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1205,(R (R (R Z5090 u36 36) u84 84) u100 100),Z1205,Z1205⟩,⟨Z2188,Z5505,Z2188,Z2188⟩,⟨(R u57 Z2941 57),Z6466,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4422 u36 36) u100 100),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5219,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R Z2342 u125 125),(R (R Z5678 u36 36) u100 100),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z6845 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4919 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1738 u36 36),Z5300,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u121 Z2535 121),Z5812,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3563,Z7220,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3663,(R Z7420 u80 80),(R u1 Z11 1)⟩,⟨(R u65 Z847 65),(R Z4942 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5323 u90 90),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u52 Z2619 52),Z5851,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3840,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1082,Z5038,Z1082,Z1082⟩,⟨(R Z2056 u36 36),(R Z5404 u90 90),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z2826,Z6198,Z2826,Z2826⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4208 u36 36) u100 100),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1256 u29 29),(R Z5146 u84 84),(R Z1256 u29 29),(R Z1256 u29 29)⟩,⟨Z2230,Z5610,Z2230,Z2230⟩,⟨(R u57 Z3020 57),Z6686,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u93 Z628 93),(R (R Z4492 u36 36) u100 100),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1584,(R (R Z5252 u36 36) u100 100),Z1584,Z1584⟩,⟨Z2407,(R (R Z5699 u36 36) u100 100),Z2407,Z2407⟩,⟨Z3376,Z6928,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3712,(R Z7527 u28 28),(R u65 Z27 65)⟩,⟨Z909,Z4980,Z909,Z909⟩,⟨Z1922,(R (R (R Z5352 u36 36) u90 90) u100 100),Z1922,Z1922⟩,⟨Z2665,Z5978,Z2665,Z2665⟩⟩,⟨⟨Z291,Z3885,Z291,Z291⟩,⟨(R Z1127 u94 94),Z5056,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2099 57),Z5434,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2858,(R Z6298 u80 80),Z2858,Z2858⟩⟩,⟨⟨Z459,(R Z4272 u90 90),Z459,Z459⟩,⟨Z1372,(R Z5188 u84 84),Z1372,Z1372⟩,⟨(R (R Z2266 u12 12) u36 36),Z5641,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R u121 Z3058 121),Z6751,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u30 Z664 30),Z4594,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1637,Z5270,Z1637,Z1637⟩,⟨Z2446,Z5748,Z2446,Z2446⟩,⟨Z3427,Z7045,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3752,Z7602,(R u1 Z44 1)⟩,⟨(R Z967 u84 84),(R (R Z4996 u36 36) u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1959,(R Z5368 u90 90),Z1959,Z1959⟩,⟨Z2732,Z6054,Z2732,Z2732⟩⟩,⟨⟨(R u71 Z318 71),Z4086,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1167 71),(R (R (R (R Z5076 u36 36) u84 84) u90 90) u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5475,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6374,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4310 u90 90),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u76 Z1426 76),(R Z5206 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5666 u36 36) u100 100),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3231,Z6812,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z714 7),Z4714,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1700 65),Z5287,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2491,Z5786,Z2491,Z2491⟩,⟨Z3500,(R Z7132 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3801,(R Z7750 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1047 u29 29),Z5018,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u7 Z1984 7),(R Z5387 u90 90),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2767 u125 125),Z6122,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4142 u36 36) u84 84) u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1212,(R Z5119 u84 84),Z1212,Z1212⟩,⟨Z2198,(R (R Z5590 u36 36) u100 100),Z2198,Z2198⟩,⟨(R u121 Z2949 121),(R Z6542 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z582 76),Z4448,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5236,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R Z2347 u125 125),(R (R Z5682 u36 36) u100 100),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3326,Z6870,Z3326,Z3326⟩⟩,⟨⟨Z773,Z4924,Z773,Z773⟩,⟨Z1755,Z5304,Z1755,Z1755⟩,⟨(R u121 Z2544 121),Z5825,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3575,(R Z7254 u28 28),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3672,(R (R Z7450 u28 28) u80 80),(R u1 Z15 1)⟩,⟨(R u65 Z854 65),(R Z4946 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,(R (R (R Z5340 u36 36) u90 90) u100 100),Z1871,Z1871⟩,⟨Z2629,Z5861,Z2629,Z2629⟩⟩,⟨⟨Z247,Z3860,Z247,Z247⟩,⟨(R u30 Z1093 30),Z5043,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2076,(R Z5408 u90 90),Z2076,Z2076⟩,⟨Z2832,Z6218,Z2832,Z2832⟩⟩,⟨⟨(R u65 Z415 65),Z4223,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5156 u84 84),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2236,Z5614,Z2236,Z2236⟩,⟨(R u57 Z3030 57),(R Z6716 u80 80),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u93 Z635 93),(R (R Z4504 u36 36) u100 100),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u93 Z1590 93),(R (R Z5256 u36 36) u100 100),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2423,(R (R Z5703 u36 36) u100 100),Z2423,Z2423⟩,⟨Z3385,(R Z6933 u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3722,(R Z7568 u28 28),(R u65 Z31 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4984,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1928,(R (R (R Z5356 u36 36) u90 90) u100 100),Z1928,Z1928⟩,⟨(R u52 Z2671 52),Z5998,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨Z295,(R (R Z3927 u36 36) u100 100),Z295,Z295⟩,⟨(R u7 Z1135 7),(R (R (R Z5061 u36 36) u84 84) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2119 121),(R (R Z5446 u36 36) u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2866,(R Z6314 u80 80),Z2866,Z2866⟩⟩,⟨⟨(R u76 Z467 76),(R Z4282 u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1376,(R Z5193 u90 90),Z1376,Z1376⟩,⟨Z2271,Z5649,Z2271,Z2271⟩,⟨Z3071,(R Z6780 u80 80),Z3071,Z3071⟩⟩,⟨⟨Z685,Z4614,Z685,Z685⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z5274,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R Z2452 u103 103),Z5755,(R Z2452 u103 103),(R Z2452 u103 103)⟩,⟨Z3443,Z7064,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3757,Z7627,(R u65 Z64 65)⟩,⟨Z973,(R (R Z5000 u36 36) u100 100),Z973,Z973⟩,⟨Z1963,(R Z5373 u90 90),Z1963,Z1963⟩,⟨(R (R Z2741 u54 54) u61 61),Z6070,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z324 71),Z4106,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1174 71),(R (R Z5080 u84 84) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2171,Z5480,Z2171,Z2171⟩,⟨Z2920,Z6390,Z2920,Z2920⟩⟩,⟨⟨(R u76 Z523 76),(R (R Z4324 u36 36) u100 100),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5211,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2323,(R (R Z5670 u36 36) u100 100),Z2323,Z2323⟩,⟨(R (R Z3235 u61 61) u64 64),Z6818,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4905 u84 84) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1712,Z5291,Z1712,Z1712⟩,⟨(R (R Z2505 u80 80) u128 128),Z5793,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3517,Z7155,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3808,(R Z7763 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u93 Z1054 93),Z5022,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u7 Z1992 7),(R Z5391 u90 90),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2800 126),Z6138,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4158 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1224,(R Z5126 u84 84),Z1224,Z1224⟩,⟨Z2210,(R (R Z5594 u36 36) u100 100),Z2210,Z2210⟩,⟨(R u121 Z2955 121),(R Z6558 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z592 76),Z4467,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1553,Z5240,Z1553,Z1553⟩,⟨(R u126 Z2384 126),(R (R Z5687 u36 36) u100 100),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3335,Z6888,Z3335,Z3335⟩⟩,⟨⟨(R Z781 u12 12),Z4928,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R Z1759 u100 100),Z5309,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u121 Z2551 121),Z5832,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3613,(R Z7294 u80 80),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3690,(R Z7465 u80 80),(R u65 Z19 65)⟩,⟨Z875,(R Z4950 u90 90),Z875,Z875⟩,⟨Z1894,(R Z5344 u90 90),Z1894,Z1894⟩,⟨Z2655,Z5870,Z2655,Z2655⟩⟩,⟨⟨Z271,Z3866,Z271,Z271⟩,⟨Z1108,Z5047,Z1108,Z1108⟩,⟨(R Z2080 u103 103),(R Z5412 u90 90),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z2840,Z6238,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z424 65),Z4239,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5170 u84 84),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2240,Z5621,Z2240,Z2240⟩,⟨(R u57 Z3034 57),Z6720,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z652,Z4554,Z652,Z652⟩,⟨(R u93 Z1595 93),Z5261,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2430,(R (R Z5707 u36 36) u100 100),Z2430,Z2430⟩,⟨Z3412,(R Z6961 u28 28),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z35,Z3729,(R Z7588 u28 28),Z35⟩,⟨Z938,Z4988,Z938,Z938⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R (R Z5360 u36 36) u90 90) u100 100),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u52 Z2679 52),Z6018,(R u52 Z2679 52),(R u52 Z2679 52)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4058 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1143 7),(R Z5067 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2126 121),(R (R Z5450 u36 36) u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2875 u103 103),(R Z6334 u80 80),(R Z2875 u103 103),(R Z2875 u103 103)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4292 u90 90),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1384,(R Z5198 u90 90),Z1384,Z1384⟩,⟨(R u76 Z2278 76),(R (R Z5657 u36 36) u100 100),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R Z3120 u128 128),Z6795,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z4646,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u1 Z1666 1),Z5278,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2461,Z5761,Z2461,Z2461⟩,⟨Z3449,(R (R Z7072 u28 28) u80 80),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3762,(R Z7694 u28 28),(R u65 Z68 65)⟩,⟨(R u52 Z980 52),Z5008,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z1969,(R Z5378 u90 90),Z1969,Z1969⟩,⟨Z2748,Z6086,Z2748,Z2748⟩⟩,⟨⟨(R u71 Z330 71),Z4118,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1195,(R (R Z5084 u84 84) u90 90),Z1195,Z1195⟩,⟨Z2183,Z5486,Z2183,Z2183⟩,⟨(R (R Z2929 u116 116) u128 128),Z6438,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z535,Z4350,Z535,Z535⟩,⟨(R u93 Z1490 93),Z5215,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2332,(R (R Z5674 u36 36) u100 100),Z2332,Z2332⟩,⟨Z3257,Z6832,Z3257,Z3257⟩⟩,⟨⟨(R u71 Z745 71),(R Z4914 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1733 u36 36),Z5296,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u57 Z2512 57),Z5800,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3545,(R Z7189 u80 80),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3824,Z7812,(R (R Z163 u12 12) u36 36)⟩,⟨(R u93 Z1064 93),Z5029,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u7 Z1997 7),(R Z5395 u90 90),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2809 126),Z6154,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4186 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1231 u84 84),(R (R (R Z5130 u36 36) u84 84) u100 100),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2217,Z5598,Z2217,Z2217⟩,⟨(R u121 Z2962 121),Z6610,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z4477 u36 36) u100 100),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1571,Z5244,Z1571,Z1571⟩,⟨(R u126 Z2391 126),(R (R Z5691 u36 36) u100 100),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3352,Z6897,Z3352,Z3352⟩⟩,⟨⟨Z811,Z4933,Z811,Z811⟩,⟨Z1763,(R Z5314 u90 90),Z1763,Z1763⟩,⟨Z2596,Z5837,Z2596,Z2596⟩,⟨Z3641,(R Z7322 u28 28),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3649,(R Z7416 u80 80),(R u1 Z6 1)⟩,⟨(R u65 Z840 65),(R Z4939 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1789 u36 36),(R Z5319 u90 90),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2611,Z5847,Z2611,Z2611⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3833,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u30 Z1078 30),Z5034,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R Z2053 u36 36),(R Z5401 u90 90),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u126 Z2818 126),Z6182,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4194,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1239 57),(R (R (R Z5135 u36 36) u84 84) u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2224,Z5607,Z2224,Z2224⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6654,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z621,(R (R Z4486 u36 36) u100 100),Z621,Z621⟩,⟨(R u93 Z1581 93),(R (R Z5249 u36 36) u100 100),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2402,(R (R Z5696 u36 36) u100 100),Z2402,Z2402⟩,⟨Z3372,(R Z6922 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3707,(R Z7512 u28 28),(R u65 Z24 65)⟩,⟨Z885,Z4964,Z885,Z885⟩,⟨(R Z1919 u103 103),(R Z5349 u90 90),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R Z2662 u116 116),Z5966,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z288,Z3882,Z288,Z288⟩,⟨(R Z1123 u94 94),Z5053,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2091 57),(R Z5417 u90 90),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2853,Z6262,Z2853,Z2853⟩⟩,⟨⟨Z436,(R Z4262 u90 90),Z436,Z436⟩,⟨(R Z1365 u28 28),(R Z5181 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2248,Z5634,Z2248,Z2248⟩,⟨(R u121 Z3055 121),Z6735,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u30 Z658 30),Z4586,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u30 Z1609 30),Z5267,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2439,Z5730,Z2439,Z2439⟩,⟨Z3422,(R Z6998 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3738,(R Z7593 u28 28),(R u1 Z40 1)⟩,⟨Z961,(R (R Z4993 u36 36) u100 100),Z961,Z961⟩,⟨Z1954,(R Z5365 u90 90),Z1954,Z1954⟩,⟨(R u52 (R Z2691 u36 36) 52),(R Z6042 u80 80),(R u52 (R Z2691 u36 36) 52),(R u52 (R Z2691 u36 36) 52)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4076 u36 36) u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1161 71),(R Z5072 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2145,Z5471,Z2145,Z2145⟩,⟨(R u52 Z2885 52),(R Z6362 u28 28),(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨Z509,(R Z4306 u90 90),Z509,Z509⟩,⟨Z1391,(R Z5203 u90 90),Z1391,Z1391⟩,⟨(R Z2289 u100 100),(R (R Z5662 u36 36) u100 100),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u126 Z3207 126),(R Z6808 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z707 7),Z4696,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1694 65),Z5284,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2481,Z5777,Z2481,Z2481⟩,⟨Z3475,(R Z7097 u28 28),Z3475,Z3475⟩⟩⟩,⟨⟨⟨Z88,Z3782,(R Z7735 u28 28),Z88⟩,⟨Z1023,Z5014,Z1023,Z1023⟩,⟨Z1975,(R Z5383 u90 90),Z1975,Z1975⟩,⟨Z2761,(R Z6110 u80 80),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4127 u84 84) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1206,(R Z5100 u84 84),Z1206,Z1206⟩,⟨Z2189,(R (R Z5587 u36 36) u100 100),Z2189,Z2189⟩,⟨(R u57 Z2945 57),Z6478,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z4423 u36 36) u100 100),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5220,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2344 u125 125),(R (R Z5679 u36 36) u100 100),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R Z3263 u125 125),Z6853,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R Z754 u80 80),(R Z4920 u84 84),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1743,Z5301,Z1743,Z1743⟩,⟨(R u121 Z2538 121),Z5818,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3564,Z7223,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3665,(R (R Z7434 u28 28) u80 80),(R u1 Z12 1)⟩,⟨(R u65 Z849 65),(R Z4943 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5324 u90 90),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u52 Z2620 52),Z5854,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3854,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u30 Z1084 30),Z5039,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2070,(R Z5405 u90 90),Z2070,Z2070⟩,⟨Z2827,Z6202,Z2827,Z2827⟩⟩,⟨⟨(R u1 Z398 1),Z4214,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5149 u84 84),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2232,Z5611,Z2232,Z2232⟩,⟨(R u57 Z3021 57),Z6690,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z629,(R (R Z4494 u36 36) u100 100),Z629,Z629⟩,⟨Z1586,(R (R Z5253 u36 36) u100 100),Z1586,Z1586⟩,⟨Z2408,(R (R Z5700 u36 36) u100 100),Z2408,Z2408⟩,⟨Z3380,Z6929,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3713,(R Z7528 u28 28),(R u65 Z28 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4981,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1923 u103 103),(R (R (R Z5353 u36 36) u90 90) u100 100),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u52 Z2667 52),Z5982,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z292,Z3898,Z292,Z292⟩,⟨(R Z1128 u94 94),(R (R Z5057 u84 84) u90 90),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2112 121),Z5440,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2860,(R Z6302 u80 80),Z2860,Z2860⟩⟩,⟨⟨Z460,(R Z4274 u90 90),Z460,Z460⟩,⟨Z1373,(R Z5189 u84 84),Z1373,Z1373⟩,⟨(R (R Z2267 u12 12) u36 36),Z5642,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R u121 Z3059 121),Z6761,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u30 Z666 30),Z4602,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R (R Z1653 u80 80) u94 94),Z5271,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R Z2448 u103 103),Z5752,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3428,Z7054,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3753,Z7614,(R u1 Z45 1)⟩,⟨(R Z968 u84 84),(R (R Z4997 u36 36) u100 100),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1960,(R Z5369 u90 90),Z1960,Z1960⟩,⟨Z2735,Z6058,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z319 71),Z4094,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1169 71),(R (R Z5077 u84 84) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5477,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z2907,Z6378,Z2907,Z2907⟩⟩,⟨⟨(R Z518 u12 12),(R Z4311 u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1427,(R Z5207 u90 90),Z1427,Z1427⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z5667 u36 36) u100 100),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6814,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),Z4724,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1701 65),Z5288,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2501 u128 128),Z5788,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3501,(R Z7134 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3803,(R Z7751 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1049 u29 29),Z5019,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u7 Z1986 7),(R Z5388 u90 90),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2769 u125 125),Z6126,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4144 u36 36) u84 84) u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1217,(R Z5121 u84 84),Z1217,Z1217⟩,⟨Z2200,(R (R Z5591 u36 36) u100 100),Z2200,Z2200⟩,⟨(R u121 Z2951 121),(R Z6546 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z586 76),Z4452,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5237,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u126 Z2377 126),(R (R Z5684 u36 36) u100 100),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3327,Z6878,Z3327,Z3327⟩⟩,⟨⟨Z774,(R (R Z4925 u36 36) u100 100),Z774,Z774⟩,⟨Z1756,Z5305,Z1756,Z1756⟩,⟨(R u121 Z2547 121),Z5826,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3579,Z7275,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3675,(R Z7458 u80 80),(R u1 Z16 1)⟩,⟨(R u65 Z856 65),(R Z4947 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1879,(R Z5341 u90 90),Z1879,Z1879⟩,⟨Z2632,Z5862,Z2632,Z2632⟩⟩,⟨⟨Z268,Z3861,Z268,Z268⟩,⟨Z1103,Z5044,Z1103,Z1103⟩,⟨(R (R Z2077 u100 100) u103 103),(R Z5409 u90 90),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨Z2834,Z6222,Z2834,Z2834⟩⟩,⟨⟨(R u65 Z418 65),Z4232,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5158 u84 84),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2237,Z5615,Z2237,Z2237⟩,⟨(R u57 Z3031 57),Z6717,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u93 Z641 93),(R (R Z4506 u36 36) u100 100),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u93 Z1591 93),(R (R Z5257 u36 36) u100 100),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2425,(R (R Z5704 u36 36) u100 100),Z2425,Z2425⟩,⟨Z3386,(R (R Z6936 u28 28) u80 80),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3725,(R Z7578 u28 28),(R u65 Z32 65)⟩,⟨(R Z915 u90 90),Z4985,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1931,(R (R (R Z5357 u36 36) u90 90) u100 100),Z1931,Z1931⟩,⟨(R u52 Z2673 52),Z6002,(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨Z296,(R Z4050 u84 84),Z296,Z296⟩,⟨(R u7 Z1137 7),(R Z5063 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2121 121),(R (R Z5447 u36 36) u100 100),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2869,(R Z6318 u80 80),Z2869,Z2869⟩⟩,⟨⟨(R u76 Z470 76),(R Z4283 u90 90),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1377,(R Z5195 u90 90),Z1377,Z1377⟩,⟨(R u76 Z2272 76),Z5651,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6782 u80 80),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z687,Z4618,Z687,Z687⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z5275,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R Z2453 u103 103),Z5758,(R Z2453 u103 103),(R Z2453 u103 103)⟩,⟨Z3445,Z7065,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3758,(R Z7649 u28 28),(R u65 Z65 65)⟩,⟨(R u52 Z974 52),(R (R Z5001 u36 36) u100 100),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z1965,(R Z5374 u90 90),Z1965,Z1965⟩,⟨(R (R Z2743 u54 54) u61 61),Z6074,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z325 71),Z4110,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1175 71),(R (R Z5081 u84 84) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2173,Z5482,Z2173,Z2173⟩,⟨(R (R Z2925 u116 116) u128 128),Z6398,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z525 76),Z4330,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u93 Z1484 93),Z5212,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2325,(R (R Z5671 u36 36) u100 100),Z2325,Z2325⟩,⟨Z3254,Z6822,Z3254,Z3254⟩⟩,⟨⟨(R u7 Z723 7),(R Z4908 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1720,Z5292,Z1720,Z1720⟩,⟨(R (R Z2506 u80 80) u128 128),Z5794,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3519,Z7158,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3818,(R Z7767 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1056,Z5025,Z1056,Z1056⟩,⟨(R u7 Z1993 7),(R Z5392 u90 90),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2803 126),Z6142,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4168 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1228,(R (R (R Z5127 u36 36) u84 84) u100 100),Z1228,Z1228⟩,⟨Z2212,(R (R Z5595 u36 36) u100 100),Z2212,Z2212⟩,⟨(R u121 Z2956 121),Z6570,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R (R Z4470 u36 36) u100 100),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1558,Z5241,Z1558,Z1558⟩,⟨(R u126 Z2386 126),(R (R Z5688 u36 36) u100 100),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3339,(R Z6891 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z782,Z4930,Z782,Z782⟩,⟨(R Z1760 u100 100),Z5310,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2560,Z5833,Z2560,Z2560⟩,⟨Z3632,(R (R Z7297 u28 28) u80 80),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3691,(R Z7471 u80 80),(R u65 Z20 65)⟩,⟨Z877,(R Z4951 u90 90),Z877,Z877⟩,⟨Z1902,(R Z5345 u90 90),Z1902,Z1902⟩,⟨Z2656,Z5871,Z2656,Z2656⟩⟩,⟨⟨Z272,Z3868,Z272,Z272⟩,⟨Z1114,Z5048,Z1114,Z1114⟩,⟨(R (R Z2081 u100 100) u103 103),(R Z5413 u90 90),(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨Z2848,Z6242,Z2848,Z2848⟩⟩,⟨⟨(R u65 Z427 65),Z4246,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1341,(R Z5174 u84 84),Z1341,Z1341⟩,⟨Z2241,Z5626,Z2241,Z2241⟩,⟨(R u121 Z3045 121),Z6724,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z653,Z4558,Z653,Z653⟩,⟨Z1597,Z5262,Z1597,Z1597⟩,⟨Z2431,Z5715,Z2431,Z2431⟩,⟨Z3413,Z6968,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3732,(R Z7589 u28 28),(R u1 Z36 1)⟩,⟨Z940,Z4989,Z940,Z940⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R (R Z5361 u36 36) u90 90) u100 100),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u52 Z2681 52),Z6026,(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4060 u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1145 7),(R Z5068 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2128 121),(R (R Z5451 u36 36) u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2876 u103 103),(R Z6338 u80 80),(R Z2876 u103 103),(R Z2876 u103 103)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4296 u90 90),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1386,(R Z5199 u90 90),Z1386,Z1386⟩,⟨Z2280,(R (R Z5658 u36 36) u100 100),Z2280,Z2280⟩,⟨(R Z3121 u116 116),(R Z6796 u28 28),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z4647,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u1 Z1672 1),Z5279,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2463,Z5765,Z2463,Z2463⟩,⟨Z3469,(R Z7077 u80 80),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,(R Z7696 u28 28),(R u65 Z69 65)⟩,⟨Z982,Z5010,Z982,Z982⟩,⟨Z1971,(R Z5379 u90 90),Z1971,Z1971⟩,⟨Z2749,Z6090,Z2749,Z2749⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),Z4119,(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨Z1197,(R (R Z5085 u84 84) u90 90),Z1197,Z1197⟩,⟨Z2185,Z5487,Z2185,Z2185⟩,⟨(R (R Z2930 u116 116) u128 128),Z6446,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨Z538,Z4364,Z538,Z538⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5216,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2334,(R (R Z5675 u36 36) u100 100),Z2334,Z2334⟩,⟨(R (R Z3258 u125 125) u128 128),Z6836,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4915 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1734 u36 36),Z5297,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u57 Z2515 57),Z5808,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3550,(R Z7205 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3826,Z7827,(R (R Z165 u12 12) u36 36)⟩,⟨(R u93 Z1067 93),Z5030,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2030,(R Z5396 u90 90),Z2030,Z2030⟩,⟨(R u126 Z2812 126),Z6158,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4189 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1232,(R (R (R Z5131 u36 36) u84 84) u100 100),Z1232,Z1232⟩,⟨Z2220,Z5599,Z2220,Z2220⟩,⟨(R u121 Z2963 121),Z6614,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R (R Z4478 u36 36) u100 100),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1572,Z5245,Z1572,Z1572⟩,⟨(R u126 Z2393 126),(R (R Z5692 u36 36) u100 100),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3353,Z6901,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z814 1),Z4934,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1764 u100 100),(R (R (R Z5315 u36 36) u90 90) u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2605,Z5840,Z2605,Z2605⟩,⟨Z3642,(R Z7359 u28 28),Z3642,Z3642⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39287 ok39287)
